#!/usr/bin/env python3
"""The Lean front end (`LeanVM/Guest/Expand.lean`) against the zkDSL compiler on the compiler's own test programs.

Usage, from `lean_vm`, after `lake build LeanVM.Cli.FrontEndDiff` and a build of `scripts/guest-export`:

    python3 -I scripts/front-end-diff.py [--keep DIR]

The programs: every `crates/zkdsl_compiler/tests/programs/*.py`, with the public input and witness streams their
annotations declare, and every zkDSL source written as a string literal in the compiler's tests and sources
(`tests/suite/*.rs`, `src/**/*.rs`: a literal holding `def ` and `main`), with none. A program that does not parse
is no case: the front end starts from `parse`'s AST. `guest-export --front-end-diff` writes each case as that AST,
with the compiler's verdict and the stable executor's (whether it compiles, and whether it runs on its public input
and on the input with its first word plus one); `lake env lean --run` runs the front end on the same cases
(`LeanVM.Cli.FrontEndDiff`): whether it expands each, and whether the expansion runs (`LeanVM.Guest.Interp`) on the
same inputs. A case agrees when both accept or both refuse, and, when both accept, both runs give the same
outcome, pass or fail.

Two kinds of disagreement are expected, each named below with the reason (`EXPECTED`): the compiler's `HeapBuf`
hoisting, which `Expand.lean`'s docstring says the front end does not make, and the interpreter's refusal of a
hint that reads an unwritten cell, which the executor reads as zero (`Interp` is the expansion's test interpreter,
not the statement's executor). Any other disagreement fails the check, with its case and both verdicts.
"""

import os
import re
import signal
import subprocess
import sys
import tempfile
import time

LEAN_VM = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHECKOUT = os.path.dirname(os.path.dirname(LEAN_VM))
COMPILER = os.path.join(CHECKOUT, "crates", "zkdsl_compiler")
GUEST_EXPORT = os.path.join(LEAN_VM, "scripts", "target", "release", "guest-export")

# (what the compiler says, what the front end says, why the two may differ)
EXPECTED = [
    (r"^reject .*follows the function's first call", r"^accept",
     "HeapBuf hoisting (lower/hoist.rs), which the front end does not make (Expand.lean's docstring)"),
    (r"^ok$", r"^fail .*of unwritten bits",
     "the interpreter refuses a hint reading an unwritten cell, which the executor reads as zero"),
    (r"^fail DEREF address is not a g-power", r"^ok$",
     "the interpreter checks an address's validity only at a range check (Interp.lean's docstring)"),
]

ESCAPES = {"n": "\n", "t": "\t", "r": "\r", "0": "\0", "\\": "\\", "'": "'", '"': '"'}


def rust_string_literals(text):
    """The string literals of a Rust source, decoded: plain, byte and raw ones; comments and character
    literals skipped."""
    out, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("//", i):
            i = text.find("\n", i)
            i = n if i < 0 else i
        elif text.startswith("/*", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/*", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("*/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        elif (m := re.match(r"b?r(#*)\"", text[i:])) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            close = '"' + m.group(1)
            start = i + m.end()
            end = text.find(close, start)
            out.append(text[start:end])
            i = end + len(close)
        elif c == '"' or (c == "b" and text.startswith('b"', i)):
            i += 2 if c == "b" else 1
            s = []
            while i < n and text[i] != '"':
                if text[i] == "\\":
                    e = text[i + 1]
                    if e == "\n":
                        i += 2
                        while i < n and text[i] in " \t\n\r":
                            i += 1
                        continue
                    if e == "u":
                        close = text.index("}", i)
                        s.append(chr(int(text[i + 3:close], 16)))
                        i = close + 1
                        continue
                    if e == "x":
                        s.append(chr(int(text[i + 2:i + 4], 16)))
                        i += 4
                        continue
                    s.append(ESCAPES.get(e, e))
                    i += 2
                else:
                    s.append(text[i])
                    i += 1
            out.append("".join(s))
            i += 1
        elif c == "'":
            # a character literal ('x', '\n', '\'', '\u{..}'), else a lifetime or label
            m = re.match(r"'(\\u\{[0-9a-fA-F]+\}|\\.|[^\\'])'", text[i:])
            i += m.end() if m else 1
        else:
            i += 1
    return out


def sources():
    """The test programs, as (name, text)."""
    programs = os.path.join(COMPILER, "tests", "programs")
    for f in sorted(os.listdir(programs)):
        if f.endswith(".py"):
            yield "program_" + f[:-3], open(os.path.join(programs, f)).read()
    seen = set()
    rust = []
    for root, _, files in os.walk(COMPILER):
        if "/target" in root:
            continue
        rust += [os.path.join(root, f) for f in files if f.endswith(".rs")]
    for path in sorted(rust):
        stem = os.path.relpath(path, COMPILER).replace("/", "_")[:-3]
        for k, s in enumerate(rust_string_literals(open(path).read())):
            if "def " in s and "main" in s and s not in seen:
                seen.add(s)
                if "from snark_lib" not in s:
                    s = "from snark_lib import *\n\n\n" + s
                yield f"{stem}_{k}", s


# Cases per Lean run, the most memory a run may hold, and the longest it may last.
CHUNK = 40
MEMORY = 8 << 30
SECONDS = 300


def resident(pid):
    """The bytes resident in `pid` and its descendants (`lake env` runs `lean` as its child)."""
    total, todo = 0, [pid]
    while todo:
        p = todo.pop()
        try:
            with open(f"/proc/{p}/statm") as f:
                total += int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
            for task in os.listdir(f"/proc/{p}/task"):
                with open(f"/proc/{p}/task/{task}/children") as f:
                    todo += [int(c) for c in f.read().split()]
        except OSError:
            pass
    return total


def run_cases(work, label, paths):
    """The compiler's and the front end's verdicts on `paths`, by case; the front end's `None` if its run did not
    finish."""
    lean_file, tsv = os.path.join(work, label + ".lean"), os.path.join(work, label + ".tsv")
    subprocess.run([GUEST_EXPORT, "--front-end-diff", lean_file, tsv] + paths, check=True,
                   stderr=subprocess.DEVNULL)
    rust = table(open(tsv).read())
    if not rust:
        return rust, {}
    out = os.path.join(work, label + ".out")
    with open(out, "w") as stdout:
        proc = subprocess.Popen(["lake", "env", "lean", "--run", lean_file], cwd=LEAN_VM, stdout=stdout,
                                stderr=subprocess.DEVNULL, start_new_session=True)
        start = time.monotonic()
        while proc.poll() is None:
            if time.monotonic() - start > SECONDS or resident(proc.pid) > MEMORY:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                return rust, None
            time.sleep(0.2)
    lean = table(open(out).read())
    if proc.returncode != 0 or set(lean) != set(rust):
        return rust, None
    return rust, lean


def table(text):
    rows = {}
    for line in text.splitlines():
        parts = line.split("\t")
        if len(parts) >= 2:
            rows[parts[0]] = parts[1:]
    return rows


def main():
    keep = sys.argv[sys.argv.index("--keep") + 1] if "--keep" in sys.argv else None
    work = keep or tempfile.mkdtemp()
    os.makedirs(work, exist_ok=True)
    paths = []
    for name, text in sources():
        path = os.path.join(work, name + ".py")
        open(path, "w").write(text)
        paths.append(path)
    rust, lean = {}, {}
    for k in range(0, len(paths), CHUNK):
        r, l = run_cases(work, f"chunk{k // CHUNK}", paths[k:k + CHUNK])
        if l is None:
            # One of these did not finish: run them one by one, to name it.
            r, l = {}, {}
            for path in paths[k:k + CHUNK]:
                r1, l1 = run_cases(work, os.path.basename(path)[:-3], [path])
                r.update(r1)
                l.update(l1 if l1 is not None else {name: ["did not finish (out of memory or time)"] for name in r1})
        rust.update(r)
        lean.update(l)

    def outcome(parts, i):
        return parts[i] if len(parts) > i else ""

    agree, expected, unexpected = 0, [], []
    for name in rust:
        r, l = rust[name], lean[name]
        r_ok, l_ok = r[0] == "accept", l[0] == "accept"
        pairs = [(r[0], l[0])] if r_ok != l_ok or not l[0].startswith(("accept", "reject")) else []
        if r_ok and l_ok:
            for i in (1, 2):
                ro, lo = outcome(r, i), outcome(l, i)
                if (ro == "ok") != (lo == "ok"):
                    pairs.append((ro, lo))
        if not pairs:
            agree += 1
            continue
        why = next((w for (rp, lp, w) in EXPECTED if all(re.search(rp, a) and re.search(lp, b) for a, b in pairs)),
                   None)
        line = f"{name}: compiler `{' | '.join(r)}`, front end `{' | '.join(l)}`"
        (expected if why else unexpected).append(line + (f" ({why})" if why else ""))
    print(f"front-end-diff: {len(rust)} programs, {agree} agree, {len(expected)} expected disagreements, "
          f"{len(unexpected)} unexpected")
    for line in expected:
        print("  expected: " + line)
    for line in unexpected:
        print("  DIFFERS: " + line)
    if not keep:
        for f in os.listdir(work):
            os.remove(os.path.join(work, f))
        os.rmdir(work)
    sys.exit(1 if unexpected else 0)


if __name__ == "__main__":
    main()
