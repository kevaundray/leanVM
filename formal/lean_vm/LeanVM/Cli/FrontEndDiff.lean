/-
  LeanVM.Cli.FrontEndDiff

  The front end's side of the differential test against the compiler (`scripts/front-end-diff.py`).
  No proof imports it.
-/

module

public import LeanVM.Guest.Expand
public import LeanVM.Guest.Interp

/-!
# The front end on the compiler's test programs

`scripts/front-end-diff.py` gathers the compiler's test programs, `guest-export --front-end-diff`
writes each as `parse` gives it (a `Case`, the format of `tests/LeanVMTests/Guest/Programs.lean`)
into a module whose `main` is `run` on them, and the script compares what this prints with what the
compiler and the Rust executor did. Per case, one tab-separated line: its name, then whether the
front end expands it (`Expand.expandProgram`), and, for an expanded one, whether its expansion runs
(`LeanVM.Guest.Interp.run`) on the case's public input and witness streams and on the public input
with its first word plus one. A run is cut at `fuel` calls, which the compiler's test programs stay
far below.
-/

@[expose] public section

namespace LeanVM.Cli.FrontEndDiff

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Source LeanVM.Guest.Interp

/-- A test program: its name, its AST, its public input's two words and its witness streams, each
word as its two limbs. -/
structure Case where
  name : String
  program : Program
  publicInput : List (Nat × Nat)
  streams : List (String × List (List (Nat × Nat)))

/-- The most calls a run makes. -/
def fuel : Nat := 100000

/-- `g^i ↦ i` below `2^17`, the interpreter's discrete logarithm. -/
def logs : Std.HashMap Nat Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  let mut x : K := 1
  for i in List.range (2 ^ 17) do
    m := m.insert (keyOf x) i
    x := x * g
  return m

/-- A word of its two limbs. -/
def wordOf (c : Nat × Nat) : E := word c.1 c.2

/-- One line of text: tabs and line breaks as spaces. -/
def oneLine (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '\t' || c == '\n' then ' ' else c)

/-- Whether the expansion `fns` runs on the public input `pi` and the case's streams. -/
def runs (t : Case) (fns : Core.Program) (pi : List E) : String :=
  let cfg : Cfg := {
    program := fns,
    initMem := fun a => if a == gpowK 0 then pi[0]? else if a == gpowK 1 then pi[1]? else none,
    dlog := fun a => logs[keyOf a]?,
    streams := t.streams.map fun (s, es) => (s, es.map (·.map wordOf)) }
  match run cfg 1 [] fuel with
  | .ok _ => "ok"
  | .error e => s!"fail {oneLine e}"

/-- The line of a case. -/
def line (t : Case) : String :=
  match Expand.expandProgram t.program with
  | .error e => s!"{t.name}\treject {oneLine e}"
  | .ok fns =>
    let pi := t.publicInput.map wordOf
    s!"{t.name}\taccept\t{runs t fns pi}\t{runs t fns [pi[0]! + 1, pi[1]!]}"

/-- Print every case's line. -/
def run (cases : List Case) : IO Unit := do
  let out ← IO.getStdout
  for t in cases do
    out.putStrLn ((line t).take 600).toString
    out.flush

end LeanVM.Cli.FrontEndDiff
