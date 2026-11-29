//! The aggregation guest's source AST, after `placeholder_map`, as the Lean data
//! `LeanVM/Guest/Data/Source.lean` (`LeanVM.Guest.Source`'s types), which the Lean expansion
//! lowers to the core IR, its constants and constant arrays apart in
//! `LeanVM/Guest/Data/Consts.lean`; and the compiler's test programs
//! (`crates/zkdsl_compiler/tests/programs`) with their public inputs and witness streams, as
//! `tests/LeanVMTests/Guest/Programs.lean`.
//! Ported from the BLAKE2s-era `guest_source_lean`; new at `keccak-gkr`: `Expr::ListComp`
//! (`.listComp body var lo hi`, a `keccak_cells` argument).

use super::*;
use crate::compiler_overlay::{
    Ast, Expr, ForBound, Func, LtBound, ParamKind, Shape, Stmt, StmtKind, compile, parse, parse_const,
    parse_with_constants,
};
use lean_vm_core::cpu::from_scalar;
use primitives::field::F128;
use std::fmt::Write as _;

fn string(s: &str) -> String {
    format!("{s:?}")
}

fn list(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(", "))
}

fn expr(e: &Expr) -> String {
    let bin = |c: &str, a: &Expr, b: &Expr| format!("(.{c} {} {})", expr(a), expr(b));
    match e {
        Expr::Lit(n) => format!("(.lit {n})"),
        Expr::Gen => ".gen".into(),
        Expr::GPow(k) => format!("(.gpow {k})"),
        Expr::GenPow(x) => format!("(.genPow {})", expr(x)),
        Expr::Pow(a, b) => bin("pow", a, b),
        Expr::Var(v) => format!("(.var {})", string(v)),
        Expr::Add(a, b) => bin("add", a, b),
        Expr::Mul(a, b) => bin("mul", a, b),
        Expr::Sub(a, b) => bin("sub", a, b),
        Expr::Div(a, b) => bin("div", a, b),
        Expr::Mod(a, b) => bin("mod", a, b),
        Expr::FieldDiv(a, b) => bin("fdiv", a, b),
        Expr::Call(f, args) => format!("(.call {} {})", string(f), list(args.iter().map(expr))),
        Expr::HeapBuf(n) => format!("(.heapBuf {n})"),
        Expr::HeapBufDyn(x) => format!("(.heapBufDyn {})", expr(x)),
        Expr::StackBuf(n) => format!("(.stackBuf {n})"),
        Expr::Index(a, i) => bin("index", a, i),
        Expr::Slice(a, lo, hi) => format!("(.slice {} {} {})", expr(a), expr(lo), expr(hi)),
        Expr::ListLit(es) => format!("(.list {})", list(es.iter().map(expr))),
        Expr::ListComp(body, var, lo, hi) => {
            format!("(.listComp {} {} {} {})", expr(body), string(var), expr(lo), expr(hi))
        }
    }
}

fn exprs(es: &[Expr]) -> String {
    list(es.iter().map(expr))
}

fn block(body: &[Stmt], indent: usize) -> String {
    if body.is_empty() {
        return "[]".into();
    }
    let pad = " ".repeat(indent);
    let items: Vec<String> = body.iter().map(|s| format!("{pad}{}", stmt(s, indent))).collect();
    format!("[\n{}]", items.join(",\n"))
}

fn stmt(s: &Stmt, indent: usize) -> String {
    let inner = indent + 2;
    let kind = match &s.kind {
        StmtKind::Let(x, e) => format!(".let_ {} {}", string(x), expr(e)),
        StmtKind::LetTuple(xs, f, args) => format!(
            ".letTuple {} {} {}",
            list(xs.iter().map(|x| string(x))),
            string(f),
            exprs(args)
        ),
        StmtKind::AssertEq(a, b) => format!(".assertEq {} {}", expr(a), expr(b)),
        StmtKind::AssertNe(a, b) => format!(".assertNe {} {}", expr(a), expr(b)),
        StmtKind::AssertLt(e, bound) => format!(
            ".assertLt {} {}",
            expr(e),
            match bound {
                LtBound::Const(k) => format!("(.const {k})"),
                LtBound::Runtime(b) => format!("(.runtime {})", expr(b)),
            }
        ),
        StmtKind::Call(f, args) => format!(".call {} {}", string(f), exprs(args)),
        StmtKind::HintWitness { dest, name } => format!(".hintWitness {} {}", expr(dest), string(name)),
        StmtKind::LetHintWitness { name, stream } => format!(".letHintWitness {} {}", string(name), string(stream)),
        StmtKind::Print { label, value } => format!(".print {} {}", string(label), expr(value)),
        StmtKind::If {
            eq,
            lhs,
            rhs,
            then,
            els,
            force_const,
        } => format!(
            ".ite {eq} {} {} {} {} {force_const}",
            expr(lhs),
            expr(rhs),
            block(then, inner),
            block(els, inner)
        ),
        // an arm a line: Lean's `.ilean` output finds a reference's position by walking its line from the start,
        // so a long line of references costs time quadratic in its length
        StmtKind::Match { targets, x, arms } => {
            let pad = " ".repeat(inner);
            let arms: Vec<String> = arms.iter().map(|a| format!("{pad}{}", expr(a))).collect();
            format!(".match_ {} {} [\n{}]", exprs(targets), expr(x), arms.join(",\n"))
        }
        StmtKind::Store(a, i, v) => format!(".store {} {} {}", expr(a), expr(i), expr(v)),
        StmtKind::For { var, lo, hi, body } => format!(
            ".for_ {} {lo} {} {}",
            string(var),
            match hi {
                ForBound::Const(k) => format!("(.const {k})"),
                ForBound::Runtime(b) => format!("(.runtime {})", expr(b)),
            },
            block(body, inner)
        ),
        StmtKind::Unroll { var, lo, hi, body } => {
            format!(
                ".unroll {} {} {} {}",
                string(var),
                expr(lo),
                expr(hi),
                block(body, inner)
            )
        }
        StmtKind::Return(es) => format!(".ret {}", exprs(es)),
        StmtKind::CallIfNe(a, b, f, args) => {
            format!(".callIfNe {} {} {} {}", expr(a), expr(b), string(f), exprs(args))
        }
    };
    format!(".mk {} ({kind})", s.line)
}

fn shape(s: &Shape) -> String {
    match s {
        Shape::Scalar => ".scalar".into(),
        Shape::StackBuf(n) => format!("(.stackBuf {n})"),
    }
}

fn func(f: &Func) -> String {
    func_at(f, 2)
}

fn func_at(f: &Func, indent: usize) -> String {
    let pad = " ".repeat(indent + 2);
    let params = list(f.params.iter().map(|p| {
        let kind = match p.kind {
            ParamKind::Const => ".const".into(),
            ParamKind::Runtime(s) => format!("(.runtime {})", shape(&s)),
        };
        format!("⟨{}, {kind}⟩", string(&p.name))
    }));
    format!(
        "{{ name := {}, params := {params}, returnShapes := {},\n{pad}inline := {},\n{pad}body := {} }}",
        string(&f.name),
        list(f.return_shapes.iter().map(shape)),
        f.inline,
        block(&f.body, indent + 4)
    )
}

fn render_consts(ast: &Ast, consts: &[(String, String)], kbc: usize) -> String {
    let mut out = String::new();
    writeln!(
        out,
        "/-\n  LeanVM.Guest.Data.Consts\n\n  Generated by `guest-export` \
         (lean_vm/scripts/guest-export); do not\n  edit. The aggregation \
         guest's constants after `placeholder_map`.\n-/\n\nmodule\n\n\
         /-!\n# The aggregation guest's constants\n\nThe global constants of `guests/lean_ethereum.py`, \
         `const_NAME`, the literals the compiler substitutes for them\nwith the deployed placeholders \
         (`placeholder_map`, at the bytecode's log size `bytecodeLog`), and its constant\narrays, \
         `arr_NAME`. Apart from the source (`Data/Source.lean`), so that what reads only constants does not\nsee the functions' \
         bodies.\n-/\n\nnamespace LeanVM.Guest.Data\n\n@[expose] public section\n\n/-- The log size of the bytecode \
         the placeholders are computed for. -/\ndef bytecodeLog : Nat := {kbc}\n"
    )
    .unwrap();
    for (name, value) in consts {
        writeln!(out, "/-- The global constant `{name}`. -/\ndef const_{name} : Nat := {value}\n").unwrap();
    }
    for (name, values) in &ast.const_arrays {
        let items = list(values.iter().map(|v| format!("({}, {})", v.c0, v.c1)));
        writeln!(
            out,
            "/-- The constant array `{name}`. -/\ndef arr_{name} : List (Nat × Nat) :=\n  {items}\n"
        )
        .unwrap();
    }
    writeln!(out, "end\nend LeanVM.Guest.Data").unwrap();
    out
}

fn render(ast: &Ast) -> String {
    let mut out = String::new();
    writeln!(
        out,
        "/-\n  LeanVM.Guest.Data.Source\n\n  Generated by `guest-export` \
         (lean_vm/scripts/guest-export); do not\n  edit. The aggregation \
         guest's source AST after `placeholder_map`.\n-/\n\nmodule\n\npublic import LeanVM.Guest.Source\n\
         public import LeanVM.Guest.Data.Consts\n\n\
         /-!\n# The aggregation guest's source\n\n`guests/lean_ethereum.py` as \
         `zkdsl_compiler::parse_with_replacements` returns it with\nthe deployed placeholders \
         (`placeholder_map`, at the bytecode's log size `bytecodeLog`): one definition\nper \
         function, then the program over them and the constant arrays (`Data/Consts.lean`, with the global\nconstants).\n-/\n\nnamespace LeanVM.Guest.Data\n\n\
         open LeanVM.Guest.Source\n\n@[expose] public section\n"
    )
    .unwrap();
    for f in &ast.funcs {
        writeln!(
            out,
            "/-- `{}`. -/\ndef fn_{} : Func :=\n  {}\n",
            f.name,
            f.name,
            func(f)
        )
        .unwrap();
    }
    let funcs = list(ast.funcs.iter().map(|f| format!("fn_{}", f.name)));
    let arrays = list(
        ast.const_arrays
            .iter()
            .map(|(name, _)| format!("({}, arr_{name})", string(name))),
    );
    writeln!(
        out,
        "/-- The guest. -/\ndef guest : Program :=\n  ⟨{funcs},\n   {arrays}⟩\n\nend\nend LeanVM.Guest.Data"
    )
    .unwrap();
    out
}

fn word(x: E) -> String {
    format!("({}, {})", x.c0, x.c1)
}

/// The compiler's test programs, each with the public input and the witness streams its
/// annotations declare (`zkdsl_compiler/tests/suite/py_source.rs`).
fn render_programs() -> String {
    let dir = concat!(env!("LEANVM_DIR"), "/crates/zkdsl_compiler/tests/programs");
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "py"))
        .collect();
    paths.sort();
    let mut out = String::from(
        "/-\n  LeanVMTests.Guest.Programs\n\n  Generated by `guest-export` \
         (lean_vm/scripts/guest-export); do not\n  edit. The compiler's \
         test programs, `crates/zkdsl_compiler/tests/programs/*.py`.\n-/\n\nimport LeanVM.Guest.Source\n\n\
         namespace LeanVMTests.Guest.Programs\n\nopen LeanVM.Guest.Source\n\n/-- A test program: its AST, \
         the public input it publishes and its witness streams, each word as its limbs. -/\n\
         structure TestProgram where\n  name : String\n  program : Program\n  publicInput : List (Nat × Nat)\n  \
         streams : List (String × List (List (Nat × Nat)))\n\n",
    );
    let mut names = Vec::new();
    for path in paths {
        let file = path.file_stem().unwrap().to_string_lossy().into_owned();
        let src = std::fs::read_to_string(&path).unwrap();
        let ast = parse(&src).unwrap();
        let mut public = vec![E::new(0, 0); 2];
        let mut streams: BTreeMap<String, Vec<Vec<E>>> = BTreeMap::new();
        for line in src.lines().map(str::trim) {
            if let Some(rest) = line.strip_prefix("# public_input:") {
                public = rest.split(',').map(|s| parse_const(s).unwrap()).collect();
            }
            if let Some(rest) = line.strip_prefix("# witness ") {
                let (name, vals) = rest.split_once(':').unwrap();
                let entry = vals.split(',').map(|s| parse_const(s).unwrap()).collect();
                streams.entry(name.trim().to_string()).or_default().push(entry);
            }
        }
        let funcs = list(ast.funcs.iter().map(|f| format!("\n    {}", func_at(f, 4))));
        let arrays = list(ast.const_arrays.iter().map(|(name, values)| {
            format!(
                "({}, {})",
                string(name),
                list(values.iter().map(|v| format!("({}, {})", v.c0, v.c1)))
            )
        }));
        let streams = list(streams.iter().map(|(k, es)| {
            format!(
                "({}, {})",
                string(k),
                list(es.iter().map(|e| list(e.iter().map(|&x| word(x)))))
            )
        }));
        writeln!(
            out,
            "/-- `{file}.py`. -/\ndef prog_{file} : TestProgram where\n  name := {}\n  program := ⟨{funcs},\n    {arrays}⟩\n  \
             publicInput := {}\n  streams := {streams}\n",
            string(&file),
            list(public.iter().map(|&x| word(x)))
        )
        .unwrap();
        names.push(format!("prog_{file}"));
    }
    writeln!(
        out,
        "/-- Every test program. -/\ndef all : List TestProgram := {}\n\nend LeanVMTests.Guest.Programs",
        list(names)
    )
    .unwrap();
    out
}


/// `Consts.lean`, `Source.lean` and `Programs.lean`.
pub fn files() -> Vec<File> {
    let kbc = guest().prog.len().trailing_zeros() as usize;
    let (ast, consts) = parse_with_constants(GUEST_SOURCE, &placeholder_map(kbc))
        .expect("the repository aggregation guest must parse");
    // The AST is the one the deployed bytecode was compiled from.
    let recompiled = compile(&ast);
    assert!(
        recompiled.prog.iter().map(bytecode::lean_op).eq(guest().prog.iter().map(bytecode::lean_op)),
        "the exported AST does not compile to the deployed guest"
    );
    vec![
        File {
            path: "LeanVM/Guest/Data/Consts.lean".into(),
            text: render_consts(&ast, &consts, kbc),
        },
        File {
            path: "LeanVM/Guest/Data/Source.lean".into(),
            text: render(&ast),
        },
        File {
            path: "tests/LeanVMTests/Guest/Programs.lean".into(),
            text: render_programs(),
        },
    ]
}

/// One test program's verdicts in the compiler and the stable executor, for `scripts/front-end-diff.py`:
/// whether it compiles (or the compiler's message), and for a compiled one whether it runs on its public input and
/// witness streams, and on the public input with its first word plus one. A run that reads a cell nothing wrote
/// fails, as the prover refuses it.
fn rust_verdicts(ast: &Ast, public: &[E], streams: &BTreeMap<String, Vec<Vec<E>>>) -> [String; 3] {
    let message = |e: Box<dyn std::any::Any + Send>| {
        let text = e
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_default();
        text.replace(['\t', '\n'], " ")
    };
    let program = match std::panic::catch_unwind(|| compile(ast)) {
        Ok(compiled) => isa::Program::from(compiled),
        Err(e) => return [format!("reject {}", message(e)), String::new(), String::new()],
    };
    let witness: Vec<(String, Vec<Vec<F128>>)> = (streams.iter())
        .map(|(name, entries)| {
            (
                name.clone(),
                entries
                    .iter()
                    .map(|e| e.iter().map(|&x| from_scalar(x)).collect())
                    .collect(),
            )
        })
        .collect();
    let runs = |first: E| {
        let public_input = [from_scalar(first), from_scalar(public[1])];
        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            lean_vm_core::cpu::execute(&program, &witness, public_input)
        }));
        match run {
            Ok(Ok(e)) if e.unconstrained_reads.is_empty() => "ok".to_string(),
            Ok(Ok(e)) => format!("fail unconstrained reads {:?}", e.unconstrained_reads),
            Ok(Err(e)) => format!("fail {}", e.to_string().replace(['\t', '\n'], " ")),
            Err(e) => format!("fail panic {}", message(e)),
        }
    };
    [
        "accept".into(),
        runs(public[0]),
        runs(E::new(public[0].c0 ^ 1, public[0].c1)),
    ]
}

/// `guest-export --front-end-diff <out.lean> <out.tsv> <program.py>...`: each program that parses, with the
/// public input and the witness streams its `# public_input:` and `# witness` lines declare, as a
/// `LeanVM.Cli.FrontEndDiff.Case` in the Lean file, whose `main` prints the front end's verdicts, and the
/// compiler's and the stable executor's in the TSV, one line per case (`rust_verdicts`). A program that does not
/// parse is no case: the front end starts from `parse`'s AST.
pub fn front_end_diff(paths: &[String]) -> (String, String) {
    let mut lean =
        String::from("import LeanVM.Cli.FrontEndDiff\n\nopen LeanVM.Guest.Source LeanVM.Cli.FrontEndDiff\n\n");
    let mut tsv = String::new();
    let mut names = Vec::new();
    for path in paths {
        let name = std::path::Path::new(path)
            .file_stem()
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let src = std::fs::read_to_string(path).unwrap();
        let Ok(ast) = parse(&src) else {
            continue;
        };
        let mut public = vec![E::new(0, 0); 2];
        let mut streams: BTreeMap<String, Vec<Vec<E>>> = BTreeMap::new();
        let mut annotated = true;
        for line in src.lines().map(str::trim) {
            if let Some(rest) = line.strip_prefix("# public_input:") {
                match rest.split(',').map(parse_const).collect::<Result<Vec<_>, _>>() {
                    Ok(words) if words.len() == 2 => public = words,
                    _ => annotated = false,
                }
            }
            if let Some((name, vals)) = line.strip_prefix("# witness ").and_then(|rest| rest.split_once(':')) {
                match vals.split(',').map(parse_const).collect::<Result<Vec<_>, _>>() {
                    Ok(entry) => streams.entry(name.trim().to_string()).or_default().push(entry),
                    Err(_) => annotated = false,
                }
            }
        }
        if !annotated {
            continue;
        }
        let [compiled, run, perturbed] = rust_verdicts(&ast, &public, &streams);
        writeln!(tsv, "{name}\t{compiled}\t{run}\t{perturbed}").unwrap();
        let funcs = list(ast.funcs.iter().map(|f| format!("\n    {}", func_at(f, 4))));
        let arrays = list(ast.const_arrays.iter().map(|(array, values)| {
            format!(
                "({}, {})",
                string(array),
                list(values.iter().map(|v| format!("({}, {})", v.c0, v.c1)))
            )
        }));
        let streams = list(streams.iter().map(|(k, es)| {
            format!(
                "({}, {})",
                string(k),
                list(es.iter().map(|e| list(e.iter().map(|&x| word(x)))))
            )
        }));
        writeln!(
            lean,
            "def case{} : Case where\n  name := {}\n  program := ⟨{funcs},\n    {arrays}⟩\n  \
             publicInput := {}\n  streams := {streams}\n",
            names.len(),
            string(&name),
            list(public.iter().map(|&x| word(x)))
        )
        .unwrap();
        names.push(format!("case{}", names.len()));
    }
    writeln!(lean, "def main : IO Unit := run {}", list(names)).unwrap();
    (lean, tsv)
}
