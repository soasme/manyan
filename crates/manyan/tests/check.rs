use std::path::Path;
use std::time::Duration;

use manyan::{Error, Options, Simulate, Status, Value, check};

const DIE_HARD: &str = r#"---- MODULE DieHard ----
EXTENDS Naturals
VARIABLES small, big
Init == small = 0 /\ big = 0
Min(m, n) == IF m < n THEN m ELSE n
Next == \/ small' = 3 /\ big' = big
        \/ big' = 5 /\ small' = small
        \/ small' = 0 /\ big' = big
        \/ big' = 0 /\ small' = small
        \/ small' = small - Min(small, 5 - big) /\ big' = big + Min(small, 5 - big)
        \/ big' = big - Min(big, 3 - small) /\ small' = small + Min(big, 3 - small)
NotSolved == big /= 4
====
"#;

fn write_spec(dir: &Path, name: &str, body: &str, cfg: &str) -> std::path::PathBuf {
    std::fs::write(dir.join(format!("{name}.tla")), format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
    std::fs::write(dir.join(format!("{name}.cfg")), cfg).unwrap();
    dir.join(name)
}

fn cycle(dir: &Path, prop: &str, fair: bool) -> std::path::PathBuf {
    let fairness = if fair { " /\\ WF_x(Next)" } else { "" };
    write_spec(
        dir,
        "L",
        &format!(
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nSpec == Init /\\ [][Next]_x{fairness}\nP == {prop}"
        ),
        "SPECIFICATION Spec\nPROPERTY P\n",
    )
}

fn rec(fields: &[(&str, Value)]) -> Value {
    Value::Function(fields.iter().map(|(k, v)| (Value::Str((*k).into()), v.clone())).collect())
}

#[test]
fn invariant_violation_die_hard() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("DieHard.tla"), DIE_HARD).unwrap();
    std::fs::write(dir.path().join("DieHard.cfg"), "INIT Init\nNEXT Next\nINVARIANT NotSolved\n").unwrap();

    let outcome = check(&dir.path().join("DieHard"), &Options::default()).unwrap();
    assert_eq!(outcome.status, Status::Safety, "{}", outcome.output);
    assert_eq!(outcome.violated, ["NotSolved"]);
    assert_eq!(outcome.states.len(), 7);
    assert_eq!(outcome.states[0].field("small"), Some(&Value::Int(0)));
    assert_eq!(outcome.states[0].field("big"), Some(&Value::Int(0)));
    assert_eq!(outcome.states.last().unwrap().field("small"), Some(&Value::Int(3)));
    assert_eq!(outcome.states.last().unwrap().field("big"), Some(&Value::Int(4)));
    assert_eq!(outcome.actions.len(), 7);
    assert_eq!(outcome.actions[0].field("name"), Some(&Value::Str("Init".into())));
    for a in &outcome.actions[1..] {
        assert_eq!(a.field("name"), Some(&Value::Str("Next".into())));
    }
    let loc = outcome.actions[1].field("location").expect("action location");
    assert_eq!(loc.field("module"), Some(&Value::Str("DieHard".into())));
    assert_eq!(loc.field("beginLine"), Some(&Value::Int(7)));
    assert_eq!(loc.field("beginColumn"), Some(&Value::Int(12)));
    assert_eq!(loc.field("endLine"), Some(&Value::Int(7)));
    assert_eq!(loc.field("endColumn"), Some(&Value::Int(37)));
    assert_eq!(outcome.loop_to, None);
    assert_eq!((outcome.generated, outcome.distinct, outcome.left, outcome.depth), (Some(73), Some(14), Some(1), Some(7)));
    assert!(outcome.output.contains("Invariant NotSolved is violated"));

    // A second check in the same process (and passing .tla explicitly) gives the exact same result
    let again = check(&dir.path().join("DieHard.tla"), &Options::default()).unwrap();
    assert_eq!(again.status, outcome.status);
    assert_eq!(again.states, outcome.states);
    assert_eq!(again.actions, outcome.actions);
    assert_eq!(again.violated, outcome.violated);
}

#[test]
fn all_value_kinds_and_display() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        dir.path(),
        "V",
        r##"EXTENDS Naturals
CONSTANT M
VARIABLES t, r, f, s, e, m, g
Init == t = <<1, "a", TRUE>> /\ r = [a |-> {1, 2}, tla |-> "M"] /\ f = [i \in {0, 1} |-> i = 0]
  /\ s = {[a |-> 1], [a |-> 2]} /\ e = {} /\ m = M /\ g = [k \in {"a b", "#tla"} |-> 0]
Next == UNCHANGED <<t, r, f, s, e, m, g>>
Inv == m # M"##,
        "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let outcome = check(&spec, &Options::default()).unwrap();
    assert_eq!(outcome.status, Status::Safety, "{}", outcome.output);
    let state = &outcome.states[0];

    assert_eq!(state.field("t"), Some(&Value::Tuple(vec![Value::Int(1), Value::Str("a".into()), Value::Bool(true)])));
    assert_eq!(state.field("r"), Some(&rec(&[("a", Value::Set(vec![Value::Int(1), Value::Int(2)])), ("tla", Value::Str("M".into()))])));
    assert_eq!(state.field("f"), Some(&Value::Function(vec![(Value::Int(0), Value::Bool(true)), (Value::Int(1), Value::Bool(false))])));
    assert_eq!(state.field("s"), Some(&Value::Set(vec![rec(&[("a", Value::Int(1))]), rec(&[("a", Value::Int(2))])])));
    assert_eq!(state.field("e"), Some(&Value::Set(vec![])));
    assert_eq!(state.field("m"), Some(&Value::Model("M".into())));
    let g = state.field("g").expect("g");
    assert_eq!(g.field("a b"), Some(&Value::Int(0)));
    assert_eq!(g.field("#tla"), Some(&Value::Int(0)));

    // Value::field edge cases
    assert_eq!(state.field("missing"), None);
    assert_eq!(Value::Int(1).field("x"), None);

    // Value::Display formatting for every variant
    assert_eq!(Value::Bool(true).to_string(), "TRUE");
    assert_eq!(Value::Bool(false).to_string(), "FALSE");
    assert_eq!(Value::Int(-7).to_string(), "-7");
    assert_eq!(Value::Str("hi".into()).to_string(), "\"hi\"");
    assert_eq!(Value::Model("M".into()).to_string(), "M");
    assert_eq!(Value::Other("Nat".into()).to_string(), "Nat");
    assert_eq!(Value::Tuple(vec![Value::Int(1), Value::Bool(false)]).to_string(), "<<1, FALSE>>");
    assert_eq!(Value::Set(vec![Value::Int(1), Value::Int(2)]).to_string(), "{1, 2}");
    assert_eq!(
        Value::Function(vec![(Value::Int(0), Value::Bool(true)), (Value::Int(1), Value::Bool(false))]).to_string(),
        "(0 :> TRUE @@ 1 :> FALSE)"
    );
    // as TLC prints them (the strings here are what `manyan` prints for the same values)
    let s = |x: &str| Value::Str(x.into());
    let f = |pairs: &[(Value, i64)]| Value::Function(pairs.iter().map(|(k, v)| (k.clone(), Value::Int(*v))).collect()).to_string();
    assert_eq!(f(&[(s("small"), 0), (s("big"), 5)]), "[small |-> 0, big |-> 5]");
    assert_eq!(f(&[(s("a b"), 1)]), "(\"a b\" :> 1)");
    assert_eq!(f(&[(s("1"), 1)]), "(\"1\" :> 1)");
    assert_eq!(f(&[(s("WF_x"), 1)]), "(\"WF_x\" :> 1)");
    assert_eq!(f(&[(Value::Int(1), 7), (Value::Int(2), 8)]), "<<7, 8>>");
    assert_eq!(f(&[]), "<<>>");
    assert_eq!(Value::Str("é\"\\\n\u{1}".into()).to_string(), "\"é\\\"\\\\\\n\u{1}\"");
}

#[test]
fn liveness_lasso_and_stuttering() {
    let dir = tempfile::tempdir().unwrap();
    let spec = cycle(dir.path(), "<>(x = 5)", true);
    let outcome = check(&spec, &Options::default()).unwrap();
    assert_eq!(outcome.status, Status::Liveness, "{}", outcome.output);
    assert_eq!(outcome.violated, ["P"]);
    assert_eq!(outcome.states, vec![rec(&[("x", Value::Int(0))]), rec(&[("x", Value::Int(1))]), rec(&[("x", Value::Int(2))])]);
    assert_eq!(outcome.loop_to, Some(1));
    let action_names: Vec<_> = outcome.actions.iter().map(|a| a.field("name")).collect();
    assert_eq!(
        action_names,
        vec![
            Some(&Value::Str("Init".into())),
            Some(&Value::Str("Next".into())),
            Some(&Value::Str("Next".into())),
            Some(&Value::Str("Next".into())),
        ]
    );

    // Stuttering counterexample when no fairness is given
    let dir2 = tempfile::tempdir().unwrap();
    let stutter = cycle(dir2.path(), "<>(x = 1)", false);
    let out2 = check(&stutter, &Options::default()).unwrap();
    assert_eq!(out2.status, Status::Liveness, "{}", out2.output);
    assert_eq!(out2.states, vec![rec(&[("x", Value::Int(0))])]);
    assert_eq!(out2.loop_to, Some(1));
    assert_eq!(out2.actions.len(), 2);
}

#[test]
fn passing_spec_counts() {
    let dir = tempfile::tempdir().unwrap();
    let spec = cycle(dir.path(), "[](x < 3)", true);
    let outcome = check(&spec, &Options::default()).unwrap();
    assert_eq!(outcome.status, Status::Ok, "{}", outcome.output);
    assert!(outcome.states.is_empty());
    assert!(outcome.actions.is_empty());
    assert!(outcome.violated.is_empty());
    assert_eq!(outcome.loop_to, None);
    assert_eq!((outcome.generated, outcome.distinct, outcome.left, outcome.depth), (Some(4), Some(3), Some(0), Some(3)));
}

#[test]
fn all_statuses() {
    let dir = tempfile::tempdir().unwrap();

    // Assumption
    let s = write_spec(dir.path(), "Assm", "ASSUME FALSE\nVARIABLE x\nInit == x = 0\nNext == x' = x", "INIT Init\nNEXT Next\n");
    assert_eq!(check(&s, &Options::default()).unwrap().status, Status::Assumption);

    // Deadlock
    let s =
        write_spec(dir.path(), "Dead", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x > 0 /\\ x' = x", "INIT Init\nNEXT Next\n");
    assert_eq!(check(&s, &Options::default()).unwrap().status, Status::Deadlock);

    // Assert
    let s = write_spec(
        dir.path(),
        "Asrt",
        "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == Assert(FALSE, \"boom\") /\\ x' = x",
        "INIT Init\nNEXT Next\n",
    );
    assert_eq!(check(&s, &Options::default()).unwrap().status, Status::Assert);

    // Eval failure
    let s = write_spec(dir.path(), "Ev", "EXTENDS Integers\nVARIABLE x\nInit == x = 1 \\div 0\nNext == x' = x", "INIT Init\nNEXT Next\n");
    assert_eq!(check(&s, &Options::default()).unwrap().status, Status::Eval);

    // SafetyEval failure (action-level formula used as an invariant)
    let s = write_spec(
        dir.path(),
        "SafEv",
        "VARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x' = x",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    assert_eq!(check(&s, &Options::default()).unwrap().status, Status::SafetyEval);

    // LivenessEval failure (tautology temporal property)
    let s = write_spec(
        dir.path(),
        "LivEv",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x\nP == <>(x = 7) \\/ (1 = 1)",
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    assert_eq!(check(&s, &Options::default()).unwrap().status, Status::LivenessEval);

    // Parse error
    let s = write_spec(dir.path(), "Parse", "VARIABLE", "INIT Init\n");
    let parse_out = check(&s, &Options::default()).unwrap();
    assert_eq!(parse_out.status, Status::Parse);
    assert!(parse_out.states.is_empty());
    assert_eq!(parse_out.generated, None);

    // Config error
    let s = write_spec(dir.path(), "Cfg", "VARIABLE x\nInit == x = 0\nNext == x' = x", "NOT_A_KEYWORD\n");
    assert_eq!(check(&s, &Options::default()).unwrap().status, Status::Config);

    // Missing spec file -> Status::Config
    assert_eq!(check(&dir.path().join("DoesNotExist"), &Options::default()).unwrap().status, Status::Config);

    // Evaluation error in an action property -> Status::Error(255)
    let s = write_spec(
        dir.path(),
        "Err255",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nSpec == Init /\\ [][Next]_x\nP == [][1 \\div (3 - x') >= 0]_x",
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    assert_eq!(check(&s, &Options::default()).unwrap().status, Status::Error(255));
}

#[test]
fn options_config_deadlock_workers_invariants() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("D.tla"), DIE_HARD.replace("MODULE DieHard", "MODULE D")).unwrap();
    let custom_cfg = dir.path().join("Custom.cfg");
    std::fs::write(&custom_cfg, "INIT Init\nNEXT Next\n").unwrap();

    // Custom config, check_deadlock = false, workers = 0 / 1 / 4 all agree
    for workers in [0, 1, 4] {
        let out = check(
            &dir.path().join("D"),
            &Options { config: Some(custom_cfg.clone()), check_deadlock: false, workers, invariants: Vec::new(), ..Options::default() },
        )
        .unwrap();
        assert_eq!(out.status, Status::Ok, "workers={workers}: {}", out.output);
        assert_eq!(out.distinct, Some(16), "workers={workers}");
    }

    // Multiple invariants via Options::invariants (operator name + inline expression)
    let out = check(
        &dir.path().join("D"),
        &Options {
            config: Some(custom_cfg),
            check_deadlock: false,
            workers: 4,
            invariants: vec!["small <= 3".into(), "NotSolved".into()],
            ..Options::default()
        },
    )
    .unwrap();
    assert_eq!(out.status, Status::Safety, "{}", out.output);
    assert_eq!(out.violated, ["NotSolved"]);
    assert_eq!(out.states.last().unwrap().field("big"), Some(&Value::Int(4)));
}

#[test]
fn standard_modules_available() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        dir.path(),
        "Std",
        r#"EXTENDS Naturals, Sequences, FiniteSets, Bags, TLC, Json
VARIABLE x
Init == x = Cardinality({1, 2, 3}) /\ Len(<<1, 2>>) = 2 /\ ToJson([a |-> 1]) = "{\"a\":1}"
Next == x' = x
Inv == x = 3"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let out = check(&spec, &Options::default()).unwrap();
    assert_eq!(out.status, Status::Ok, "{}", out.output);
    assert_eq!(out.distinct, Some(1));
}

#[test]
fn nul_byte_errors_and_display() {
    let err = check(Path::new("bad\0spec"), &Options::default()).unwrap_err();
    assert!(matches!(err, Error::Nul));
    assert!(!err.to_string().is_empty());

    let err = check(Path::new("Spec"), &Options { config: Some("bad\0cfg".into()), ..Options::default() }).unwrap_err();
    assert!(matches!(err, Error::Nul));

    let err = check(Path::new("Spec"), &Options { invariants: vec!["x = 0".into(), "bad\0inv".into()], ..Options::default() }).unwrap_err();
    assert!(matches!(err, Error::Nul));

    let io_err: Error = std::io::Error::other("boom").into();
    assert!(io_err.to_string().contains("boom"));
    assert!(!Error::Init.to_string().is_empty());
}

#[test]
fn concurrent_checks_are_serialized() {
    let dir = tempfile::tempdir().unwrap();
    let ok_spec =
        write_spec(dir.path(), "Ok", "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 4 /\\ x' = x + 1", "INIT Init\nNEXT Next\n");
    let fail_spec = write_spec(
        dir.path(),
        "Fail",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 3",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );

    let handles: Vec<_> = (0..4)
        .map(|i| {
            let path = if i % 2 == 0 { ok_spec.clone() } else { fail_spec.clone() };
            std::thread::spawn(move || {
                let out = check(&path, &Options { check_deadlock: false, ..Options::default() }).unwrap();
                if i % 2 == 0 {
                    assert_eq!(out.status, Status::Ok, "{}", out.output);
                    assert_eq!(out.distinct, Some(5));
                } else {
                    assert_eq!(out.status, Status::Safety, "{}", out.output);
                    assert_eq!(out.violated, ["Inv"]);
                    assert_eq!(out.states.last().unwrap().field("x"), Some(&Value::Int(3)));
                }
            })
        })
        .collect();

    for h in handles {
        h.join().unwrap();
    }
}

#[test]
fn deep_recursion_on_a_small_stack() {
    // A recursion without end stops with TLC's StackOverflowError however
    // small the caller's stack, not with a crash.
    let dir = tempfile::tempdir().unwrap();
    let inv = write_spec(
        dir.path(),
        "Deep",
        "EXTENDS Integers\nVARIABLE x\nRECURSIVE R(_)\nR(n) == IF n < 0 THEN TRUE ELSE R(n + 1)\nInv == R(x)\nInit == x = 0\nNext == x' = 1 - x",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let prop = write_spec(
        dir.path(),
        "DeepProp",
        "EXTENDS Integers\nVARIABLE x\nx0 == <<x>>\nRECURSIVE R(_)\nR(n) == IF n < 0 THEN TRUE ELSE [][x' = x]_x0 /\\ R(n + 1)\nProp == R(0)\nInit == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x",
        "SPECIFICATION Spec\nPROPERTY Prop\n",
    );
    let n = 100_000;
    let nested = write_spec(
        dir.path(),
        "Nested",
        &format!("VARIABLE x\nInit == x = 0\nNext == x' = x\nInv == {}TRUE{}", "(".repeat(n), ")".repeat(n)),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let out = check(&inv, &Options::default()).unwrap();
            assert_eq!(out.status, Status::Eval, "{}", out.output);
            assert!(out.output.contains("StackOverflowError"), "{}", out.output);
            for spec in [&prop, &nested] {
                let out = check(spec, &Options::default()).unwrap();
                assert_eq!(out.status, Status::Error(255), "{}", out.output);
                assert!(out.output.contains("StackOverflowError"), "{}", out.output);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn simulation_finds_a_violation_and_counts_a_pass() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("DieHard.tla"), DIE_HARD).unwrap();
    std::fs::write(dir.path().join("DieHard.cfg"), "INIT Init\nNEXT Next\nINVARIANT NotSolved\n").unwrap();
    let sim =
        |seed| Options { simulate: Some(Simulate { behaviors: Some(1000), depth: Some(20), seed: Some(seed) }), ..Options::default() };

    // a random walk reaches big = 4, and the same seed the same walk
    let found = check(&dir.path().join("DieHard"), &sim(7)).unwrap();
    assert_eq!(found.status, Status::Safety, "{}", found.output);
    assert_eq!(found.violated, ["NotSolved"]);
    assert_eq!(found.states.last().unwrap().field("big"), Some(&Value::Int(4)));
    assert_eq!(found.actions.len(), found.states.len());
    assert_eq!(check(&dir.path().join("DieHard"), &sim(7)).unwrap().states, found.states);

    // no violation: every behavior made, each of `depth` states
    let spec = cycle(dir.path(), "[](x < 3)", false);
    let ok =
        check(&spec, &Options { simulate: Some(Simulate { behaviors: Some(5), depth: Some(4), seed: Some(1) }), ..Options::default() })
            .unwrap();
    assert_eq!(ok.status, Status::Ok, "{}", ok.output);
    assert!(ok.states.is_empty());
    assert_eq!((ok.generated, ok.distinct), (Some(21), None)); // the initial state, then 5 behaviors of 4 more
    let one =
        check(&spec, &Options { simulate: Some(Simulate { behaviors: Some(0), depth: Some(4), seed: Some(1) }), ..Options::default() })
            .unwrap();
    assert_eq!((one.status, one.generated), (Status::Ok, Some(5)), "{}", one.output); // as num=0, one
}

#[test]
fn trace_validation_finds_the_behavior_or_the_trace_s_first_state_none_has() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("DieHard.tla"), DIE_HARD).unwrap();
    std::fs::write(dir.path().join("DieHard.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let validate = |lines: &[&str]| {
        let trace = dir.path().join("trace.ndjson");
        std::fs::write(&trace, lines.join("\n") + "\n").unwrap();
        let options = Options { check_deadlock: false, validate_trace: Some(trace), ..Options::default() };
        check(&dir.path().join("DieHard"), &options).unwrap()
    };

    // fill the big jug, pour it into the small one: some variables or none a state
    let o = validate(&[r#"{"small": 0, "big": 0}"#, r#"{"big": 5}"#, r#"{}"#]);
    assert_eq!(o.status, Status::Ok, "{}", o.output);
    assert!(o.output.contains("The trace's 3 states are a behavior of the specification."), "{}", o.output);
    assert_eq!(o.depth, Some(3));

    // no step fills both jugs: the behavior of the trace's first 2 states
    let o = validate(&[r#"{"small": 0, "big": 0}"#, r#"{"big": 5}"#, r#"{"small": 3, "big": 5}"#, r#"{"small": 3, "big": 4}"#]);
    assert_ne!(o.status, Status::Ok, "{}", o.output);
    assert!(o.output.contains("No behavior of the specification has the trace's first 4 states."), "{}", o.output);
    let jugs: Vec<_> = o.states.iter().map(|s| (s.field("small").cloned(), s.field("big").cloned())).collect();
    let some = |s, b| (Some(Value::Int(s)), Some(Value::Int(b)));
    assert_eq!(jugs, [some(0, 0), some(0, 5), some(3, 5)]);
}

#[test]
fn io_only_with_allow_io() {
    let dir = tempfile::tempdir().unwrap();
    let json = dir.path().join("d.json"); // a relative path is the working directory's, as TLC's
    std::fs::write(&json, r#"{"a": 1}"#).unwrap();
    let spec = write_spec(
        dir.path(),
        "J",
        &format!("EXTENDS Json\nVARIABLE x\nInit == x = JsonDeserialize({:?})\nNext == x' = x", json.to_str().unwrap()),
        "INIT Init\nNEXT Next\n",
    );
    let out = check(&spec, &Options::default()).unwrap();
    assert_eq!(out.status, Status::Eval, "{}", out.output);
    assert!(out.output.contains("only with -allow-io"), "{}", out.output);

    let out = check(&spec, &Options { allow_io: true, ..Options::default() }).unwrap();
    assert_eq!(out.status, Status::Ok, "{}", out.output);
    assert_eq!(out.distinct, Some(1));
}

#[test]
fn strict_gives_tla_s_answer() {
    // TLC's integers are of 32 bits; TLA⁺'s are not
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        dir.path(),
        "I",
        "EXTENDS Integers\nVARIABLE x\nInit == x = 2147483647 + 2\nNext == x' = x\nInv == x < 0",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let out = check(&spec, &Options::default()).unwrap();
    assert_eq!(out.status, Status::Eval, "{}", out.output);
    assert!(out.output.contains("Overflow"), "{}", out.output);

    let out = check(&spec, &Options { strict: true, ..Options::default() }).unwrap();
    assert_eq!(out.status, Status::Safety, "{}", out.output);
    assert_eq!(out.states, [rec(&[("x", Value::Int(2147483649))])]);
}

#[test]
fn a_limit_ends_the_check_without_a_verdict() {
    let dir = tempfile::tempdir().unwrap();
    let body = "EXTENDS Naturals\nCONSTANT N\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
                Next == (x < N /\\ x' = x + 1 /\\ y' = y) \\/ (y < N /\\ y' = y + 1 /\\ x' = x)";
    let spec = write_spec(dir.path(), "G", body, "INIT Init\nNEXT Next\nCONSTANT N = 100000\n");
    let small = dir.path().join("small.cfg");
    std::fs::write(&small, "INIT Init\nNEXT Next\nCONSTANT N = 3\nCHECK_DEADLOCK FALSE\n").unwrap();
    let limits = [
        (Options { timeout: Some(Duration::from_millis(300)), ..Options::default() }, Status::Timeout, "ran out of time"),
        (Options { timeout: Some(Duration::ZERO), ..Options::default() }, Status::Timeout, "ran out of time"),
        (Options { memory: Some(100 << 20), ..Options::default() }, Status::Memory, "ran out of memory"),
        (Options { memory: Some(100 << 20), workers: 2, ..Options::default() }, Status::Memory, "ran out of memory"),
    ];
    for (options, status, said) in limits {
        let out = check(&spec, &options).unwrap();
        assert_eq!(out.status, status, "{}", out.output);
        assert!(out.output.contains(said) && !out.output.contains("No error"), "{}", out.output);
        assert!(out.states.is_empty() && out.violated.is_empty());
        if options.timeout != Some(Duration::ZERO) {
            assert!(out.distinct > Some(1000) && out.left > Some(0), "{}", out.output);
        }

        let next = check(&spec, &Options { config: Some(small.clone()), ..Options::default() }).unwrap();
        assert_eq!((next.status, next.distinct), (Status::Ok, Some(16)), "{}", next.output);
    }
}

#[test]
fn a_module_in_the_library_path() {
    let dir = tempfile::tempdir().unwrap();
    let lib = dir.path().join("lib");
    std::fs::create_dir(&lib).unwrap();
    std::fs::write(lib.join("Lib.tla"), "---- MODULE Lib ----\nStart == 7\n====\n").unwrap();
    std::fs::write(dir.path().join("M.tla"), "---- MODULE M ----\nEXTENDS Lib\nVARIABLE x\nInit == x = Start\nNext == UNCHANGED x\n====\n")
        .unwrap();
    std::fs::write(dir.path().join("M.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let spec = dir.path().join("M.tla");
    assert_eq!(manyan::check(&spec, &Options::default()).unwrap().status, Status::Parse);
    let options = Options { properties: vec![format!("TLA-Library={}", lib.display())], ..Options::default() };
    assert_eq!(manyan::check(&spec, &options).unwrap().status, Status::Ok);
}
