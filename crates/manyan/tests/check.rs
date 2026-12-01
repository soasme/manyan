use manyan::{Options, Status, Value, check};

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

#[test]
fn a_violation_comes_back_as_values() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("DieHard.tla"), DIE_HARD).unwrap();
    std::fs::write(dir.path().join("DieHard.cfg"), "INIT Init\nNEXT Next\nINVARIANT NotSolved\n").unwrap();
    let outcome = check(&dir.path().join("DieHard"), &Options::default()).unwrap();
    assert_eq!(outcome.status, Status::Safety, "{}", outcome.output);
    assert_eq!(outcome.violated, ["NotSolved"]);
    assert_eq!(outcome.states.last().unwrap().field("big"), Some(&Value::Int(4)));
    assert!(outcome.output.contains("Invariant NotSolved is violated"));

    // a second check in the process is as the first
    let again = check(&dir.path().join("DieHard"), &Options::default()).unwrap();
    assert_eq!(again.states, outcome.states);
}

#[test]
fn passing_and_options_work() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("Counter.tla"),
        "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\n====\n",
    )
    .unwrap();
    std::fs::write(dir.path().join("Counter.cfg"), "INIT Init\nNEXT Next\n").unwrap();

    // Deadlock detected by default
    let dead = check(&dir.path().join("Counter"), &Options::default()).unwrap();
    assert_eq!(dead.status, Status::Deadlock, "{}", dead.output);

    // Passing with deadlock checking off
    let ok = check(&dir.path().join("Counter"), &Options { check_deadlock: false, ..Options::default() }).unwrap();
    assert_eq!(ok.status, Status::Ok, "{}", ok.output);
    assert_eq!(ok.distinct, Some(4));
    assert!(ok.states.is_empty());

    // Extra invariant passed via Options::invariants
    let bad =
        check(&dir.path().join("Counter"), &Options { check_deadlock: false, invariants: vec!["x < 2".into()], ..Options::default() })
            .unwrap();
    assert_eq!(bad.status, Status::Safety, "{}", bad.output);
    assert_eq!(bad.states.last().unwrap().field("x"), Some(&Value::Int(2)));
}

#[test]
fn liveness_lasso_reports_loop_to() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("Live.tla"),
        "---- MODULE Live ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x\nNever == <> (x = 2)\n====\n",
    )
    .unwrap();
    std::fs::write(dir.path().join("Live.cfg"), "SPECIFICATION Spec\nPROPERTY Never\n").unwrap();
    let outcome = check(&dir.path().join("Live"), &Options::default()).unwrap();
    assert_eq!(outcome.status, Status::Liveness, "{}", outcome.output);
    assert_eq!(outcome.violated, ["Never"]);
    assert!(outcome.loop_to.is_some());
    assert_eq!(outcome.actions.len(), outcome.states.len() + 1);
}
