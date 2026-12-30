# sem8-e: op-arg-recursive (rows 44, 45) — done

`LetRecursive` assumption 4 is proved; `OpArgRecursive` (`Ap(Op(_), v) == Op(v)`, `RECURSIVE g(_)`, `ASSUME Ap(g, 3) = 8`) is a tests/ref case.

## The lemma of sem7-e is false
`constLevel_body_cyclic` (`constLevel n ρ d = false` for the body `d` of a cyclic `y`) cannot hold: in
`y(n) == IF n = 0 THEN 1 ELSE Foo(y(n-1))`, `Foo(x) == 1`, the call of `Foo` is of constant level (its body names no
argument), so `constLevel` of `d` is true at `ρ = [n ↦ 0]`. Instead `Ctx.constLevel` (Sem.lean) refuses a call whose
body names a looping operator (`!(namesIn d).any (loops? c.w.defs)`), and `loops?_of_cyclic` (Sem.lean) gives
that for the body of a cyclic operator.

## Left
- TLC steps of `make test-sem` (`proofs-sem` needs the TLC jar), mutants, `make fuzz-sem`/`fuzz-model`: not run here.
