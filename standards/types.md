# The Manyan Type Annotation Standard

Version 0.1, for Apalache's Type System 1.2. What a type annotation says,
where it goes, and which modules are well typed.

## Contents

- [1 Scope](#1-scope)
- [2 Conformance](#2-conformance)
- [3 Annotations](#3-annotations)
- [4 Types](#4-types)
- [5 Meaning](#5-meaning)
- [6 Types of the operators](#6-types-of-the-operators)
- [7 Inference](#7-inference)
- [8 Records and variants](#8-records-and-variants)
- [9 Overloaded expressions](#9-overloaded-expressions)
- [10 Definitions](#10-definitions)
- [11 Modules and instances](#11-modules-and-instances)
- [12 Order of errors](#12-order-of-errors)
- [13 Annotations are comments](#13-annotations-are-comments)
- [14 Differences](#14-differences)
- [15 Versions](#15-versions)
- [16 Exclusions](#16-exclusions)
- [Annex A Rules tested one way](#annex-a-rules-tested-one-way)

## 1 Scope

This Standard defines the type annotations of a TLA⁺ module: the comments
`@type: T;` and `@typeAlias: name = T;`, the types T they may write, the
type each expression has, and the outcome of `-typecheck` on a module.

What a module means is the [Standard](tla2.md)'s, and what is printed is
the [Output Specification](output.md)'s. Version 0.1 is Type System 1.2 as
Apalache 0.63.0 checks it, with the differences of §14.

## 2 Conformance

A checker conforms when, for every module, it gives the outcome this
Standard gives: the lines below, and the exit status.

**R1.** A module that is well typed must give `Type checker [OK]` and exit
status 0.

**R2.** A module with a *type error* must give `[F.tla:l1:c1-l2:c2]: Error
when computing the type of D`, where D is the definition, `ASSUME` or
`LAMBDA` that has no type and l1:c1-l2:c2 its place in the file F.tla; then
`Type checker [FAILED]`, and exit status 120. The line of D is absent where
a `LET` or a `LAMBDA` comes after the error in D.

**R3.** A module with an *input error*, an annotation that cannot be read
or one that is missing, must give `Typing input error: ` and the message
this Standard gives, and exit status 255.

**R4.** A module that does not parse, or that the Standard (tla2.md) does
not accept, must give `Error: Parsing or semantic analysis failed.` and
exit status 150. No annotation is read.

The other lines a checker prints are not part of the outcome.

A rule is a paragraph `Rn`, a row `Tn` of §6 a rule too. The tests of a
rule are in `tests/typecheck/standard`, each with a line `\* covers: Rn`;
a row is its own test, with each part of its type changed in turn.
`make test-typecheck` runs them on Manyan, and fails unless each rule has a
test that keeps it and one that breaks it, but for Annex A's. `make
test-typecheck-oracle` runs the same on Apalache.

## 3 Annotations

### 3.1 Form

**R5.** `@type: T;` in a comment is an annotation of the type T: the text
between the first `:` and the first `;` after it.

**R6.** `@type("T")` is the same annotation, with or without a `;`.

**R7.** An `@` begins an annotation only where it begins the comment's text
or follows a space, a line's end or `*`. Other names than `type` and
`typeAlias` are ignored, as is text that has no `@`.

**R8.** `@type` as a word, or with arguments that are not one string, must
give the input error `Found 1 @type annotations in front of D`; and
`@typeAlias` so, `Unexpected annotation alias in front of D:`.

**R9.** `@type:` with no `;` before the comments end, or with a `"` before
the `;`, is ignored.

**R10.** The annotation may span lines. `\*`, `(*` and `*)` between them
are not part of T.

**R11.** Two `@type` annotations of one definition must give the input
error `Found 2 @type annotations in front of D`.

**R12.** Text T that §4.2 does not derive must give the input error `Parser
error in type annotation of D: ` and a reason.

### 3.2 Place

**R13.** The annotation of an operator or a function is in the comments
directly before its definition, before `LOCAL` where it has that. Between the comments and the definition there may be blank lines.

**R14.** The annotation of a constant or a variable is in the comments
directly before its name, after `CONSTANT`, `VARIABLE` or a comma. Each
name has its own.

**R15.** A constant or a variable without an annotation must give the input
error `Expected a type annotation for CONSTANT N`, or `VARIABLE x`. A
definition needs none.

**R16.** An annotation in another place has no effect: after the name or
`==`, before `CONSTANT`, `VARIABLE`, `RECURSIVE`, `ASSUME` or `THEOREM`, or
between `LOCAL` and the definition.

**R17.** A definition of a `LET` is annotated as one of a module.

### 3.3 Aliases

**R18.** `@typeAlias: name = T;`, where a type annotation may be, before a
definition, a constant or a variable of the module, makes `$name` stand for
T in every annotation: of that module, and of the modules it extends or
instantiates, before it or after it.

**R19.** Text that is not `name = T`, with name an aliasName or an
identifier with no lower-case letter (§4.1), must give the input error
`Parser error in type alias of D: ` and a reason.

**R20.** `$name` with no alias of that name must give the input error
`Missing @typeAlias: name = <type>;`.

**R21.** Of two aliases of one name, the last that is written counts.

**R22.** An alias may use others. One that uses itself, through others or
not, must give the input error `Cyclic @typeAlias: name`.

**R23.** An alias whose name has no lower-case letter is used without the
`$`: `$NAME` does not parse (R12).

**R24.** A type variable of an alias is the variable of that name where the
alias is used.

## 4 Types

### 4.1 Tokens

The text of a type is a sequence of tokens. Spaces, tabs, line feeds and
comments separate tokens. A comment begins with `//` and ends at the line's
end.

```
identifier  = (letter | "_") { letter | digit | "_" } ;
number      = digit { digit } ;
reserved    = "Int" | "Bool" | "Str" | "Real" | "Set" | "Seq" | "Rec" | "Variant" ;
typeVar     = lower | "a" digit { digit } ;
typeConst   = (* an identifier with no lower-case letter *) ;
aliasName   = lower { lower } { (upper | digit) { lower | digit } } ;
field       = identifier ;
tag         = identifier ;
```

A reserved word is not an identifier. The other tokens are `->` `=>` `=`
`(` `)` `{` `}` `[` `]` `<<` `>>` `(|` `|)` `<|` `|>` `|` `,` `:` `$`; the
longest one that fits is read.

### 4.2 Grammar

```
type        = operator | function | simple ;
operator    = (simple | "(" [ type { "," type } ] ")") "=>" type ;
function    = simple "->" type ;
simple      = "Int" | "Bool" | "Str" | "Real"
            | "Set" "(" type ")"
            | "Seq" "(" type ")"
            | "<<" type { "," type } ">>"
            | record | variant
            | typeVar | typeConst | "$" aliasName
            | "(" type ")" ;
record      = "{" [ field ":" type { "," field ":" type } ] [ "," typeVar ] "}"
            | "{" typeVar "}" ;
variant     = option { "|" option } [ "|" typeVar ]
            | "Variant" "(" [ typeVar ] ")" ;
option      = tag "(" type ")" ;
alias       = (aliasName | typeConst) "=" type ;
```

`->` and `=>` associate to the right, and neither binds tighter than the
other: `A -> B -> C` is `A -> (B -> C)`, `(A, B) => C -> D` is
`(A, B) => (C -> D)`, and `A -> B => C` is `A -> (B => C)`. `|` binds
tighter than both: `A(Int) | B(Int) -> Int` is a function from a variant.
`(T) => U` and `T => U` are the same type.

Two more forms name what the checker works with inside a record, a variant
or a tuple. They are accepted, and no expression has a type of the first:

```
row         = "(|" [ field ":" type { "|" field ":" type } ] [ "|" typeVar ] "|)"
            | "(|" typeVar "|)" ;
sparse      = "<|" [ number ":" type { "," number ":" type } ] "|>" ;
```

### 4.3 Well-formed types

**R25.** The fields of a record must be distinct, and so must the tags of a
variant: another type does not parse (R12).

**R26.** The order of fields, and of tags, does not matter: `{ a: Int, b:
Str }` is `{ b: Str, a: Int }`.

**R27.** A record type `[a: Int]`, of Type System 1, must give the input
error `Found imprecise record types, while Type System 1.2 is enabled.
Either update the annotations, or use --features=no-rows.`

**R28.** A type variable that ends a record or a variant stands for a
*row*: fields, or tags, with their types, none of them one that is written.

**R29.** `(T) => U` is `T => U`, `A -> B -> C` is `A -> (B -> C)`, and `A ->
B => C` is `A -> (B => C)`.

An operator type belongs to an operator, or to a parameter that is one. The
grammar accepts it elsewhere, where no expression has it.

## 5 Meaning

A type denotes a set of TLA⁺ values, and `x : T` says `x \in T`. The
definitions are to be made, and what is proved about them, in Lean: see
`Manyanlib.Types`. What that module does not prove is not proved.

The set depends on an *assignment*: what each type variable and each
uninterpreted type stands for.

| Type | Values |
|---|---|
| `Bool` | `BOOLEAN` |
| `Int` | `Int` |
| `Str` | `STRING` |
| `Real` | `Real` |
| `C`, an uninterpreted type | the set the assignment gives C: any set that has each string `x_OF_C` the module writes |
| `a`, a type variable not a row | the set the assignment gives a: any set |
| `Set(T)` | `SUBSET T`, infinite sets too |
| `Seq(T)` | `Seq(T)` |
| `T -> U` | `UNION { [S -> U] : S \in SUBSET T }`: functions whose domain is a subset of T, any one |
| `<<T1, ..., Tn>>` | `T1 \X ... \X Tn`; for one component, the sequences of length 1 of an element of T1 |
| `{ f1: T1, ..., fn: Tn }` | `[f1 : T1, ..., fn : Tn]`: exactly those fields; `{}` has the function with an empty domain |
| `{ f1: T1, ..., fn: Tn, r }` | `[f1 : T1, ..., fn : Tn, g1 : U1, ..., gm : Um]`, where the assignment gives r the fields g1: U1, ..., gm: Um |
| `A1(T1) \| ... \| An(Tn)` | `UNION { [{"A1"} -> T1], ..., [{"An"} -> Tn] }` |
| `A1(T1) \| ... \| An(Tn) \| r` | the same, with `[{"B"} -> U]` for each tag B(U) the assignment gives r |
| `Variant(r)` | `[{"B"} -> U]` for each tag B(U) the assignment gives r; `Variant()` is empty |

A variant is what `Variants.tla` makes it: `Variant("A", v)` is
`[t \in {"A"} |-> v]`, a function whose domain has the tag alone, so it is
the record `[A |-> v]` too.

An operator type is not a set, as an operator is not a value. An operator
Op has the type `(T1, ..., Tn) => U` when, for all arguments e1, ..., en
whose values are in T1, ..., Tn, in this state and in the next, the value
of `Op(e1, ..., en)` is in U; a parameter that is an operator ranges over
the operators that have its type.

An operator of a type with variables has that type under every assignment.

These sets overlap, so a value has no one type: `<<1, 2>>` is in
`Seq(Int)`, in `<<Int, Int>>` and in `Int -> Int`; `"a_OF_C"` is in `C` and
in `Str`; an integer is in `Int` and in `Real`. The checker gives an
expression one of them, and rejects `x = y` between two, which TLA⁺ gives
a meaning.

### 5.1 Soundness

If `e : T`, its free names have values in their types, and every partial
operator in e is applied where it is defined, then e's value is in T. A
primed variable is a free name: its value in the next state is in its type.

An operator is partial where §6's fourth column says so: there TLA⁺ does
not say what the value is. So is a recursive definition, where its
recursion does not end.

This is the statement `Manyanlib.Types` is to prove, for the operators it
covers. It does not hold for these, whose types promise what their
definitions do not give, wherever they are applied:

- `CHOOSE x : P`, unbounded: a value that satisfies P may be outside the
  type P gives x, as in `CHOOSE x : x \notin S`. It holds if every value
  that satisfies P is in that type.
- `TLCGet(i)` and `Any`: a value of whatever type the context asks for.
- `FoldBag(op, base, B)`: typed a function, where its value is op's.
- `TupleOf(S, n)`: typed `Int -> Set(a)`, where its value is the set
  `[1..n -> S]`.
- `ReplaceAllSubSeqs(r, s, t)`: a value of any type the context asks for.
- `Infinity`: of type `Real`, and not in `Real` by its definition.
- `Gen(n)`: a value of any type the context asks for. Its definition in
  `Apalache.tla` is `{}`; `-symbolic` and Apalache give it a value of the
  type.

Outside `Manyanlib.Types` in 0.1, and so not proved: the type `Real`, with
T2, T72, T73 and T86, as its model has only the integers; T63 to T69, `\cdot`
and the temporal operators; and T3 for a string with a character above code
255. Which of the other rows are proved is that module's to list; none is
claimed here.

A string `x_OF_C` is why an uninterpreted type cannot be just any set: the
checker gives the literal `"x_OF_C"` the type C.

## 6 Types of the operators

A row `Tn  (p1, ..., pk)  e  S  U` says that the definition
`Op(p1, ..., pk) == e` has the type S, for every choice of S's variables;
and that e's value is not specified, not given by the operator's
definition, or not in S's result, where U holds. An empty U means that
there is none.

The checker gives the definition no type more general than S. That is a
claim about the checker, which the tests make, and no part of §5.1.

Where one expression has several rows it is *overloaded*: each use has the
type of one of them (§9).

An expression that takes any number of operands has its row for two;
another number is alike. `[x \in S, y \in T |-> e]` has the domain type
`<<a, b>>`, as has `[<<x, y>> \in S |-> e]`.

### 6.1 Literals and logic

```
T1   ()            1                          Int
T2   ()            1.5                        Real
T3   ()            "s"                        Str
T4   ()            "x_OF_C"                   C
T5   ()            TRUE                       Bool
T223  ()           FALSE                      Bool
T6   ()            BOOLEAN                    Set(Bool)
T7   ()            STRING                     Set(Str)
T8   (p)           ~p                         Bool => Bool
T9   (p, q)        p /\ q                     (Bool, Bool) => Bool
T10  (p, q)        p \/ q                     (Bool, Bool) => Bool
T11  (p, q)        p => q                     (Bool, Bool) => Bool
T12  (p, q)        p <=> q                    (Bool, Bool) => Bool
T13  (x, y)        x = y                      (a, a) => Bool
T14  (x, y)        x /= y                     (a, a) => Bool
T15  (S, P(_))     \A x \in S : P(x)          (Set(a), a => Bool) => Bool
T16  (S, P(_))     \E x \in S : P(x)          (Set(a), a => Bool) => Bool
T17  (P(_))        \A x : P(x)                (a => Bool) => Bool
T18  (P(_))        \E x : P(x)                (a => Bool) => Bool
T19  (S, P(_))     CHOOSE x \in S : P(x)      (Set(a), a => Bool) => a     no x in S satisfies P
T20  (P(_))        CHOOSE x : P(x)            (a => Bool) => a             no x satisfies P, or one outside a does (§5.1)
T21  (p, x, y)     IF p THEN x ELSE y         (Bool, a, a) => a
T22  (p, x, q, y)  CASE p -> x [] q -> y      (Bool, a, Bool, a) => a      neither p nor q
T23  (p, x, y)     CASE p -> x [] OTHER -> y  (Bool, a, a) => a
```

### 6.2 Sets

```
T24  ()         {}                Set(a)
T25  (x, y)     {x, y}            (a, a) => Set(a)
T26  (x, S)     x \in S           (a, Set(a)) => Bool
T27  (x, S)     x \notin S        (a, Set(a)) => Bool
T28  (S, T)     S \subseteq T     (Set(a), Set(a)) => Bool
T29  (S, T)     S \union T        (Set(a), Set(a)) => Set(a)
T30  (S, T)     S \intersect T    (Set(a), Set(a)) => Set(a)
T31  (S, T)     S \ T             (Set(a), Set(a)) => Set(a)
T32  (S)        SUBSET S          Set(a) => Set(Set(a))
T33  (S)        UNION S           Set(Set(a)) => Set(a)
T34  (S, T)     S \X T            (Set(a), Set(b)) => Set(<<a, b>>)
T35  (S, P(_))  {x \in S : P(x)}  (Set(a), a => Bool) => Set(a)
T36  (S, F(_))  {F(x) : x \in S}  (Set(a), a => b) => Set(b)
T37  (S, T)     [S -> T]          (Set(a), Set(b)) => Set(a -> b)
T38  (S, T)     [f : S, g : T]    (Set(a), Set(b)) => Set({ f: a, g: b })
```

### 6.3 Functions, tuples and records

```
T39  (S, F(_))        [x \in S |-> F(x)]              (Set(a), a => b) => (a -> b)
T40  (S, T, F(_, _))  [x \in S, y \in T |-> F(x, y)]  (Set(a), Set(b), (a, b) => c) => (<<a, b>> -> c)
T41  (x, y)           [f |-> x, g |-> y]              (a, b) => { f: a, g: b }
T42  ()               <<>>                            Seq(a)
T43  (x, y)           <<x, y>>                        (a, b) => <<a, b>>
T44  (x, y)           <<x, y>>                        (a, a) => Seq(a)
T45  (f, x)           f[x]                            (a -> b, a) => b                                  x \notin DOMAIN f
T46  (s, i)           s[i]                            (Seq(a), Int) => a                                i \notin 1..Len(s)
T47  (t)              t[2]                            <<a, b>> => b
T48  (r)              r.f                             { f: a, b } => a
T49  (r)              r["f"]                          { f: a, b } => a
T50  (f)              DOMAIN f                        (a -> b) => Set(a)
T51  (s)              DOMAIN s                        Seq(a) => Set(Int)
T52  (t)              DOMAIN t                        <<a, b>> => Set(Int)
T53  (r)              DOMAIN r                        { a } => Set(Str)
T54  (f, x, y)        [f EXCEPT ![x] = y]             (a -> b, a, b) => (a -> b)
T55  (s, i, y)        [s EXCEPT ![i] = y]             (Seq(a), Int, a) => Seq(a)
T56  (t, y)           [t EXCEPT ![2] = y]             (<<a, b>>, b) => <<a, b>>
T57  (r, y)           [r EXCEPT !.f = y]              ({ f: a, b }, a) => { f: a, b }
```

### 6.4 Actions and temporal formulas

```
T58  (x)     x'           a => a
T59  (x)     UNCHANGED x  a => Bool
T60  (A)     ENABLED A    Bool => Bool
T61  (A, x)  [A]_x        (Bool, a) => Bool
T62  (A, x)  <<A>>_x      (Bool, a) => Bool
T63  (A, B)  A \cdot B    (Bool, Bool) => Bool
T64  (F)     []F          Bool => Bool
T65  (F)     <>F          Bool => Bool
T66  (F, G)  F ~> G       (Bool, Bool) => Bool
T67  (F, G)  F -+-> G     (Bool, Bool) => Bool
T68  (x, A)  WF_x(A)      (a, Bool) => Bool
T69  (x, A)  SF_x(A)      (a, Bool) => Bool
```

### 6.5 `Naturals`, `Integers`, `Reals`

```
T70  ()      Nat       Set(Int)
T71  ()      Int       Set(Int)
T72  ()      Real      Set(Real)
T73  ()      Infinity  Real                    always (§5.1)
T74  (i)     -i        Int => Int
T75  (i, j)  i + j     (Int, Int) => Int
T76  (i, j)  i - j     (Int, Int) => Int
T77  (i, j)  i * j     (Int, Int) => Int
T78  (i, j)  i \div j  (Int, Int) => Int       j <= 0
T79  (i, j)  i % j     (Int, Int) => Int       j <= 0
T80  (i, j)  i ^ j     (Int, Int) => Int       i = 0 and j <= 0, or j < 0 and i is not 1 or -1
T81  (i, j)  i < j     (Int, Int) => Bool
T82  (i, j)  i > j     (Int, Int) => Bool
T83  (i, j)  i <= j    (Int, Int) => Bool
T84  (i, j)  i >= j    (Int, Int) => Bool
T85  (i, j)  i .. j    (Int, Int) => Set(Int)
T86  (x, y)  x / y     (Real, Real) => Real    y = 0
```

### 6.6 `Sequences`, `FiniteSets`

```
T87  (S)        Seq(S)           Set(a) => Set(Seq(a))
T88  (s)        Len(s)           Seq(a) => Int
T89  (s, t)     s \o t           (Seq(a), Seq(a)) => Seq(a)
T90  (s, x)     Append(s, x)     (Seq(a), a) => Seq(a)
T91  (s)        Head(s)          Seq(a) => a                    s = <<>>
T92  (s)        Tail(s)          Seq(a) => Seq(a)               s = <<>>
T93  (s, i, j)  SubSeq(s, i, j)  (Seq(a), Int, Int) => Seq(a)   i <= j, and i < 1 or j > Len(s)
T94  (s, P(_))  SelectSeq(s, P)  (Seq(a), a => Bool) => Seq(a)
T95  (S)        IsFiniteSet(S)   Set(a) => Bool
T96  (S)        Cardinality(S)   Set(a) => Int                  S is infinite
```

### 6.7 `TLC`

```
T97   (x, y)        x :> y            (a, b) => (a -> b)
T98   (f, g)        f @@ g            (a -> b, a -> b) => (a -> b)
T99   (x, y)        Print(x, y)       (a, b) => b
T100  (x)           PrintT(x)         a => Bool
T101  (p, m)        Assert(p, m)      (Bool, Str) => Bool                     p is FALSE
T102  ()            JavaTime          Int
T103  (i)           TLCGet(i)         b => a                                  always (§5.1)
T104  (i, x)        TLCSet(i, x)      (b, a) => Bool
T105  (S)           Permutations(S)   Set(a) => Set(a -> a)
T106  (s, L(_, _))  SortSeq(s, L)     (Seq(a), (a, a) => Bool) => (Int -> a)  L does not order s
T107  (S)           RandomElement(S)  Set(a) => a                             S = {}
T108  ()            Any               a                                       always (§5.1)
T109  (x)           ToString(x)       a => Str                                x is not a set with a member
T110  (x)           TLCEval(x)        a => a
```

### 6.8 `Apalache`

```
T111  (x, y)           x := y                   (a, a) => Bool
T112  (n)              Gen(n)                   Int => a                                                        always (§5.1)
T113  (p)              Skolem(p)                Bool => Bool
T114  (S)              Guess(S)                 Set(a) => a                                                     S = {}
T115  (x)              Expand(x)                a => a
T116  (p)              ConstCardinality(p)      Bool => Bool
T117  (n, F(_))        MkSeq(n, F)              (Int, Int => a) => Seq(a)
T118  (S)              SetAsFun(S)              Set(<<a, b>>) => (a -> b)
T119  (f, n, m)        FunAsSeq(f, n, m)        (Int -> a, Int, Int) => Seq(a)  n > m, or 1..n is not in DOMAIN f
T120  (F(_, _), v, S)  ApaFoldSet(F, v, S)      ((a, b) => a, a, Set(b)) => a                                   S is infinite
T121  (F(_, _), v, s)  ApaFoldSeqLeft(F, v, s)  ((a, b) => a, a, Seq(b)) => a
T122  (F(_, _), n, x)  Repeat(F, n, x)          ((a, Int) => a, Int, a) => a
```

### 6.9 `Variants`, `Option`

The first operand of `Variant`, `VariantFilter`, `VariantGetUnsafe` and
`VariantGetOrElse` is a string literal, the tag. The type of each names
that tag.

```
T123  ()               UNIT                         UNIT
T124  (x)              Variant("A", x)              a => A(a) | b
T125  (v)              VariantTag(v)                Variant(a) => Str
T126  (S)              VariantFilter("A", S)        Set(A(a) | b) => Set(a)
T127  (v)              VariantGetUnsafe("A", v)     (A(a) | b) => a                                                 VariantTag(v) /= "A"
T128  (v, x)           VariantGetOrElse("A", v, x)  (A(a) | b, a) => a
T129  (x)              Some(x)                      a => Some(a) | None(UNIT)
T130  ()               None                         Some(a) | None(UNIT)
T131  (o)              IsSome(o)                    (Some(a) | None(UNIT)) => Bool
T132  (o)              IsNone(o)                    (Some(a) | None(UNIT)) => Bool
T133  (o, F(_), G(_))  OptionCase(o, F, G)          (Some(a) | None(UNIT), a => b, UNIT => b) => b
T134  (F(_), o)        OptionMap(F, o)              (a => b, Some(a) | None(UNIT)) => Some(b) | None(UNIT)
T135  (F(_), o)        OptionFlatMap(F, o)          (a => Some(b) | None(UNIT), Some(a) | None(UNIT)) => Some(b) | None(UNIT)
T136  (o, x)           OptionGetOrElse(o, x)        (Some(a) | None(UNIT), a) => a
T137  (o)              OptionToSeq(o)               (Some(a) | None(UNIT)) => Seq(a)
T138  (o)              OptionToSet(o)               (Some(a) | None(UNIT)) => Set(a)
T139  (S)              OptionGuess(S)               Set(a) => Some(a) | None(UNIT)                                   S is infinite
T140  (f, o)           OptionFunApp(f, o)           (a -> b, Some(a) | None(UNIT)) => Some(b) | None(UNIT)          o is Some(x) with x \notin DOMAIN f
T141  (f, S)           OptionPartialFun(f, S)       (a -> b, Set(a)) => (a -> Some(b) | None(UNIT))
```

### 6.10 `Bags`

```
T142  (B)        IsABag(B)          (a -> Int) => Bool
T143  (B)        BagToSet(B)        (a -> Int) => Set(a)
T144  (S)        SetToBag(S)        Set(a) => (a -> Int)
T145  (e, B)     BagIn(e, B)        (a, a -> Int) => Bool
T146  ()         EmptyBag           a -> Int
T147  (B1, B2)   B1 (+) B2          (a -> Int, a -> Int) => (a -> Int)
T148  (B1, B2)   B1 (-) B2          (a -> Int, a -> Int) => (a -> Int)
T149  (S)        BagUnion(S)        Set(a -> Int) => (a -> Int)         S is infinite
T150  (B1, B2)   B1 \sqsubseteq B2  (a -> Int, a -> Int) => Bool
T151  (B)        SubBag(B)          (a -> Int) => Set(a -> Int)
T152  (F(_), B)  BagOfAll(F, B)     (a => b, a -> Int) => (b -> Int)    DOMAIN B is infinite
T153  (B)        BagCardinality(B)  (a -> Int) => Int                   DOMAIN B is infinite
T154  (e, B)     CopiesIn(e, B)     (a, a -> Int) => Int
```

### 6.11 `BagsExt`

```
T155  (B, x)                          BagAdd(B, x)                        (a -> Int, a) => (a -> Int)
T156  (B, x)                          BagRemove(B, x)                     (a -> Int, a) => (a -> Int)
T157  (B, x)                          BagRemoveAll(B, x)                  (a -> Int, a) => (a -> Int)
T158  (op(_, _), base, f(_), choose(_), B)  MapThenFoldBag(op, base, f, choose, B)  ((a, b) => b, b, a => b, Set(a) => a, a -> Int) => b  DOMAIN B is infinite, or choose(s) \notin s
T159  (op(_, _), base, B)             FoldBag(op, base, B)                ((a, b) => b, b, a -> Int) => (a -> Int)              always (§5.1)
T160  (B)                             SumBag(B)                           (Int -> Int) => Int                                   DOMAIN B is infinite
T161  (B)                             ProductBag(B)                       (Int -> Int) => Int                                   DOMAIN B is infinite
```

### 6.12 `Functions`

```
T162  (f, S)                          Restrict(f, S)                      (a -> b, Set(a)) => (a -> b)           S is not in DOMAIN f
T163  (f)                             Range(f)                            (a -> b) => Set(b)
T164  (f, S, T)                       Inverse(f, S, T)                    (a -> b, Set(a), Set(b)) => (b -> a)   some t in T and in Range(f) is no f[s], s in S; or S = {} and T /= {}
T165  (f)                             AntiFunction(f)                     (a -> b) => (b -> a)
T166  (f)                             IsInjective(f)                      (a -> b) => Bool
T167  (S, T)                          Injection(S, T)                     (Set(a), Set(b)) => Set(a -> b)
T168  (S, T, f)                       IsSurjective(S, T, f)               (Set(a), Set(b), a -> b) => Bool       S is not in DOMAIN f
T169  (S, T)                          Surjection(S, T)                    (Set(a), Set(b)) => Set(a -> b)
T170  (S, T)                          Bijection(S, T)                     (Set(a), Set(b)) => Set(a -> b)
T171  (S, T)                          ExistsInjection(S, T)               (Set(a), Set(b)) => Bool
T172  (S, T)                          ExistsSurjection(S, T)              (Set(a), Set(b)) => Bool
T173  (S, T)                          ExistsBijection(S, T)               (Set(a), Set(b)) => Bool
T174  (op(_, _), base, fun)           FoldFunction(op, base, fun)         ((b, c) => c, c, a -> b) => c          DOMAIN fun is infinite
T175  (op(_, _), base, fun, indices)  FoldFunctionOnSet(op, base, fun, indices)  ((b, c) => c, c, a -> b, Set(a)) => c  indices is infinite, or not in DOMAIN fun
```

### 6.13 `FiniteSetsExt`

```
T176  (op(_, _), base, set)  FoldSet(op, base, set)   ((a, b) => b, b, Set(a)) => b  set is infinite
T177  (set)                  SumSet(set)              Set(Int) => Int                set is infinite
T178  (set)                  ProductSet(set)          Set(Int) => Int                set is infinite
T179  (op(_, _), set, acc)   ReduceSet(op, set, acc)  ((a, b) => b, Set(a), b) => b  set is infinite
T180  (S)                    FlattenSet(S)            Set(Set(a)) => Set(a)
T181  (A, B)                 SymDiff(A, B)            (Set(a), Set(a)) => Set(a)
T182  (S, P(_))              Quantify(S, P)           (Set(a), a => Bool) => Int     infinitely many x in S satisfy P
T183  (k, S)                 kSubset(k, S)            (Int, Set(a)) => Set(Set(a))   S is infinite
T184  (S)                    Max(S)                   Set(Int) => Int                S = {}, or has no greatest element
T185  (S)                    Min(S)                   Set(Int) => Int                S = {}, or has no least element
T186  (Sets)                 Choices(Sets)            Set(Set(a)) => Set(Set(a))
T187  (S, P(_))              ChooseUnique(S, P)       (Set(a), a => Bool) => a       not exactly one x in S satisfies P
```

### 6.14 `SequencesExt`

```
T188  (s)                    ToSet(s)                            Seq(a) => Set(a)
T189  (S)                    SetToSeq(S)                         Set(a) => Seq(a)                         S is infinite
T190  (S, LessThan(_, _))    SetToSortSeq(S, LessThan)           (Set(a), (a, a) => Bool) => Seq(a)       S is infinite, or LessThan does not order it
T191  (set, n)               TupleOf(set, n)                     (Set(a), Int) => (Int -> Set(a))         always (§5.1)
T192  (set, n)               SeqOf(set, n)                       (Set(a), Int) => Set(Seq(a))
T193  (S, n)                 BoundedSeq(S, n)                    (Set(a), Int) => Set(Seq(a))
T194  (s, e)                 Contains(s, e)                      (Seq(a), a) => Bool
T195  (s)                    Reverse(s)                          Seq(a) => Seq(a)
T196  (seq, e)               Remove(seq, e)                      (Seq(a), a) => Seq(a)
T197  (seq, old, new)        ReplaceAll(seq, old, new)           (Seq(a), a, a) => Seq(a)
T198  (seq, k, e)            InsertAt(seq, k, e)                 (Seq(a), Int, a) => Seq(a)               k \notin 1..Len(seq) + 1
T199  (s, i, e)              ReplaceAt(s, i, e)                  (Seq(a), Int, a) => Seq(a)
T200  (s, i)                 RemoveAt(s, i)                      (Seq(a), Int) => Seq(a)                  i \notin 0..Len(s) + 1
T201  (elt, seq)             Cons(elt, seq)                      (a, Seq(a)) => Seq(a)
T202  (seq)                  Front(seq)                          Seq(a) => Seq(a)
T203  (seq)                  Last(seq)                           Seq(a) => a                              seq = <<>>
T204  (s, t)                 IsPrefix(s, t)                      (Seq(a), Seq(a)) => Bool
T205  (s, t)                 IsStrictPrefix(s, t)                (Seq(a), Seq(a)) => Bool
T206  (s, t)                 IsSuffix(s, t)                      (Seq(a), Seq(a)) => Bool
T207  (s, t)                 IsStrictSuffix(s, t)                (Seq(a), Seq(a)) => Bool
T208  (s)                    Prefixes(s)                         Seq(a) => Set(Seq(a))
T209  (S)                    CommonPrefixes(S)                   Set(Seq(a)) => Set(Seq(a))
T210  (S)                    LongestCommonPrefix(S)              Set(Seq(a)) => Seq(a)                    S = {}
T211  (a, b)                 SeqMod(a, b)                        (Int, Int) => Int                        b <= 0
T212  (op(_, _), base, seq)  FoldSeq(op, base, seq)              ((a, b) => b, b, Seq(a)) => b
T213  (op(_, _), base, seq)  FoldLeft(op, base, seq)             ((b, a) => b, b, Seq(a)) => b
T214  (op(_, _), seq, base)  FoldRight(op, seq, base)            ((a, b) => b, Seq(a), b) => b
T215  (seqs)                 FlattenSeq(seqs)                    Seq(Seq(a)) => Seq(a)
T216  (s, t)                 Zip(s, t)                           (Seq(a), Seq(b)) => Seq(<<a, b>>)
T217  (s)                    SubSeqs(s)                          Seq(a) => Set(Seq(a))
T218  (needle, haystack)     IndexFirstSubSeq(needle, haystack)  (Seq(a), Seq(a)) => Int                  needle is not a subsequence of haystack
T219  (i, r, s, t)           ReplaceSubSeqAt(i, r, s, t)         (Int, Seq(a), Seq(a), Seq(a)) => Seq(a)  i \notin 1..Len(t) + 1
T220  (r, s, t)              ReplaceFirstSubSeq(r, s, t)         (Seq(a), Seq(a), Seq(a)) => Seq(a)
T221  (r, s, t)              ReplaceAllSubSeqs(r, s, t)          (a, b, c) => d                           always (§5.1)
```

### 6.15 `Folds`

```
T222  (op(_, _), base, f(_), choose(_), S)  MapThenFoldSet(op, base, f, choose, S)  ((a, b) => b, b, c => a, Set(c) => c, Set(c)) => b  S is infinite, or choose(s) \notin s
```

## 7 Inference

**R30.** A module is well typed when each definition and each assumption
has a type: when there is a choice of the variables of the rows of §6, one
for each use of an operator, by which every operand has the type its
operator takes. An expression that has none is a type error.

**R31.** An annotation is not needed where the types follow from the rows
and from one another.

**R32.** Two types are the same only if they are written the same, but for
R26 and R29. So `Seq(T)`, `<<T>>`, `Int -> T` and a record are four types,
`Int` and `Real` two, `Str` and an uninterpreted type C two, and `C` and
`D` two.

**R33.** An assumption must have the type `Bool`. A theorem has no type,
and is not checked.

**R34.** In `x \in S`, bound by a quantifier, `CHOOSE`, a set or a
function, S has a type `Set(T)` and x has T. In `<<x, y>> \in S`, S has
`Set(<<T, U>>)`. In `x, y \in S` both have T.

**R35.** A name bound without a set has one type, its uses'.

**R36.** An operator given as an argument, by name or as a `LAMBDA`, must
have the parameter's type.

**R37.** The string literal `"x_OF_C"`, where x is letters, digits and `_`
and C is a letter in upper case, then letters in upper case, digits and
`_`, has the uninterpreted type C. Any other has `Str`.

## 8 Records and variants

**R38.** `r.f` asks of r a record that has the field f. A record without it
is a type error.

**R39.** A parameter of the type `{ f: T, r }` takes a record with the field
f and any others. One of the type `{ f: T }` takes no others.

**R40.** Records with different fields have different types, and are not
members of one set, nor the two sides of `=`.

**R41.** `Variant("A", e)`, with e in T, has the type `A(T) | r`: it is of
any variant type with that option. Two variants of one tag must have one
type under it.

**R42.** The first operand of `Variant`, `VariantFilter`,
`VariantGetUnsafe` and `VariantGetOrElse` must be a string literal: another
gives the input error `The first argument of Variant must be a string,
found: e`.

**R43.** A tag that the variant's type does not have is a type error.

## 9 Overloaded expressions

An expression of several rows of §6 has the type of one of them, chosen by
the types around it.

**R44.** `<<e1, ..., en>>` has the type `<<T1, ..., Tn>>`, and, where the
elements have one type T, also `Seq(T)`. `<<>>` has `Seq(T)` alone.

**R45.** `f[e]` takes the row that f's type gives: a function's, with e in
its argument; a sequence's, with e in `Int`; a tuple's; or a record's.

**R46.** The index of a tuple must be a numeral from 1 to its length, and
that of a record a string literal, one of its fields. Another index is a
type error.

**R47.** `f[e1, ..., en]` is `f[<<e1, ..., en>>]`, with a tuple.

**R48.** `DOMAIN f` has `Set(T)` for a function from T, `Set(Int)` for a
sequence or a tuple, and `Set(Str)` for a record.

**R49.** `[f EXCEPT ![e] = v]` has f's type; e is as in R45 and R46, and v
has the type of `f[e]`, as has `@`. So for each index of `![e1][e2]`.

**R50.** Where more than one row is left when the types of the whole
definition have been used, the definition has a type error. So a definition
that applies its parameter as a function or as a sequence needs an
annotation, and so does `Op == <<1, 2>>`.

## 10 Definitions

**R51.** A definition annotated with T must have the type T. Where T is
less general than the type inferred, the definition has T.

**R52.** Where T is more general, the definition has the type inferred, and
the checker warns: `D's type annotation T is too general, inferred: U`.

**R53.** The type of an operator with n parameters is `(T1, ..., Tn) => U`;
of one with none, `() => U`, which may be written U; of a function
`f[x \in S] == e`, a function type. An annotation of another form is a type
error.

**R54.** The variables of a definition's type are its own: each use chooses
them anew.

**R55.** So it is for a definition of a `LET`, but for the variables in the
types of the names bound around it, which are the same at each use.

**R56.** A type variable in an annotation in a `LET` is not the one of that
name in the annotation of the definition around it.

**R57.** A parameter has one type in the definition, so a parameter that is
an operator is not used at two.

**R58.** A recursive operator, annotated, has its type in its own body. One
without an annotation has there a type of its own at each use, so an
annotation is needed to check that they agree.

**R59.** Operators that use one another in a cycle are a type error.

**R60.** A constant or variable whose type has variables has one type in
each definition or assumption, chosen anew in the next. A constant operator
`R(_)` is used as a definition is (R54).

## 11 Modules and instances

**R61.** The definitions, constants and assumptions of a module that is
extended are checked as if they were the module's own.

**R62.** In an instance, a constant or variable of the instantiated module
has the type of the expression substituted for it. Its annotation there is
not read, and it needs none.

**R63.** Each instance is checked on its own, whether it is used or not: a
definition that has no type there is a type error.

**R64.** An instance with parameters, `I(x) == INSTANCE M`, of which a
definition is used, must give the input error `Manyan does not type an
instance with parameters: I`.

**R65.** What is `LOCAL` to a module that another extends or instantiates
is checked only if it is used. Its annotations must be readable all the
same.

**R66.** An operator of a module that a heading of §6 names has the type §6
gives it, whatever its definition. One that §6 does not list is a type
error where it is used. So is one of `Json` or `RealTime`; the operators of
`TLCExt` and `Randomization` have the types of their definitions.

## 12 Order of errors

**R67.** One error is reported, the first of: the aliases that do not
parse; the types that do not, and repeated annotations; a missing alias in
a definition's annotation; a constant or variable without an annotation, or
with a missing alias; type errors.

**R68.** The definitions that use no other are checked first, then those
that use only these, and so on; among them each in the order they are
written. The operators of §6 do not count as uses. The first that has a
type error is reported, and no more.

## 13 Annotations are comments

**R69.** Annotations are comments. A check without `-typecheck` or
`-symbolic` must give the same output whatever they say, be they wrong,
repeated or unreadable, and whether or not the module is well typed.

## 14 Differences

Where Manyan's outcome differs from Apalache 0.63.0's by decision. The tests
named pin each, those of `tests/typecheck/standard` unless another place is
given. They have a line `\* semantics: WHY`: the oracle's run requires
Apalache to differ.

Where Apalache ends in an exception, a stack overflow or another's message:

- An alias that uses itself is an input error (R22); Apalache overflows the
  stack. `R22_cycle`, `R22_itself`.
- A decimal numeral has the type `Real` (T2); Apalache ends in an
  exception. `T2`.
- `VariantGetOrElse` with a tag that is not a string literal is an input
  error (R42), as for the other three; Apalache ends in an exception.
  `R42_get_or_else`.
- A definition of a `LET` may have the name of a later definition (R55);
  Apalache ends in an exception. `R55_same_name`.
- A module that is not parsed or accepted exits with 150 (R4), as a check
  of it does; Apalache with 255. `R4_not_parsed`, `R4_not_accepted`.
- Operators that use one another in a cycle are a type error (R59);
  Apalache reports a parse error. `R59_mutual`.
- A repeated field or tag is named as one, and a character that is in no
  token as one (R25, R12); Apalache's reason is about another token.
  `R25_fields`, `R25_tags`, `R12_character`.
- `Json` and `RealTime` may be extended, if nothing of them is used (R66);
  Apalache finds a type error in the first and ends in an exception on the
  second. `R66_json_not_used`, `R66_real_time_not_used`.

Where Apalache accepts what it should not, or rejects what it should
accept:

- A parameter has one type in a `LET` definition that uses it, whatever
  that definition's own uses (R55); Apalache may give it several, and
  accepts expressions that have no type.
  `tests/typecheck/let_param_constraint`. So for a variable whose type has
  variables (R60). `R60_variable_in_let`.
- An operator with variables in its type may be an argument at two types in
  one definition (R36, R54); Apalache takes the first for both.
  `R36_argument_twice`.
- A constant operator may be an argument (R36); Apalache stops.
  `R36_argument_constant`.
- A `LAMBDA` may have another in it (R36); Apalache takes the inner one,
  if its number of parameters is another, for a recursive use of the outer.
  `R36_lambda_in_lambda`.
- A recursive operator may fold (R58); Apalache does not find `ApaFoldSet`
  or `ApaFoldSeqLeft` there. `R58_recursive_fold`.
- A `LOCAL` definition of another module may have a `LAMBDA` (R65); Apalache
  wants an annotation of it. `R65_local_lambda`.
- Of two aliases of one name in a module that is instantiated, the last
  counts, as in any other (R21); Apalache takes them in an order of its own.
  `R21_instance`.
- `CHOOSE <<x, y>> : P` has the tuple's type (R34); Apalache rejects it
  where x and y have one type that P gives. `R34_unbounded_tuple`.
- A record of Type System 1 is rejected inside a record or a variant too
  (R27); Apalache does not look there. `R27_old_record_in_record`.

Where Manyan does less:

- An instance with parameters is not typed (R64). `R64_parameters`.
- A module of the community's is typed only if its file is beside the
  module, as a check needs it, and what that file adds has no type (R66);
  Apalache has its own copy. `R66_not_listed`.

Where the definition reported, its name or its place differs:

- Of two definitions with type errors, one that uses `Any` or another
  operator that Apalache takes from a module's definition is as any other
  (R68); Apalache checks it later. `R68_library`.
- A definition that has no type in an instance is named and placed where it
  is written (R2, R63); Apalache names it `I!Q`, at the `INSTANCE`.
  `R63_not_used`.
- A `LOCAL` definition of another module has its own name (R2, R65);
  Apalache has `LOCAL1!R`, with a number of its own. `R65_local_used`.

Two more, of names alone, are not compared:

- Apalache names an assumption with a number of its own, `ASSUME12`.
- For a definition, Apalache's input errors have at times `some
  declaration` for its name.

## 15 Versions

- 0.1: Apalache 0.63.0's Type System 1.2, with §14's differences.

A change to a rule, to a row of §6 or to §14 is a new version of this
Standard, listed here with what changed. A number is not used again.

## 16 Exclusions

Not covered: Type System 1, and Apalache's `--features=no-rows`; the
messages that explain a type error; how `-symbolic` uses the types; and
modules of Apalache's or the community's that §6 has no heading for.

## Annex A Rules tested one way

A rule is tested by a module it accepts and by one whose violation it
reports. These have only one of the two:

| Rule | Why |
|---|---|
| R4 | A module that parses and is accepted is every other test. |
| R59 | It rejects; operators in no cycle are every other test. |
| R67 | It orders errors, so each of its tests has one. |
| R69 | It says that no annotation is an error. |
