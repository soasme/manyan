---------------------------- MODULE Both ----------------------------
(***************************************************************************)
(* A component that reads a store outside React and subscribes to it:      *)
(*                                                                         *)
(*   const [seen, setSeen] = useState(store.value);                        *)
(*   useEffect(() => {                                                     *)
(*     setSeen(store.value);                                      // Fixed *)
(*     return store.subscribe(() => setSeen(store.value));                 *)
(*   }, []);                                                               *)
(*                                                                         *)
(* The store can change after the render and before the effect subscribes. *)
(* Without the marked line the component never hears of that change.       *)
(***************************************************************************)
EXTENDS React, SequencesExt, FiniteSetsExt

CONSTANT Fixed

App == Element("Price", NoProps)
World == [value |-> 1, listeners |-> {}]

View(type, props, state, w) ==
    Output(<<>>, <<PassiveEffect("subscribe", <<>>)>>, {})

\* useState(store.value): the store still has its first value at mount.
Hooks(type, props) == [seen |-> 1]

Act(type, action, ctx, w) ==
    CASE action = <<"setup", "subscribe">> ->
           Result([w EXCEPT !.listeners = @ \cup {ctx.self}],
                  IF Fixed THEN <<Set(ctx.self, "seen", w.value)>> ELSE <<>>,
                  <<>>)
      [] action = <<"cleanup", "subscribe">> ->
           Nothing([w EXCEPT !.listeners = @ \ {ctx.self}])

\* The store changes once and tells whoever is listening then.
Changes(w) ==
    IF w.value = 2 THEN {}
    ELSE LET next == [w EXCEPT !.value = 2]
         IN {Result(next,
                    IF w.listeners = {} THEN <<>>
                    ELSE <<Set(CHOOSE l \in w.listeners : TRUE, "seen", 2)>>,
                    <<>>)}

BothOk == Reverse(<<1,2>>) = <<2,1>> /\ SymDiff({1},{2}) = {1,2}
ShowsStoreValue ==
    Quiescent => \A p \in Instances("Price") : StateOf(p).seen = world.value
=============================================================================
