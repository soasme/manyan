import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.ToLtl
import Manyanlib.Ref.Spec.Prune
set_option profiler true
set_option profiler.threshold 2000
set_option Elab.async false

/-! Goals of the theorems of module LamportMutex_proofs, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false

set_option maxRecDepth 4128

namespace LamportMutexproofs
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

#print "@@ 23 m"
def m : Module :=
  { name := "LamportMutex_proofs", extends_ := ["LamportMutex", "SequenceTheorems", "TLAPS"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("TypeCorrect", [], .op
  "=>"
  [.name "Spec", .op "[]" [.name "TypeOK"]]),
      ("Contains", ["s", "mtype"], .bind
  (.ex)
  "i"
  (.op
    ".."
    [.int 1, .op "Len" [.name "s"]])
  (.op
    "="
    [.op
       "app"
       [.op "app" [.name "s", .name "i"],
        .str "type"],
     .name "mtype"])),
      ("AtMostOne", ["s", "mtype"], .bind
  (.all)
  "i"
  (.op
    ".."
    [.int 1, .op "Len" [.name "s"]])
  (.bind
    (.all)
    "j"
    (.op
      ".."
      [.int 1, .op "Len" [.name "s"]])
    (.op
      "=>"
      [.op
         "/\\"
         [.op
            "="
            [.op
               "app"
               [.op
                  "app"
                  [.name "s", .name "i"],
                .str "type"],
             .name "mtype"],
          .op
            "="
            [.op
               "app"
               [.op
                  "app"
                  [.name "s", .name "j"],
                .str "type"],
             .name "mtype"]],
       .op "=" [.name "i", .name "j"]]))),
      ("Precedes", ["s", "mt1", "mt2"], .bind
  (.all)
  "i"
  (.op
    ".."
    [.int 1, .op "Len" [.name "s"]])
  (.bind
    (.all)
    "j"
    (.op
      ".."
      [.int 1, .op "Len" [.name "s"]])
    (.op
      "=>"
      [.op
         "/\\"
         [.op
            "="
            [.op
               "app"
               [.op
                  "app"
                  [.name "s", .name "i"],
                .str "type"],
             .name "mt1"],
          .op
            "="
            [.op
               "app"
               [.op
                  "app"
                  [.name "s", .name "j"],
                .str "type"],
             .name "mt2"]],
       .op "<" [.name "i", .name "j"]]))),
      ("NetworkInv", ["p", "q"], .letIn
  "s"
  []
  (.op
    "app"
    [.op "app" [.name "network", .name "p"],
     .name "q"])
  (.op
    "/\\"
    [.op
       "/\\"
       [.op
          "/\\"
          [.op
             "AtMostOne"
             [.name "s", .str "req"],
           .op
             "AtMostOne"
             [.name "s", .str "ack"]],
        .op
          "AtMostOne"
          [.name "s", .str "rel"]],
     .op
       "="
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "p"],
           .name "p"],
        .op "<<>>" []]])),
      ("CommInv", ["p"], .op
  "\\/"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "="
              [.op
                 "app"
                 [.op
                    "app"
                    [.name "req", .name "p"],
                  .name "p"],
               .int 0],
            .op
              "="
              [.op
                 "app"
                 [.name "ack", .name "p"],
               .op "{}" []]],
         .op
           "\\notin"
           [.name "p", .name "crit"]],
      .bind
        (.all)
        "q"
        (.name "Proc")
        (.op
          "/\\"
          [.op
             "~"
             [.op
                "Contains"
                [.op
                   "app"
                   [.op
                      "app"
                      [.name "network", .name "p"],
                    .name "q"],
                 .str "req"]],
           .op
             "~"
             [.op
                "Contains"
                [.op
                   "app"
                   [.op
                      "app"
                      [.name "network", .name "q"],
                    .name "p"],
                 .str "ack"]]])],
   .op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              ">"
              [.op
                 "app"
                 [.op
                    "app"
                    [.name "req", .name "p"],
                  .name "p"],
               .int 0],
            .op
              "\\in"
              [.name "p",
               .op
                 "app"
                 [.name "ack", .name "p"]]],
         .op
           "=>"
           [.op
              "\\in"
              [.name "p", .name "crit"],
            .op
              "="
              [.op
                 "app"
                 [.name "ack", .name "p"],
               .name "Proc"]]],
      .bind
        (.all)
        "q"
        (.name "Proc")
        (.letIn
          "pq"
          []
          (.op
            "app"
            [.op
               "app"
               [.name "network", .name "p"],
             .name "q"])
          (.letIn
            "qp"
            []
            (.op
              "app"
              [.op
                 "app"
                 [.name "network", .name "q"],
               .name "p"])
            (.op
              "\\/"
              [.op
                 "\\/"
                 [.op
                    "/\\"
                    [.op
                       "\\in"
                       [.name "q",
                        .op
                          "app"
                          [.name "ack", .name "p"]],
                     .op
                       "/\\"
                       [.op
                          "/\\"
                          [.op
                             "~"
                             [.op
                                "Contains"
                                [.name "pq", .str "req"]],
                           .op
                             "~"
                             [.op
                                "Contains"
                                [.name "qp", .str "ack"]]],
                        .op
                          "~"
                          [.op
                             "Contains"
                             [.name "pq", .str "rel"]]]],
                  .op
                    "/\\"
                    [.op
                       "/\\"
                       [.op
                          "\\notin"
                          [.name "q",
                           .op
                             "app"
                             [.name "ack", .name "p"]],
                        .op
                          "Contains"
                          [.name "qp", .str "ack"]],
                     .op
                       "/\\"
                       [.op
                          "~"
                          [.op
                             "Contains"
                             [.name "pq", .str "req"]],
                        .op
                          "~"
                          [.op
                             "Contains"
                             [.name "pq", .str "rel"]]]]],
               .op
                 "/\\"
                 [.op
                    "/\\"
                    [.op
                       "\\notin"
                       [.name "q",
                        .op
                          "app"
                          [.name "ack", .name "p"]],
                     .op
                       "Contains"
                       [.name "pq", .str "req"]],
                  .op
                    "/\\"
                    [.op
                       "~"
                       [.op
                          "Contains"
                          [.name "qp", .str "ack"]],
                     .op
                       "Precedes"
                       [.name "pq",
                        .str "rel",
                        .str "req"]]]])))]]),
      ("BasicInv", [], .op
  "/\\"
  [.bind
     (.all)
     "p"
     (.name "Proc")
     (.bind
       (.all)
       "q"
       (.name "Proc")
       (.op
         "NetworkInv"
         [.name "p", .name "q"])),
   .bind
     (.all)
     "p"
     (.name "Proc")
     (.op "CommInv" [.name "p"])]),
      ("BasicInvariant", [], .op
  "=>"
  [.name "Spec", .op "[]" [.name "BasicInv"]]),
      ("ClockInvInner", ["p", "q"], .letIn
  "pq"
  []
  (.op
    "app"
    [.op "app" [.name "network", .name "p"],
     .name "q"])
  (.letIn
    "qp"
    []
    (.op
      "app"
      [.op "app" [.name "network", .name "q"],
       .name "p"])
    (.op
      "/\\"
      [.op
         "/\\"
         [.bind
            (.all)
            "i"
            (.op
              ".."
              [.int 1,
               .op "Len" [.name "pq"]])
            (.op
              "=>"
              [.op
                 "="
                 [.op
                    "app"
                    [.op
                       "app"
                       [.name "pq", .name "i"],
                     .str "type"],
                  .str "req"],
               .op
                 "="
                 [.op
                    "app"
                    [.op
                       "app"
                       [.name "pq", .name "i"],
                     .str "clock"],
                  .op
                    "app"
                    [.op
                       "app"
                       [.name "req", .name "p"],
                     .name "p"]]]),
          .op
            "=>"
            [.op
               "\\/"
               [.op
                  "Contains"
                  [.name "qp", .str "ack"],
                .op
                  "\\in"
                  [.name "q",
                   .op
                     "app"
                     [.name "ack", .name "p"]]],
             .op
               "/\\"
               [.op
                  "/\\"
                  [.op
                     "="
                     [.op
                        "app"
                        [.op
                           "app"
                           [.name "req", .name "q"],
                         .name "p"],
                      .op
                        "app"
                        [.op
                           "app"
                           [.name "req", .name "p"],
                         .name "p"]],
                   .op
                     ">"
                     [.op
                        "app"
                        [.name "clock", .name "q"],
                      .op
                        "app"
                        [.op
                           "app"
                           [.name "req", .name "p"],
                         .name "p"]]],
                .op
                  "=>"
                  [.op
                     "Precedes"
                     [.name "qp",
                      .str "ack",
                      .str "req"],
                   .bind
                     (.all)
                     "i"
                     (.op
                       ".."
                       [.int 1,
                        .op "Len" [.name "qp"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "qp", .name "i"],
                              .str "type"],
                           .str "req"],
                        .op
                          ">"
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "qp", .name "i"],
                              .str "clock"],
                           .op
                             "app"
                             [.op
                                "app"
                                [.name "req", .name "p"],
                              .name "p"]]])]]]],
       .op
         "=>"
         [.op
            "\\in"
            [.name "p", .name "crit"],
          .op
            "beats"
            [.name "p", .name "q"]]]))),
      ("ClockInv", [], .bind
  (.all)
  "p"
  (.name "Proc")
  (.bind
    (.all)
    "q"
    (.op
      "\\"
      [.name "Proc", .op "{}" [.name "p"]])
    (.op
      "ClockInvInner"
      [.name "p", .name "q"]))),
      ("ClockInvariant", [], .op
  "=>"
  [.name "Spec", .op "[]" [.name "ClockInv"]]),
      ("Safety", [], .op
  "=>"
  [.name "Spec", .op "[]" [.name "Mutex"]]),
      ("BoundedNetworkInv", [], .op
  "=>"
  [.name "Spec",
   .op "[]" [.name "BoundedNetwork"]])] }

#print "@@ 519 mods"
def mods : List Module := [
  { name := "LamportMutex", extends_ := ["Naturals", "Sequences"], consts := ["N", "maxClock"], vars := ["clock", "req", "ack", "network", "crit"],
    arities := [], locals := [], declAt := [("N", 0), ("maxClock", 0), ("clock", 4), ("req", 4), ("ack", 4), ("network", 4), ("crit", 4)],
    instances := [],
    assumes := [.name "NType",
      .name "maxClockType"],
    defs := [
      ("NType", [], .op "\\in" [.name "N", .name "Nat"]),
      ("maxClockType", [], .op "\\in" [.name "maxClock", .name "Nat"]),
      ("Proc", [], .op ".." [.int 1, .name "N"]),
      ("Clock", [], .op
  "\\"
  [.name "Nat", .op "{}" [.int 0]]),
      ("ReqMessage", ["c"], .record
  [("type", .str "req"), ("clock", .name "c")]),
      ("AckMessage", [], .record
  [("type", .str "ack"), ("clock", .int 0)]),
      ("RelMessage", [], .record
  [("type", .str "rel"), ("clock", .int 0)]),
      ("Message", [], .op
  "\\cup"
  [.op
     "{}"
     [.name "AckMessage", .name "RelMessage"],
   .bind
     (.map)
     "c"
     (.name "Clock")
     (.op "ReqMessage" [.name "c"])]),
      ("TypeOK", [], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "\\in"
              [.name "clock",
               .op
                 "->"
                 [.name "Proc", .name "Clock"]],
            .op
              "\\in"
              [.name "req",
               .op
                 "->"
                 [.name "Proc",
                  .op
                    "->"
                    [.name "Proc", .name "Nat"]]]],
         .op
           "\\in"
           [.name "ack",
            .op
              "->"
              [.name "Proc",
               .op "SUBSET" [.name "Proc"]]]],
      .op
        "\\in"
        [.name "network",
         .op
           "->"
           [.name "Proc",
            .op
              "->"
              [.name "Proc",
               .op "Seq" [.name "Message"]]]]],
   .op
     "\\in"
     [.name "crit",
      .op "SUBSET" [.name "Proc"]]]),
      ("Init", [], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "="
              [.name "clock",
               .bind
                 (.fcn)
                 "p"
                 (.name "Proc")
                 (.int 1)],
            .op
              "="
              [.name "req",
               .bind
                 (.fcn)
                 "p"
                 (.name "Proc")
                 (.bind
                   (.fcn)
                   "q"
                   (.name "Proc")
                   (.int 0))]],
         .op
           "="
           [.name "ack",
            .bind
              (.fcn)
              "p"
              (.name "Proc")
              (.op "{}" [])]],
      .op
        "="
        [.name "network",
         .bind
           (.fcn)
           "p"
           (.name "Proc")
           (.bind
             (.fcn)
             "q"
             (.name "Proc")
             (.op "<<>>" []))]],
   .op "=" [.name "crit", .op "{}" []]]),
      ("beats", ["p", "q"], .op
  "\\/"
  [.op
     "\\/"
     [.op
        "="
        [.op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "q"],
         .int 0],
      .op
        "<"
        [.op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "p"],
         .op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "q"]]],
   .op
     "/\\"
     [.op
        "="
        [.op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "p"],
         .op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "q"]],
      .op "<" [.name "p", .name "q"]]]),
      ("Broadcast", ["s", "m"], .bind
  (.fcn)
  "r"
  (.name "Proc")
  (.op
    "IF"
    [.op "=" [.name "s", .name "r"],
     .op
       "app"
       [.op
          "app"
          [.name "network", .name "s"],
        .name "r"],
     .op
       "Append"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "s"],
           .name "r"],
        .name "m"]])),
      ("Request", ["p"], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "="
              [.op
                 "app"
                 [.op
                    "app"
                    [.name "req", .name "p"],
                  .name "p"],
               .int 0],
            .op
              "="
              [.op "'" [.name "req"],
               .except
                 (.name "req")
                 [([.name "p", .name "p"],
                   .op
                     "app"
                     [.name "clock", .name "p"])]]],
         .op
           "="
           [.op "'" [.name "network"],
            .except
              (.name "network")
              [([.name "p"],
                .op
                  "Broadcast"
                  [.name "p",
                   .op
                     "ReqMessage"
                     [.op
                        "app"
                        [.name "clock", .name "p"]]])]]],
      .op
        "="
        [.op "'" [.name "ack"],
         .except
           (.name "ack")
           [([.name "p"],
             .op "{}" [.name "p"])]]],
   .op
     "UNCHANGED"
     [.op
        "<<>>"
        [.name "clock", .name "crit"]]]),
      ("ReceiveRequest", ["p", "q"], .op
  "/\\"
  [.op
     "#"
     [.op
        "app"
        [.op
           "app"
           [.name "network", .name "q"],
         .name "p"],
      .op "<<>>" []],
   .letIn
     "m"
     []
     (.op
       "Head"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "q"],
           .name "p"]])
     (.letIn
       "c"
       []
       (.op "app" [.name "m", .str "clock"])
       (.op
         "/\\"
         [.op
            "/\\"
            [.op
               "/\\"
               [.op
                  "/\\"
                  [.op
                     "="
                     [.op
                        "app"
                        [.name "m", .str "type"],
                      .str "req"],
                   .op
                     "="
                     [.op "'" [.name "req"],
                      .except
                        (.name "req")
                        [([.name "p", .name "q"],
                          .name "c")]]],
                .op
                  "="
                  [.op "'" [.name "clock"],
                   .except
                     (.name "clock")
                     [([.name "p"],
                       .op
                         "IF"
                         [.op
                            ">"
                            [.name "c",
                             .op
                               "app"
                               [.name "clock", .name "p"]],
                          .op
                            "+"
                            [.name "c", .int 1],
                          .op
                            "+"
                            [.name "@", .int 1]])]]],
             .op
               "="
               [.op "'" [.name "network"],
                .except
                  (.name "network")
                  [([.name "q", .name "p"],
                    .op "Tail" [.name "@"]),
                   ([.name "p", .name "q"],
                    .op
                      "Append"
                      [.name "@", .name "AckMessage"])]]],
          .op
            "UNCHANGED"
            [.op
               "<<>>"
               [.name "ack", .name "crit"]]]))]),
      ("ReceiveAck", ["p", "q"], .op
  "/\\"
  [.op
     "#"
     [.op
        "app"
        [.op
           "app"
           [.name "network", .name "q"],
         .name "p"],
      .op "<<>>" []],
   .letIn
     "m"
     []
     (.op
       "Head"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "q"],
           .name "p"]])
     (.op
       "/\\"
       [.op
          "/\\"
          [.op
             "/\\"
             [.op
                "="
                [.op
                   "app"
                   [.name "m", .str "type"],
                 .str "ack"],
              .op
                "="
                [.op "'" [.name "ack"],
                 .except
                   (.name "ack")
                   [([.name "p"],
                     .op
                       "\\cup"
                       [.name "@",
                        .op "{}" [.name "q"]])]]],
           .op
             "="
             [.op "'" [.name "network"],
              .except
                (.name "network")
                [([.name "q", .name "p"],
                  .op "Tail" [.name "@"])]]],
        .op
          "UNCHANGED"
          [.op
             "<<>>"
             [.name "clock",
              .name "req",
              .name "crit"]]])]),
      ("Enter", ["p"], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "="
           [.op
              "app"
              [.name "ack", .name "p"],
            .name "Proc"],
         .bind
           (.all)
           "q"
           (.op
             "\\"
             [.name "Proc",
              .op "{}" [.name "p"]])
           (.op
             "beats"
             [.name "p", .name "q"])],
      .op
        "="
        [.op "'" [.name "crit"],
         .op
           "\\cup"
           [.name "crit",
            .op "{}" [.name "p"]]]],
   .op
     "UNCHANGED"
     [.op
        "<<>>"
        [.name "clock",
         .name "req",
         .name "ack",
         .name "network"]]]),
      ("Exit", ["p"], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "/\\"
              [.op
                 "\\in"
                 [.name "p", .name "crit"],
               .op
                 "="
                 [.op "'" [.name "crit"],
                  .op
                    "\\"
                    [.name "crit",
                     .op "{}" [.name "p"]]]],
            .op
              "="
              [.op "'" [.name "network"],
               .except
                 (.name "network")
                 [([.name "p"],
                   .op
                     "Broadcast"
                     [.name "p", .name "RelMessage"])]]],
         .op
           "="
           [.op "'" [.name "req"],
            .except
              (.name "req")
              [([.name "p", .name "p"],
                .int 0)]]],
      .op
        "="
        [.op "'" [.name "ack"],
         .except
           (.name "ack")
           [([.name "p"], .op "{}" [])]]],
   .op "UNCHANGED" [.name "clock"]]),
      ("ReceiveRelease", ["p", "q"], .op
  "/\\"
  [.op
     "#"
     [.op
        "app"
        [.op
           "app"
           [.name "network", .name "q"],
         .name "p"],
      .op "<<>>" []],
   .letIn
     "m"
     []
     (.op
       "Head"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "q"],
           .name "p"]])
     (.op
       "/\\"
       [.op
          "/\\"
          [.op
             "/\\"
             [.op
                "="
                [.op
                   "app"
                   [.name "m", .str "type"],
                 .str "rel"],
              .op
                "="
                [.op "'" [.name "req"],
                 .except
                   (.name "req")
                   [([.name "p", .name "q"],
                     .int 0)]]],
           .op
             "="
             [.op "'" [.name "network"],
              .except
                (.name "network")
                [([.name "q", .name "p"],
                  .op "Tail" [.name "@"])]]],
        .op
          "UNCHANGED"
          [.op
             "<<>>"
             [.name "clock",
              .name "ack",
              .name "crit"]]])]),
      ("Next", [], .op
  "\\/"
  [.bind
     (.ex)
     "p"
     (.name "Proc")
     (.op
       "\\/"
       [.op
          "\\/"
          [.op "Request" [.name "p"],
           .op "Enter" [.name "p"]],
        .op "Exit" [.name "p"]]),
   .bind
     (.ex)
     "p"
     (.name "Proc")
     (.bind
       (.ex)
       "q"
       (.op
         "\\"
         [.name "Proc", .op "{}" [.name "p"]])
       (.op
         "\\/"
         [.op
            "\\/"
            [.op
               "ReceiveRequest"
               [.name "p", .name "q"],
             .op
               "ReceiveAck"
               [.name "p", .name "q"]],
          .op
            "ReceiveRelease"
            [.name "p", .name "q"]]))]),
      ("vars", [], .op
  "<<>>"
  [.name "req",
   .name "network",
   .name "clock",
   .name "ack",
   .name "crit"]),
      ("Spec", [], .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op
        "[A]_"
        [.name "Next", .name "vars"]]]),
      ("ClockConstraint", [], .bind
  (.all)
  "p"
  (.name "Proc")
  (.op
    "<="
    [.op "app" [.name "clock", .name "p"],
     .name "maxClock"])),
      ("BoundedNetwork", [], .bind
  (.all)
  "p"
  (.name "Proc")
  (.bind
    (.all)
    "q"
    (.name "Proc")
    (.op
      "<="
      [.op
         "Len"
         [.op
            "app"
            [.op
               "app"
               [.name "network", .name "p"],
             .name "q"]],
       .int 3]))),
      ("Mutex", [], .bind
  (.all)
  "p"
  (.name "crit")
  (.bind
    (.all)
    "q"
    (.name "crit")
    (.op "=" [.name "p", .name "q"])))] },
  { name := "SequenceTheorems", extends_ := ["Sequences", "Functions"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("SeqDef", [], .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "="
    [.op "Seq" [.name "S"],
     .op
       "UNION"
       [.bind
          (.map)
          "n"
          (.name "Nat")
          (.op
            "->"
            [.op ".." [.int 1, .name "n"],
             .name "S"])]])),
      ("ConcatSimplifications", [], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.bind
              (.all)
              "S"
              (.name "$any")
              (.bind
                (.all)
                "s"
                (.op "Seq" [.name "S"])
                (.bind
                  (.all)
                  "t"
                  (.op "Seq" [.name "S"])
                  (.op
                    "=>"
                    [.op
                       "="
                       [.op
                          "\\o"
                          [.name "s", .name "t"],
                        .name "s"],
                     .op
                       "="
                       [.name "t", .op "<<>>" []]]))),
            .bind
              (.all)
              "S"
              (.name "$any")
              (.bind
                (.all)
                "s"
                (.op "Seq" [.name "S"])
                (.bind
                  (.all)
                  "t"
                  (.op "Seq" [.name "S"])
                  (.op
                    "=>"
                    [.op
                       "="
                       [.op
                          "\\o"
                          [.name "s", .name "t"],
                        .name "t"],
                     .op
                       "="
                       [.name "s", .op "<<>>" []]])))],
         .bind
           (.all)
           "S"
           (.name "$any")
           (.bind
             (.all)
             "s"
             (.op "Seq" [.name "S"])
             (.bind
               (.all)
               "t"
               (.op "Seq" [.name "S"])
               (.op
                 "=>"
                 [.op
                    "="
                    [.op
                       "\\o"
                       [.name "s", .name "t"],
                     .op "<<>>" []],
                  .op
                    "/\\"
                    [.op
                       "="
                       [.name "s", .op "<<>>" []],
                     .op
                       "="
                       [.name "t", .op "<<>>" []]]])))],
      .bind
        (.all)
        "S"
        (.name "$any")
        (.bind
          (.all)
          "s"
          (.op "Seq" [.name "S"])
          (.bind
            (.all)
            "t"
            (.op "Seq" [.name "S"])
            (.bind
              (.all)
              "v"
              (.op "Seq" [.name "S"])
              (.op
                "=>"
                [.op
                   "="
                   [.op
                      "\\o"
                      [.name "s", .name "t"],
                    .op
                      "\\o"
                      [.name "s", .name "v"]],
                 .op
                   "="
                   [.name "t", .name "v"]]))))],
   .bind
     (.all)
     "S"
     (.name "$any")
     (.bind
       (.all)
       "s"
       (.op "Seq" [.name "S"])
       (.bind
         (.all)
         "t"
         (.op "Seq" [.name "S"])
         (.bind
           (.all)
           "v"
           (.op "Seq" [.name "S"])
           (.op
             "=>"
             [.op
                "="
                [.op
                   "\\o"
                   [.name "s", .name "v"],
                 .op
                   "\\o"
                   [.name "t", .name "v"]],
              .op
                "="
                [.name "s", .name "t"]]))))]),
      ("EmptySingletonIsInjective", [], .op
  "/\\"
  [.op "IsInjective" [.op "<<>>" []],
   .bind
     (.all)
     "e"
     (.name "$any")
     (.op
       "IsInjective"
       [.op "<<>>" [.name "e"]])])] },
  { name := "Functions", extends_ := ["Integers", "Folds"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Restrict", ["f", "S"], .bind
  (.fcn)
  "x"
  (.name "S")
  (.op "app" [.name "f", .name "x"])),
      ("RestrictDomain", ["f", "Test"], .op
  "Restrict"
  [.name "f",
   .bind
     (.filter)
     "x"
     (.op "DOMAIN" [.name "f"])
     (.op "Test" [.name "x"])]),
      ("RestrictValues", ["f", "Test"], .letIn
  "S"
  []
  (.bind
    (.filter)
    "x"
    (.op "DOMAIN" [.name "f"])
    (.op
      "Test"
      [.op "app" [.name "f", .name "x"]]))
  (.op "Restrict" [.name "f", .name "S"])),
      ("IsRestriction", ["narrow", "wide"], .op
  "/\\"
  [.op
     "\\subseteq"
     [.op "DOMAIN" [.name "narrow"],
      .op "DOMAIN" [.name "wide"]],
   .bind
     (.all)
     "x"
     (.op
       "\\cap"
       [.op "DOMAIN" [.name "narrow"],
        .op "DOMAIN" [.name "wide"]])
     (.op
       "="
       [.op "app" [.name "narrow", .name "x"],
        .op "app" [.name "wide", .name "x"]])]),
      ("Range", ["f"], .bind
  (.map)
  "x"
  (.op "DOMAIN" [.name "f"])
  (.op "app" [.name "f", .name "x"])),
      ("Pointwise", ["f", "g", "T"], .bind
  (.fcn)
  "e"
  (.op "DOMAIN" [.name "f"])
  (.op
    "T"
    [.op "app" [.name "f", .name "e"],
     .op "app" [.name "g", .name "e"]])),
      ("Inverse", ["f", "S", "T"], .bind
  (.fcn)
  "t"
  (.name "T")
  (.bind
    (.choose)
    "s"
    (.name "S")
    (.op
      "=>"
      [.op
         "\\in"
         [.name "t", .op "Range" [.name "f"]],
       .op
         "="
         [.op "app" [.name "f", .name "s"],
          .name "t"]]))),
      ("AntiFunction", ["f"], .op
  "Inverse"
  [.name "f",
   .op "DOMAIN" [.name "f"],
   .op "Range" [.name "f"]]),
      ("IsInjective", ["f"], .bind
  (.all)
  "a"
  (.op "DOMAIN" [.name "f"])
  (.bind
    (.all)
    "b"
    (.op "DOMAIN" [.name "f"])
    (.op
      "=>"
      [.op
         "="
         [.op "app" [.name "f", .name "a"],
          .op "app" [.name "f", .name "b"]],
       .op "=" [.name "a", .name "b"]]))),
      ("Injection", ["S", "T"], .bind
  (.filter)
  "M"
  (.op "->" [.name "S", .name "T"])
  (.op "IsInjective" [.name "M"])),
      ("Surjection", ["S", "T"], .bind
  (.filter)
  "M"
  (.op "->" [.name "S", .name "T"])
  (.bind
    (.all)
    "t"
    (.name "T")
    (.bind
      (.ex)
      "s"
      (.name "S")
      (.op
        "="
        [.op "app" [.name "M", .name "s"],
         .name "t"])))),
      ("Bijection", ["S", "T"], .op
  "\\cap"
  [.op "Injection" [.name "S", .name "T"],
   .op "Surjection" [.name "S", .name "T"]]),
      ("ExistsInjection", ["S", "T"], .op
  "#"
  [.op "Injection" [.name "S", .name "T"],
   .op "{}" []]),
      ("ExistsSurjection", ["S", "T"], .op
  "#"
  [.op "Surjection" [.name "S", .name "T"],
   .op "{}" []]),
      ("ExistsBijection", ["S", "T"], .op
  "#"
  [.op "Bijection" [.name "S", .name "T"],
   .op "{}" []]),
      ("FoldFunctionOnSet", ["op", "base", "fun", "indices"], .op
  "MapThenFoldSet"
  [.name "op",
   .name "base",
   .lambda
     ["i"]
     (.op "app" [.name "fun", .name "i"]),
   .lambda
     ["s"]
     (.bind
       (.choose)
       "x"
       (.name "s")
       (.bool true)),
   .name "indices"]),
      ("FoldFunction", ["op", "base", "fun"], .op
  "FoldFunctionOnSet"
  [.name "op",
   .name "base",
   .name "fun",
   .op "DOMAIN" [.name "fun"]]),
      ("SumFunctionOnSet", ["fun", "indices"], .op
  "FoldFunctionOnSet"
  [.lambda
     ["$a", "$b"]
     (.op "+" [.name "$a", .name "$b"]),
   .int 0,
   .name "fun",
   .name "indices"]),
      ("SumFunction", ["fun"], .op
  "SumFunctionOnSet"
  [.name "fun", .op "DOMAIN" [.name "fun"]])] },
  { name := "Folds", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("MapThenFoldSet", ["op", "base", "f", "choose", "S"], .letIn
  "iter"
  []
  (.bind
    (.recfcn)
    "s"
    (.op "SUBSET" [.name "S"])
    (.letIn
      "iter"
      []
      (.name "$self")
      (.op
        "IF"
        [.op "=" [.name "s", .op "{}" []],
         .name "base",
         .letIn
           "x"
           []
           (.op "choose" [.name "s"])
           (.op
             "op"
             [.op "f" [.name "x"],
              .op
                "app"
                [.name "iter",
                 .op
                   "\\"
                   [.name "s",
                    .op "{}" [.name "x"]]]])])))
  (.op "app" [.name "iter", .name "S"]))] },
  { name := "NaturalsInduction", extends_ := ["Integers"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("NatInductiveDefHypothesis", ["f", "f0", "Def"], .op
  "="
  [.name "f",
   .bind
     (.choose)
     "g"
     (.name "$any")
     (.op
       "="
       [.name "g",
        .bind
          (.fcn)
          "i"
          (.name "Nat")
          (.op
            "IF"
            [.op "=" [.name "i", .int 0],
             .name "f0",
             .op
               "Def"
               [.op
                  "app"
                  [.name "g",
                   .op
                     "-"
                     [.name "i", .int 1]],
                .name "i"]])])]),
      ("NatInductiveDefConclusion", ["f", "f0", "Def"], .op
  "="
  [.name "f",
   .bind
     (.fcn)
     "i"
     (.name "Nat")
     (.op
       "IF"
       [.op "=" [.name "i", .int 0],
        .name "f0",
        .op
          "Def"
          [.op
             "app"
             [.name "f",
              .op "-" [.name "i", .int 1]],
           .name "i"]])]),
      ("FiniteNatInductiveDefHypothesis", ["f", "c", "Def", "m", "n"], .op
  "="
  [.name "f",
   .bind
     (.choose)
     "g"
     (.name "$any")
     (.op
       "="
       [.name "g",
        .bind
          (.fcn)
          "i"
          (.op ".." [.name "m", .name "n"])
          (.op
            "IF"
            [.op "=" [.name "i", .name "m"],
             .name "c",
             .op
               "Def"
               [.op
                  "app"
                  [.name "g",
                   .op
                     "-"
                     [.name "i", .int 1]],
                .name "i"]])])]),
      ("FiniteNatInductiveDefConclusion", ["f", "c", "Def", "m", "n"], .op
  "="
  [.name "f",
   .bind
     (.fcn)
     "i"
     (.op ".." [.name "m", .name "n"])
     (.op
       "IF"
       [.op "=" [.name "i", .name "m"],
        .name "c",
        .op
          "Def"
          [.op
             "app"
             [.name "f",
              .op "-" [.name "i", .int 1]],
           .name "i"]])])] },
  { name := "TLAPS", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("SimpleArithmetic", [], .bool true),
      ("SMT", [], .bool true),
      ("SMTT", ["X"], .bool true),
      ("CVC3", [], .bool true),
      ("CVC3T", ["X"], .bool true),
      ("CVC4", [], .bool true),
      ("CVC4T", ["X"], .bool true),
      ("Yices", [], .bool true),
      ("YicesT", ["X"], .bool true),
      ("veriT", [], .bool true),
      ("veriTT", ["X"], .bool true),
      ("Zipper", [], .bool true),
      ("ZipperT", ["X"], .bool true),
      ("Z3", [], .bool true),
      ("Z3T", ["X"], .bool true),
      ("Spass", [], .bool true),
      ("SpassT", ["X"], .bool true),
      ("LS4", [], .bool true),
      ("LS4T", ["X"], .bool true),
      ("PTL", [], .bool true),
      ("Zenon", [], .bool true),
      ("ZenonT", ["X"], .bool true),
      ("Isa", [], .bool true),
      ("IsaT", ["X"], .bool true),
      ("IsaM", ["X"], .bool true),
      ("IsaMT", ["X", "Y"], .bool true),
      ("IsaWithSetExtensionality", [], .bool true),
      ("SetExtensionality", [], .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.bind
         (.all)
         "x"
         (.name "$any")
         (.op
           "<=>"
           [.op "\\in" [.name "x", .name "S"],
            .op
              "\\in"
              [.name "x", .name "T"]]),
       .op "=" [.name "S", .name "T"]]))),
      ("NoSetContainsEverything", [], .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.ex)
    "x"
    (.name "$any")
    (.op "\\notin" [.name "x", .name "S"]))),
      ("SlowZenon", [], .bool true),
      ("SlowerZenon", [], .bool true),
      ("VerySlowZenon", [], .bool true),
      ("SlowestZenon", [], .bool true),
      ("Auto", [], .bool true),
      ("SlowAuto", [], .bool true),
      ("SlowerAuto", [], .bool true),
      ("SlowestAuto", [], .bool true),
      ("Force", [], .bool true),
      ("SlowForce", [], .bool true),
      ("SlowerForce", [], .bool true),
      ("SlowestForce", [], .bool true),
      ("SimplifyAndSolve", [], .bool true),
      ("SlowSimplifyAndSolve", [], .bool true),
      ("SlowerSimplifyAndSolve", [], .bool true),
      ("SlowestSimplifyAndSolve", [], .bool true),
      ("Simplification", [], .bool true),
      ("SlowSimplification", [], .bool true),
      ("SlowerSimplification", [], .bool true),
      ("SlowestSimplification", [], .bool true),
      ("Blast", [], .bool true),
      ("SlowBlast", [], .bool true),
      ("SlowerBlast", [], .bool true),
      ("SlowestBlast", [], .bool true),
      ("AutoBlast", [], .bool true),
      ("AllProvers", [], .bool true),
      ("AllProversT", ["X"], .bool true),
      ("AllSMT", [], .bool true),
      ("AllSMTT", ["X"], .bool true),
      ("AllIsa", [], .bool true),
      ("AllIsaT", ["X"], .bool true),
      ("ExpandENABLED", [], .bool true),
      ("ExpandCdot", [], .bool true),
      ("AutoUSE", [], .bool true),
      ("Lambdify", [], .bool true),
      ("ENABLEDaxioms", [], .bool true),
      ("LevelComparison", [], .bool true),
      ("EnabledWrapper", ["Op"], .bool false),
      ("CdotWrapper", ["Op"], .bool false),
      ("Trivial", [], .bool true)] }]

#print "@@ 1692 mods0"
/-- The modules as written: `mods` is them without the `LOCAL INSTANCE`s of
those `dropped` names, which no definition of theirs uses. -/
def mods0 : List Module := [
  { name := "LamportMutex", extends_ := ["Naturals", "Sequences"], consts := ["N", "maxClock"], vars := ["clock", "req", "ack", "network", "crit"],
    arities := [], locals := [], declAt := [("N", 0), ("maxClock", 0), ("clock", 4), ("req", 4), ("ack", 4), ("network", 4), ("crit", 4)],
    instances := [],
    assumes := [.name "NType",
      .name "maxClockType"],
    defs := [
      ("NType", [], .op "\\in" [.name "N", .name "Nat"]),
      ("maxClockType", [], .op "\\in" [.name "maxClock", .name "Nat"]),
      ("Proc", [], .op ".." [.int 1, .name "N"]),
      ("Clock", [], .op
  "\\"
  [.name "Nat", .op "{}" [.int 0]]),
      ("ReqMessage", ["c"], .record
  [("type", .str "req"), ("clock", .name "c")]),
      ("AckMessage", [], .record
  [("type", .str "ack"), ("clock", .int 0)]),
      ("RelMessage", [], .record
  [("type", .str "rel"), ("clock", .int 0)]),
      ("Message", [], .op
  "\\cup"
  [.op
     "{}"
     [.name "AckMessage", .name "RelMessage"],
   .bind
     (.map)
     "c"
     (.name "Clock")
     (.op "ReqMessage" [.name "c"])]),
      ("TypeOK", [], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "\\in"
              [.name "clock",
               .op
                 "->"
                 [.name "Proc", .name "Clock"]],
            .op
              "\\in"
              [.name "req",
               .op
                 "->"
                 [.name "Proc",
                  .op
                    "->"
                    [.name "Proc", .name "Nat"]]]],
         .op
           "\\in"
           [.name "ack",
            .op
              "->"
              [.name "Proc",
               .op "SUBSET" [.name "Proc"]]]],
      .op
        "\\in"
        [.name "network",
         .op
           "->"
           [.name "Proc",
            .op
              "->"
              [.name "Proc",
               .op "Seq" [.name "Message"]]]]],
   .op
     "\\in"
     [.name "crit",
      .op "SUBSET" [.name "Proc"]]]),
      ("Init", [], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "="
              [.name "clock",
               .bind
                 (.fcn)
                 "p"
                 (.name "Proc")
                 (.int 1)],
            .op
              "="
              [.name "req",
               .bind
                 (.fcn)
                 "p"
                 (.name "Proc")
                 (.bind
                   (.fcn)
                   "q"
                   (.name "Proc")
                   (.int 0))]],
         .op
           "="
           [.name "ack",
            .bind
              (.fcn)
              "p"
              (.name "Proc")
              (.op "{}" [])]],
      .op
        "="
        [.name "network",
         .bind
           (.fcn)
           "p"
           (.name "Proc")
           (.bind
             (.fcn)
             "q"
             (.name "Proc")
             (.op "<<>>" []))]],
   .op "=" [.name "crit", .op "{}" []]]),
      ("beats", ["p", "q"], .op
  "\\/"
  [.op
     "\\/"
     [.op
        "="
        [.op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "q"],
         .int 0],
      .op
        "<"
        [.op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "p"],
         .op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "q"]]],
   .op
     "/\\"
     [.op
        "="
        [.op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "p"],
         .op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "q"]],
      .op "<" [.name "p", .name "q"]]]),
      ("Broadcast", ["s", "m"], .bind
  (.fcn)
  "r"
  (.name "Proc")
  (.op
    "IF"
    [.op "=" [.name "s", .name "r"],
     .op
       "app"
       [.op
          "app"
          [.name "network", .name "s"],
        .name "r"],
     .op
       "Append"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "s"],
           .name "r"],
        .name "m"]])),
      ("Request", ["p"], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "="
              [.op
                 "app"
                 [.op
                    "app"
                    [.name "req", .name "p"],
                  .name "p"],
               .int 0],
            .op
              "="
              [.op "'" [.name "req"],
               .except
                 (.name "req")
                 [([.name "p", .name "p"],
                   .op
                     "app"
                     [.name "clock", .name "p"])]]],
         .op
           "="
           [.op "'" [.name "network"],
            .except
              (.name "network")
              [([.name "p"],
                .op
                  "Broadcast"
                  [.name "p",
                   .op
                     "ReqMessage"
                     [.op
                        "app"
                        [.name "clock", .name "p"]]])]]],
      .op
        "="
        [.op "'" [.name "ack"],
         .except
           (.name "ack")
           [([.name "p"],
             .op "{}" [.name "p"])]]],
   .op
     "UNCHANGED"
     [.op
        "<<>>"
        [.name "clock", .name "crit"]]]),
      ("ReceiveRequest", ["p", "q"], .op
  "/\\"
  [.op
     "#"
     [.op
        "app"
        [.op
           "app"
           [.name "network", .name "q"],
         .name "p"],
      .op "<<>>" []],
   .letIn
     "m"
     []
     (.op
       "Head"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "q"],
           .name "p"]])
     (.letIn
       "c"
       []
       (.op "app" [.name "m", .str "clock"])
       (.op
         "/\\"
         [.op
            "/\\"
            [.op
               "/\\"
               [.op
                  "/\\"
                  [.op
                     "="
                     [.op
                        "app"
                        [.name "m", .str "type"],
                      .str "req"],
                   .op
                     "="
                     [.op "'" [.name "req"],
                      .except
                        (.name "req")
                        [([.name "p", .name "q"],
                          .name "c")]]],
                .op
                  "="
                  [.op "'" [.name "clock"],
                   .except
                     (.name "clock")
                     [([.name "p"],
                       .op
                         "IF"
                         [.op
                            ">"
                            [.name "c",
                             .op
                               "app"
                               [.name "clock", .name "p"]],
                          .op
                            "+"
                            [.name "c", .int 1],
                          .op
                            "+"
                            [.name "@", .int 1]])]]],
             .op
               "="
               [.op "'" [.name "network"],
                .except
                  (.name "network")
                  [([.name "q", .name "p"],
                    .op "Tail" [.name "@"]),
                   ([.name "p", .name "q"],
                    .op
                      "Append"
                      [.name "@", .name "AckMessage"])]]],
          .op
            "UNCHANGED"
            [.op
               "<<>>"
               [.name "ack", .name "crit"]]]))]),
      ("ReceiveAck", ["p", "q"], .op
  "/\\"
  [.op
     "#"
     [.op
        "app"
        [.op
           "app"
           [.name "network", .name "q"],
         .name "p"],
      .op "<<>>" []],
   .letIn
     "m"
     []
     (.op
       "Head"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "q"],
           .name "p"]])
     (.op
       "/\\"
       [.op
          "/\\"
          [.op
             "/\\"
             [.op
                "="
                [.op
                   "app"
                   [.name "m", .str "type"],
                 .str "ack"],
              .op
                "="
                [.op "'" [.name "ack"],
                 .except
                   (.name "ack")
                   [([.name "p"],
                     .op
                       "\\cup"
                       [.name "@",
                        .op "{}" [.name "q"]])]]],
           .op
             "="
             [.op "'" [.name "network"],
              .except
                (.name "network")
                [([.name "q", .name "p"],
                  .op "Tail" [.name "@"])]]],
        .op
          "UNCHANGED"
          [.op
             "<<>>"
             [.name "clock",
              .name "req",
              .name "crit"]]])]),
      ("Enter", ["p"], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "="
           [.op
              "app"
              [.name "ack", .name "p"],
            .name "Proc"],
         .bind
           (.all)
           "q"
           (.op
             "\\"
             [.name "Proc",
              .op "{}" [.name "p"]])
           (.op
             "beats"
             [.name "p", .name "q"])],
      .op
        "="
        [.op "'" [.name "crit"],
         .op
           "\\cup"
           [.name "crit",
            .op "{}" [.name "p"]]]],
   .op
     "UNCHANGED"
     [.op
        "<<>>"
        [.name "clock",
         .name "req",
         .name "ack",
         .name "network"]]]),
      ("Exit", ["p"], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "/\\"
              [.op
                 "\\in"
                 [.name "p", .name "crit"],
               .op
                 "="
                 [.op "'" [.name "crit"],
                  .op
                    "\\"
                    [.name "crit",
                     .op "{}" [.name "p"]]]],
            .op
              "="
              [.op "'" [.name "network"],
               .except
                 (.name "network")
                 [([.name "p"],
                   .op
                     "Broadcast"
                     [.name "p", .name "RelMessage"])]]],
         .op
           "="
           [.op "'" [.name "req"],
            .except
              (.name "req")
              [([.name "p", .name "p"],
                .int 0)]]],
      .op
        "="
        [.op "'" [.name "ack"],
         .except
           (.name "ack")
           [([.name "p"], .op "{}" [])]]],
   .op "UNCHANGED" [.name "clock"]]),
      ("ReceiveRelease", ["p", "q"], .op
  "/\\"
  [.op
     "#"
     [.op
        "app"
        [.op
           "app"
           [.name "network", .name "q"],
         .name "p"],
      .op "<<>>" []],
   .letIn
     "m"
     []
     (.op
       "Head"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "q"],
           .name "p"]])
     (.op
       "/\\"
       [.op
          "/\\"
          [.op
             "/\\"
             [.op
                "="
                [.op
                   "app"
                   [.name "m", .str "type"],
                 .str "rel"],
              .op
                "="
                [.op "'" [.name "req"],
                 .except
                   (.name "req")
                   [([.name "p", .name "q"],
                     .int 0)]]],
           .op
             "="
             [.op "'" [.name "network"],
              .except
                (.name "network")
                [([.name "q", .name "p"],
                  .op "Tail" [.name "@"])]]],
        .op
          "UNCHANGED"
          [.op
             "<<>>"
             [.name "clock",
              .name "ack",
              .name "crit"]]])]),
      ("Next", [], .op
  "\\/"
  [.bind
     (.ex)
     "p"
     (.name "Proc")
     (.op
       "\\/"
       [.op
          "\\/"
          [.op "Request" [.name "p"],
           .op "Enter" [.name "p"]],
        .op "Exit" [.name "p"]]),
   .bind
     (.ex)
     "p"
     (.name "Proc")
     (.bind
       (.ex)
       "q"
       (.op
         "\\"
         [.name "Proc", .op "{}" [.name "p"]])
       (.op
         "\\/"
         [.op
            "\\/"
            [.op
               "ReceiveRequest"
               [.name "p", .name "q"],
             .op
               "ReceiveAck"
               [.name "p", .name "q"]],
          .op
            "ReceiveRelease"
            [.name "p", .name "q"]]))]),
      ("vars", [], .op
  "<<>>"
  [.name "req",
   .name "network",
   .name "clock",
   .name "ack",
   .name "crit"]),
      ("Spec", [], .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op
        "[A]_"
        [.name "Next", .name "vars"]]]),
      ("ClockConstraint", [], .bind
  (.all)
  "p"
  (.name "Proc")
  (.op
    "<="
    [.op "app" [.name "clock", .name "p"],
     .name "maxClock"])),
      ("BoundedNetwork", [], .bind
  (.all)
  "p"
  (.name "Proc")
  (.bind
    (.all)
    "q"
    (.name "Proc")
    (.op
      "<="
      [.op
         "Len"
         [.op
            "app"
            [.op
               "app"
               [.name "network", .name "p"],
             .name "q"]],
       .int 3]))),
      ("Mutex", [], .bind
  (.all)
  "p"
  (.name "crit")
  (.bind
    (.all)
    "q"
    (.name "crit")
    (.op "=" [.name "p", .name "q"])))] },
  { name := "SequenceTheorems", extends_ := ["Sequences", "Functions"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [{ name := "", params := [], module := "NaturalsInduction", substs := [], isLocal := true, after := 0 },
      { name := "", params := [], module := "TLAPS", substs := [], isLocal := true, after := 0 }],
    assumes := [],
    defs := [
      ("SeqDef", [], .bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "="
    [.op "Seq" [.name "S"],
     .op
       "UNION"
       [.bind
          (.map)
          "n"
          (.name "Nat")
          (.op
            "->"
            [.op ".." [.int 1, .name "n"],
             .name "S"])]])),
      ("ConcatSimplifications", [], .op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.bind
              (.all)
              "S"
              (.name "$any")
              (.bind
                (.all)
                "s"
                (.op "Seq" [.name "S"])
                (.bind
                  (.all)
                  "t"
                  (.op "Seq" [.name "S"])
                  (.op
                    "=>"
                    [.op
                       "="
                       [.op
                          "\\o"
                          [.name "s", .name "t"],
                        .name "s"],
                     .op
                       "="
                       [.name "t", .op "<<>>" []]]))),
            .bind
              (.all)
              "S"
              (.name "$any")
              (.bind
                (.all)
                "s"
                (.op "Seq" [.name "S"])
                (.bind
                  (.all)
                  "t"
                  (.op "Seq" [.name "S"])
                  (.op
                    "=>"
                    [.op
                       "="
                       [.op
                          "\\o"
                          [.name "s", .name "t"],
                        .name "t"],
                     .op
                       "="
                       [.name "s", .op "<<>>" []]])))],
         .bind
           (.all)
           "S"
           (.name "$any")
           (.bind
             (.all)
             "s"
             (.op "Seq" [.name "S"])
             (.bind
               (.all)
               "t"
               (.op "Seq" [.name "S"])
               (.op
                 "=>"
                 [.op
                    "="
                    [.op
                       "\\o"
                       [.name "s", .name "t"],
                     .op "<<>>" []],
                  .op
                    "/\\"
                    [.op
                       "="
                       [.name "s", .op "<<>>" []],
                     .op
                       "="
                       [.name "t", .op "<<>>" []]]])))],
      .bind
        (.all)
        "S"
        (.name "$any")
        (.bind
          (.all)
          "s"
          (.op "Seq" [.name "S"])
          (.bind
            (.all)
            "t"
            (.op "Seq" [.name "S"])
            (.bind
              (.all)
              "v"
              (.op "Seq" [.name "S"])
              (.op
                "=>"
                [.op
                   "="
                   [.op
                      "\\o"
                      [.name "s", .name "t"],
                    .op
                      "\\o"
                      [.name "s", .name "v"]],
                 .op
                   "="
                   [.name "t", .name "v"]]))))],
   .bind
     (.all)
     "S"
     (.name "$any")
     (.bind
       (.all)
       "s"
       (.op "Seq" [.name "S"])
       (.bind
         (.all)
         "t"
         (.op "Seq" [.name "S"])
         (.bind
           (.all)
           "v"
           (.op "Seq" [.name "S"])
           (.op
             "=>"
             [.op
                "="
                [.op
                   "\\o"
                   [.name "s", .name "v"],
                 .op
                   "\\o"
                   [.name "t", .name "v"]],
              .op
                "="
                [.name "s", .name "t"]]))))]),
      ("EmptySingletonIsInjective", [], .op
  "/\\"
  [.op "IsInjective" [.op "<<>>" []],
   .bind
     (.all)
     "e"
     (.name "$any")
     (.op
       "IsInjective"
       [.op "<<>>" [.name "e"]])])] },
  { name := "Functions", extends_ := ["Integers", "Folds"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("Restrict", ["f", "S"], .bind
  (.fcn)
  "x"
  (.name "S")
  (.op "app" [.name "f", .name "x"])),
      ("RestrictDomain", ["f", "Test"], .op
  "Restrict"
  [.name "f",
   .bind
     (.filter)
     "x"
     (.op "DOMAIN" [.name "f"])
     (.op "Test" [.name "x"])]),
      ("RestrictValues", ["f", "Test"], .letIn
  "S"
  []
  (.bind
    (.filter)
    "x"
    (.op "DOMAIN" [.name "f"])
    (.op
      "Test"
      [.op "app" [.name "f", .name "x"]]))
  (.op "Restrict" [.name "f", .name "S"])),
      ("IsRestriction", ["narrow", "wide"], .op
  "/\\"
  [.op
     "\\subseteq"
     [.op "DOMAIN" [.name "narrow"],
      .op "DOMAIN" [.name "wide"]],
   .bind
     (.all)
     "x"
     (.op
       "\\cap"
       [.op "DOMAIN" [.name "narrow"],
        .op "DOMAIN" [.name "wide"]])
     (.op
       "="
       [.op "app" [.name "narrow", .name "x"],
        .op "app" [.name "wide", .name "x"]])]),
      ("Range", ["f"], .bind
  (.map)
  "x"
  (.op "DOMAIN" [.name "f"])
  (.op "app" [.name "f", .name "x"])),
      ("Pointwise", ["f", "g", "T"], .bind
  (.fcn)
  "e"
  (.op "DOMAIN" [.name "f"])
  (.op
    "T"
    [.op "app" [.name "f", .name "e"],
     .op "app" [.name "g", .name "e"]])),
      ("Inverse", ["f", "S", "T"], .bind
  (.fcn)
  "t"
  (.name "T")
  (.bind
    (.choose)
    "s"
    (.name "S")
    (.op
      "=>"
      [.op
         "\\in"
         [.name "t", .op "Range" [.name "f"]],
       .op
         "="
         [.op "app" [.name "f", .name "s"],
          .name "t"]]))),
      ("AntiFunction", ["f"], .op
  "Inverse"
  [.name "f",
   .op "DOMAIN" [.name "f"],
   .op "Range" [.name "f"]]),
      ("IsInjective", ["f"], .bind
  (.all)
  "a"
  (.op "DOMAIN" [.name "f"])
  (.bind
    (.all)
    "b"
    (.op "DOMAIN" [.name "f"])
    (.op
      "=>"
      [.op
         "="
         [.op "app" [.name "f", .name "a"],
          .op "app" [.name "f", .name "b"]],
       .op "=" [.name "a", .name "b"]]))),
      ("Injection", ["S", "T"], .bind
  (.filter)
  "M"
  (.op "->" [.name "S", .name "T"])
  (.op "IsInjective" [.name "M"])),
      ("Surjection", ["S", "T"], .bind
  (.filter)
  "M"
  (.op "->" [.name "S", .name "T"])
  (.bind
    (.all)
    "t"
    (.name "T")
    (.bind
      (.ex)
      "s"
      (.name "S")
      (.op
        "="
        [.op "app" [.name "M", .name "s"],
         .name "t"])))),
      ("Bijection", ["S", "T"], .op
  "\\cap"
  [.op "Injection" [.name "S", .name "T"],
   .op "Surjection" [.name "S", .name "T"]]),
      ("ExistsInjection", ["S", "T"], .op
  "#"
  [.op "Injection" [.name "S", .name "T"],
   .op "{}" []]),
      ("ExistsSurjection", ["S", "T"], .op
  "#"
  [.op "Surjection" [.name "S", .name "T"],
   .op "{}" []]),
      ("ExistsBijection", ["S", "T"], .op
  "#"
  [.op "Bijection" [.name "S", .name "T"],
   .op "{}" []]),
      ("FoldFunctionOnSet", ["op", "base", "fun", "indices"], .op
  "MapThenFoldSet"
  [.name "op",
   .name "base",
   .lambda
     ["i"]
     (.op "app" [.name "fun", .name "i"]),
   .lambda
     ["s"]
     (.bind
       (.choose)
       "x"
       (.name "s")
       (.bool true)),
   .name "indices"]),
      ("FoldFunction", ["op", "base", "fun"], .op
  "FoldFunctionOnSet"
  [.name "op",
   .name "base",
   .name "fun",
   .op "DOMAIN" [.name "fun"]]),
      ("SumFunctionOnSet", ["fun", "indices"], .op
  "FoldFunctionOnSet"
  [.lambda
     ["$a", "$b"]
     (.op "+" [.name "$a", .name "$b"]),
   .int 0,
   .name "fun",
   .name "indices"]),
      ("SumFunction", ["fun"], .op
  "SumFunctionOnSet"
  [.name "fun", .op "DOMAIN" [.name "fun"]])] },
  { name := "Folds", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("MapThenFoldSet", ["op", "base", "f", "choose", "S"], .letIn
  "iter"
  []
  (.bind
    (.recfcn)
    "s"
    (.op "SUBSET" [.name "S"])
    (.letIn
      "iter"
      []
      (.name "$self")
      (.op
        "IF"
        [.op "=" [.name "s", .op "{}" []],
         .name "base",
         .letIn
           "x"
           []
           (.op "choose" [.name "s"])
           (.op
             "op"
             [.op "f" [.name "x"],
              .op
                "app"
                [.name "iter",
                 .op
                   "\\"
                   [.name "s",
                    .op "{}" [.name "x"]]]])])))
  (.op "app" [.name "iter", .name "S"]))] },
  { name := "NaturalsInduction", extends_ := ["Integers"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("NatInductiveDefHypothesis", ["f", "f0", "Def"], .op
  "="
  [.name "f",
   .bind
     (.choose)
     "g"
     (.name "$any")
     (.op
       "="
       [.name "g",
        .bind
          (.fcn)
          "i"
          (.name "Nat")
          (.op
            "IF"
            [.op "=" [.name "i", .int 0],
             .name "f0",
             .op
               "Def"
               [.op
                  "app"
                  [.name "g",
                   .op
                     "-"
                     [.name "i", .int 1]],
                .name "i"]])])]),
      ("NatInductiveDefConclusion", ["f", "f0", "Def"], .op
  "="
  [.name "f",
   .bind
     (.fcn)
     "i"
     (.name "Nat")
     (.op
       "IF"
       [.op "=" [.name "i", .int 0],
        .name "f0",
        .op
          "Def"
          [.op
             "app"
             [.name "f",
              .op "-" [.name "i", .int 1]],
           .name "i"]])]),
      ("FiniteNatInductiveDefHypothesis", ["f", "c", "Def", "m", "n"], .op
  "="
  [.name "f",
   .bind
     (.choose)
     "g"
     (.name "$any")
     (.op
       "="
       [.name "g",
        .bind
          (.fcn)
          "i"
          (.op ".." [.name "m", .name "n"])
          (.op
            "IF"
            [.op "=" [.name "i", .name "m"],
             .name "c",
             .op
               "Def"
               [.op
                  "app"
                  [.name "g",
                   .op
                     "-"
                     [.name "i", .int 1]],
                .name "i"]])])]),
      ("FiniteNatInductiveDefConclusion", ["f", "c", "Def", "m", "n"], .op
  "="
  [.name "f",
   .bind
     (.fcn)
     "i"
     (.op ".." [.name "m", .name "n"])
     (.op
       "IF"
       [.op "=" [.name "i", .name "m"],
        .name "c",
        .op
          "Def"
          [.op
             "app"
             [.name "f",
              .op "-" [.name "i", .int 1]],
           .name "i"]])])] },
  { name := "TLAPS", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("SimpleArithmetic", [], .bool true),
      ("SMT", [], .bool true),
      ("SMTT", ["X"], .bool true),
      ("CVC3", [], .bool true),
      ("CVC3T", ["X"], .bool true),
      ("CVC4", [], .bool true),
      ("CVC4T", ["X"], .bool true),
      ("Yices", [], .bool true),
      ("YicesT", ["X"], .bool true),
      ("veriT", [], .bool true),
      ("veriTT", ["X"], .bool true),
      ("Zipper", [], .bool true),
      ("ZipperT", ["X"], .bool true),
      ("Z3", [], .bool true),
      ("Z3T", ["X"], .bool true),
      ("Spass", [], .bool true),
      ("SpassT", ["X"], .bool true),
      ("LS4", [], .bool true),
      ("LS4T", ["X"], .bool true),
      ("PTL", [], .bool true),
      ("Zenon", [], .bool true),
      ("ZenonT", ["X"], .bool true),
      ("Isa", [], .bool true),
      ("IsaT", ["X"], .bool true),
      ("IsaM", ["X"], .bool true),
      ("IsaMT", ["X", "Y"], .bool true),
      ("IsaWithSetExtensionality", [], .bool true),
      ("SetExtensionality", [], .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.bind
         (.all)
         "x"
         (.name "$any")
         (.op
           "<=>"
           [.op "\\in" [.name "x", .name "S"],
            .op
              "\\in"
              [.name "x", .name "T"]]),
       .op "=" [.name "S", .name "T"]]))),
      ("NoSetContainsEverything", [], .bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.ex)
    "x"
    (.name "$any")
    (.op "\\notin" [.name "x", .name "S"]))),
      ("SlowZenon", [], .bool true),
      ("SlowerZenon", [], .bool true),
      ("VerySlowZenon", [], .bool true),
      ("SlowestZenon", [], .bool true),
      ("Auto", [], .bool true),
      ("SlowAuto", [], .bool true),
      ("SlowerAuto", [], .bool true),
      ("SlowestAuto", [], .bool true),
      ("Force", [], .bool true),
      ("SlowForce", [], .bool true),
      ("SlowerForce", [], .bool true),
      ("SlowestForce", [], .bool true),
      ("SimplifyAndSolve", [], .bool true),
      ("SlowSimplifyAndSolve", [], .bool true),
      ("SlowerSimplifyAndSolve", [], .bool true),
      ("SlowestSimplifyAndSolve", [], .bool true),
      ("Simplification", [], .bool true),
      ("SlowSimplification", [], .bool true),
      ("SlowerSimplification", [], .bool true),
      ("SlowestSimplification", [], .bool true),
      ("Blast", [], .bool true),
      ("SlowBlast", [], .bool true),
      ("SlowerBlast", [], .bool true),
      ("SlowestBlast", [], .bool true),
      ("AutoBlast", [], .bool true),
      ("AllProvers", [], .bool true),
      ("AllProversT", ["X"], .bool true),
      ("AllSMT", [], .bool true),
      ("AllSMTT", ["X"], .bool true),
      ("AllIsa", [], .bool true),
      ("AllIsaT", ["X"], .bool true),
      ("ExpandENABLED", [], .bool true),
      ("ExpandCdot", [], .bool true),
      ("AutoUSE", [], .bool true),
      ("Lambdify", [], .bool true),
      ("ENABLEDaxioms", [], .bool true),
      ("LevelComparison", [], .bool true),
      ("EnabledWrapper", ["Op"], .bool false),
      ("CdotWrapper", ["Op"], .bool false),
      ("Trivial", [], .bool true)] }]

#print "@@ 2868 dropped"
def dropped : List _root_.String := ["SequenceTheorems"]

#print "@@ 2870 mods_eq"
theorem mods_eq : mods0.map (Spec.Model.prune dropped) = mods := by rfl

#print "@@ 2872 prunable"
theorem prunable : Spec.Model.prunes? mods0 dropped (mods.length + 1) m = true := by decide +kernel

#print "@@ 2874 cnames"
/-- The constants, of the module and those it extends. -/
def cnames : List _root_.String := ["N", "maxClock"]

#print "@@ 2877 onames"
/-- The operator constants, of the module and those it extends. -/
def onames : List _root_.String := []

#print "@@ 2880 κ"
/-- The constants, each `c`'s value or operator of values. -/
noncomputable def κ {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.constsScope cnames onames c

#print "@@ 2884 sem"
/-- What `e` means in the module as written. -/
noncomputable def sem {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Exp U :=
  M.modSem mods0 (mods.length + 1) m (κ M c) e

#print "@@ 2888 D"
/-- The definitions of the module and of those it extends, in order. -/
def D : List (_root_.String × List _root_.String × Expr) := flatPlain mods (mods.length + 1) m

#print "@@ 2891 ok"
/-- Each expression: a plain module means each as its definitions do. -/
def ok (e : Expr) : Bool := true

#print "@@ 2894 S"
/-- The scope they make. -/
noncomputable def S {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.scopeOf (κ M c ++ M.preludeScope) D

#print "@@ 2898 D_later_129"
/-- Each definition uses only what is defined before it, and no name twice:
checked once, as each lemma below needs both. -/
theorem D_later_129 : laterUses? (D.drop 129) = true := by decide +kernel
#print "@@ 2901 D_later_128"
theorem D_later_128 : laterUses? (D.drop 128) = true := laterUses?_at (by decide +kernel) D_later_129
#print "@@ 2902 D_later_127"
theorem D_later_127 : laterUses? (D.drop 127) = true := laterUses?_at (by decide +kernel) D_later_128
#print "@@ 2903 D_later_126"
theorem D_later_126 : laterUses? (D.drop 126) = true := laterUses?_at (by decide +kernel) D_later_127
#print "@@ 2904 D_later_125"
theorem D_later_125 : laterUses? (D.drop 125) = true := laterUses?_at (by decide +kernel) D_later_126
#print "@@ 2905 D_later_124"
theorem D_later_124 : laterUses? (D.drop 124) = true := laterUses?_at (by decide +kernel) D_later_125
#print "@@ 2906 D_later_123"
theorem D_later_123 : laterUses? (D.drop 123) = true := laterUses?_at (by decide +kernel) D_later_124
#print "@@ 2907 D_later_122"
theorem D_later_122 : laterUses? (D.drop 122) = true := laterUses?_at (by decide +kernel) D_later_123
#print "@@ 2908 D_later_121"
theorem D_later_121 : laterUses? (D.drop 121) = true := laterUses?_at (by decide +kernel) D_later_122
#print "@@ 2909 D_later_120"
theorem D_later_120 : laterUses? (D.drop 120) = true := laterUses?_at (by decide +kernel) D_later_121
#print "@@ 2910 D_later_119"
theorem D_later_119 : laterUses? (D.drop 119) = true := laterUses?_at (by decide +kernel) D_later_120
#print "@@ 2911 D_later_118"
theorem D_later_118 : laterUses? (D.drop 118) = true := laterUses?_at (by decide +kernel) D_later_119
#print "@@ 2912 D_later_117"
theorem D_later_117 : laterUses? (D.drop 117) = true := laterUses?_at (by decide +kernel) D_later_118
#print "@@ 2913 D_later_116"
theorem D_later_116 : laterUses? (D.drop 116) = true := laterUses?_at (by decide +kernel) D_later_117
#print "@@ 2914 D_later_115"
theorem D_later_115 : laterUses? (D.drop 115) = true := laterUses?_at (by decide +kernel) D_later_116
#print "@@ 2915 D_later_114"
theorem D_later_114 : laterUses? (D.drop 114) = true := laterUses?_at (by decide +kernel) D_later_115
#print "@@ 2916 D_later_113"
theorem D_later_113 : laterUses? (D.drop 113) = true := laterUses?_at (by decide +kernel) D_later_114
#print "@@ 2917 D_later_112"
theorem D_later_112 : laterUses? (D.drop 112) = true := laterUses?_at (by decide +kernel) D_later_113
#print "@@ 2918 D_later_111"
theorem D_later_111 : laterUses? (D.drop 111) = true := laterUses?_at (by decide +kernel) D_later_112
#print "@@ 2919 D_later_110"
theorem D_later_110 : laterUses? (D.drop 110) = true := laterUses?_at (by decide +kernel) D_later_111
#print "@@ 2920 D_later_109"
theorem D_later_109 : laterUses? (D.drop 109) = true := laterUses?_at (by decide +kernel) D_later_110
#print "@@ 2921 D_later_108"
theorem D_later_108 : laterUses? (D.drop 108) = true := laterUses?_at (by decide +kernel) D_later_109
#print "@@ 2922 D_later_107"
theorem D_later_107 : laterUses? (D.drop 107) = true := laterUses?_at (by decide +kernel) D_later_108
#print "@@ 2923 D_later_106"
theorem D_later_106 : laterUses? (D.drop 106) = true := laterUses?_at (by decide +kernel) D_later_107
#print "@@ 2924 D_later_105"
theorem D_later_105 : laterUses? (D.drop 105) = true := laterUses?_at (by decide +kernel) D_later_106
#print "@@ 2925 D_later_104"
theorem D_later_104 : laterUses? (D.drop 104) = true := laterUses?_at (by decide +kernel) D_later_105
#print "@@ 2926 D_later_103"
theorem D_later_103 : laterUses? (D.drop 103) = true := laterUses?_at (by decide +kernel) D_later_104
#print "@@ 2927 D_later_102"
theorem D_later_102 : laterUses? (D.drop 102) = true := laterUses?_at (by decide +kernel) D_later_103
#print "@@ 2928 D_later_101"
theorem D_later_101 : laterUses? (D.drop 101) = true := laterUses?_at (by decide +kernel) D_later_102
#print "@@ 2929 D_later_100"
theorem D_later_100 : laterUses? (D.drop 100) = true := laterUses?_at (by decide +kernel) D_later_101
#print "@@ 2930 D_later_99"
theorem D_later_99 : laterUses? (D.drop 99) = true := laterUses?_at (by decide +kernel) D_later_100
#print "@@ 2931 D_later_98"
theorem D_later_98 : laterUses? (D.drop 98) = true := laterUses?_at (by decide +kernel) D_later_99
#print "@@ 2932 D_later_97"
theorem D_later_97 : laterUses? (D.drop 97) = true := laterUses?_at (by decide +kernel) D_later_98
#print "@@ 2933 D_later_96"
theorem D_later_96 : laterUses? (D.drop 96) = true := laterUses?_at (by decide +kernel) D_later_97
#print "@@ 2934 D_later_95"
theorem D_later_95 : laterUses? (D.drop 95) = true := laterUses?_at (by decide +kernel) D_later_96
#print "@@ 2935 D_later_94"
theorem D_later_94 : laterUses? (D.drop 94) = true := laterUses?_at (by decide +kernel) D_later_95
#print "@@ 2936 D_later_93"
theorem D_later_93 : laterUses? (D.drop 93) = true := laterUses?_at (by decide +kernel) D_later_94
#print "@@ 2937 D_later_92"
theorem D_later_92 : laterUses? (D.drop 92) = true := laterUses?_at (by decide +kernel) D_later_93
#print "@@ 2938 D_later_91"
theorem D_later_91 : laterUses? (D.drop 91) = true := laterUses?_at (by decide +kernel) D_later_92
#print "@@ 2939 D_later_90"
theorem D_later_90 : laterUses? (D.drop 90) = true := laterUses?_at (by decide +kernel) D_later_91
#print "@@ 2940 D_later_89"
theorem D_later_89 : laterUses? (D.drop 89) = true := laterUses?_at (by decide +kernel) D_later_90
#print "@@ 2941 D_later_88"
theorem D_later_88 : laterUses? (D.drop 88) = true := laterUses?_at (by decide +kernel) D_later_89
#print "@@ 2942 D_later_87"
theorem D_later_87 : laterUses? (D.drop 87) = true := laterUses?_at (by decide +kernel) D_later_88
#print "@@ 2943 D_later_86"
theorem D_later_86 : laterUses? (D.drop 86) = true := laterUses?_at (by decide +kernel) D_later_87
#print "@@ 2944 D_later_85"
theorem D_later_85 : laterUses? (D.drop 85) = true := laterUses?_at (by decide +kernel) D_later_86
#print "@@ 2945 D_later_84"
theorem D_later_84 : laterUses? (D.drop 84) = true := laterUses?_at (by decide +kernel) D_later_85
#print "@@ 2946 D_later_83"
theorem D_later_83 : laterUses? (D.drop 83) = true := laterUses?_at (by decide +kernel) D_later_84
#print "@@ 2947 D_later_82"
theorem D_later_82 : laterUses? (D.drop 82) = true := laterUses?_at (by decide +kernel) D_later_83
#print "@@ 2948 D_later_81"
theorem D_later_81 : laterUses? (D.drop 81) = true := laterUses?_at (by decide +kernel) D_later_82
#print "@@ 2949 D_later_80"
theorem D_later_80 : laterUses? (D.drop 80) = true := laterUses?_at (by decide +kernel) D_later_81
#print "@@ 2950 D_later_79"
theorem D_later_79 : laterUses? (D.drop 79) = true := laterUses?_at (by decide +kernel) D_later_80
#print "@@ 2951 D_later_78"
theorem D_later_78 : laterUses? (D.drop 78) = true := laterUses?_at (by decide +kernel) D_later_79
#print "@@ 2952 D_later_77"
theorem D_later_77 : laterUses? (D.drop 77) = true := laterUses?_at (by decide +kernel) D_later_78
#print "@@ 2953 D_later_76"
theorem D_later_76 : laterUses? (D.drop 76) = true := laterUses?_at (by decide +kernel) D_later_77
#print "@@ 2954 D_later_75"
theorem D_later_75 : laterUses? (D.drop 75) = true := laterUses?_at (by decide +kernel) D_later_76
#print "@@ 2955 D_later_74"
theorem D_later_74 : laterUses? (D.drop 74) = true := laterUses?_at (by decide +kernel) D_later_75
#print "@@ 2956 D_later_73"
theorem D_later_73 : laterUses? (D.drop 73) = true := laterUses?_at (by decide +kernel) D_later_74
#print "@@ 2957 D_later_72"
theorem D_later_72 : laterUses? (D.drop 72) = true := laterUses?_at (by decide +kernel) D_later_73
#print "@@ 2958 D_later_71"
theorem D_later_71 : laterUses? (D.drop 71) = true := laterUses?_at (by decide +kernel) D_later_72
#print "@@ 2959 D_later_70"
theorem D_later_70 : laterUses? (D.drop 70) = true := laterUses?_at (by decide +kernel) D_later_71
#print "@@ 2960 D_later_69"
theorem D_later_69 : laterUses? (D.drop 69) = true := laterUses?_at (by decide +kernel) D_later_70
#print "@@ 2961 D_later_68"
theorem D_later_68 : laterUses? (D.drop 68) = true := laterUses?_at (by decide +kernel) D_later_69
#print "@@ 2962 D_later_67"
theorem D_later_67 : laterUses? (D.drop 67) = true := laterUses?_at (by decide +kernel) D_later_68
#print "@@ 2963 D_later_66"
theorem D_later_66 : laterUses? (D.drop 66) = true := laterUses?_at (by decide +kernel) D_later_67
#print "@@ 2964 D_later_65"
theorem D_later_65 : laterUses? (D.drop 65) = true := laterUses?_at (by decide +kernel) D_later_66
#print "@@ 2965 D_later_64"
theorem D_later_64 : laterUses? (D.drop 64) = true := laterUses?_at (by decide +kernel) D_later_65
#print "@@ 2966 D_later_63"
theorem D_later_63 : laterUses? (D.drop 63) = true := laterUses?_at (by decide +kernel) D_later_64
#print "@@ 2967 D_later_62"
theorem D_later_62 : laterUses? (D.drop 62) = true := laterUses?_at (by decide +kernel) D_later_63
#print "@@ 2968 D_later_61"
theorem D_later_61 : laterUses? (D.drop 61) = true := laterUses?_at (by decide +kernel) D_later_62
#print "@@ 2969 D_later_60"
theorem D_later_60 : laterUses? (D.drop 60) = true := laterUses?_at (by decide +kernel) D_later_61
#print "@@ 2970 D_later_59"
theorem D_later_59 : laterUses? (D.drop 59) = true := laterUses?_at (by decide +kernel) D_later_60
#print "@@ 2971 D_later_58"
theorem D_later_58 : laterUses? (D.drop 58) = true := laterUses?_at (by decide +kernel) D_later_59
#print "@@ 2972 D_later_57"
theorem D_later_57 : laterUses? (D.drop 57) = true := laterUses?_at (by decide +kernel) D_later_58
#print "@@ 2973 D_later_56"
theorem D_later_56 : laterUses? (D.drop 56) = true := laterUses?_at (by decide +kernel) D_later_57
#print "@@ 2974 D_later_55"
theorem D_later_55 : laterUses? (D.drop 55) = true := laterUses?_at (by decide +kernel) D_later_56
#print "@@ 2975 D_later_54"
theorem D_later_54 : laterUses? (D.drop 54) = true := laterUses?_at (by decide +kernel) D_later_55
#print "@@ 2976 D_later_53"
theorem D_later_53 : laterUses? (D.drop 53) = true := laterUses?_at (by decide +kernel) D_later_54
#print "@@ 2977 D_later_52"
theorem D_later_52 : laterUses? (D.drop 52) = true := laterUses?_at (by decide +kernel) D_later_53
#print "@@ 2978 D_later_51"
theorem D_later_51 : laterUses? (D.drop 51) = true := laterUses?_at (by decide +kernel) D_later_52
#print "@@ 2979 D_later_50"
theorem D_later_50 : laterUses? (D.drop 50) = true := laterUses?_at (by decide +kernel) D_later_51
#print "@@ 2980 D_later_49"
theorem D_later_49 : laterUses? (D.drop 49) = true := laterUses?_at (by decide +kernel) D_later_50
#print "@@ 2981 D_later_48"
theorem D_later_48 : laterUses? (D.drop 48) = true := laterUses?_at (by decide +kernel) D_later_49
#print "@@ 2982 D_later_47"
theorem D_later_47 : laterUses? (D.drop 47) = true := laterUses?_at (by decide +kernel) D_later_48
#print "@@ 2983 D_later_46"
theorem D_later_46 : laterUses? (D.drop 46) = true := laterUses?_at (by decide +kernel) D_later_47
#print "@@ 2984 D_later_45"
theorem D_later_45 : laterUses? (D.drop 45) = true := laterUses?_at (by decide +kernel) D_later_46
#print "@@ 2985 D_later_44"
theorem D_later_44 : laterUses? (D.drop 44) = true := laterUses?_at (by decide +kernel) D_later_45
#print "@@ 2986 D_later_43"
theorem D_later_43 : laterUses? (D.drop 43) = true := laterUses?_at (by decide +kernel) D_later_44
#print "@@ 2987 D_later_42"
theorem D_later_42 : laterUses? (D.drop 42) = true := laterUses?_at (by decide +kernel) D_later_43
#print "@@ 2988 D_later_41"
theorem D_later_41 : laterUses? (D.drop 41) = true := laterUses?_at (by decide +kernel) D_later_42
#print "@@ 2989 D_later_40"
theorem D_later_40 : laterUses? (D.drop 40) = true := laterUses?_at (by decide +kernel) D_later_41
#print "@@ 2990 D_later_39"
theorem D_later_39 : laterUses? (D.drop 39) = true := laterUses?_at (by decide +kernel) D_later_40
#print "@@ 2991 D_later_38"
theorem D_later_38 : laterUses? (D.drop 38) = true := laterUses?_at (by decide +kernel) D_later_39
#print "@@ 2992 D_later_37"
theorem D_later_37 : laterUses? (D.drop 37) = true := laterUses?_at (by decide +kernel) D_later_38
#print "@@ 2993 D_later_36"
theorem D_later_36 : laterUses? (D.drop 36) = true := laterUses?_at (by decide +kernel) D_later_37
#print "@@ 2994 D_later_35"
theorem D_later_35 : laterUses? (D.drop 35) = true := laterUses?_at (by decide +kernel) D_later_36
#print "@@ 2995 D_later_34"
theorem D_later_34 : laterUses? (D.drop 34) = true := laterUses?_at (by decide +kernel) D_later_35
#print "@@ 2996 D_later_33"
theorem D_later_33 : laterUses? (D.drop 33) = true := laterUses?_at (by decide +kernel) D_later_34
#print "@@ 2997 D_later_32"
theorem D_later_32 : laterUses? (D.drop 32) = true := laterUses?_at (by decide +kernel) D_later_33
#print "@@ 2998 D_later_31"
theorem D_later_31 : laterUses? (D.drop 31) = true := laterUses?_at (by decide +kernel) D_later_32
#print "@@ 2999 D_later_30"
theorem D_later_30 : laterUses? (D.drop 30) = true := laterUses?_at (by decide +kernel) D_later_31
#print "@@ 3000 D_later_29"
theorem D_later_29 : laterUses? (D.drop 29) = true := laterUses?_at (by decide +kernel) D_later_30
#print "@@ 3001 D_later_28"
theorem D_later_28 : laterUses? (D.drop 28) = true := laterUses?_at (by decide +kernel) D_later_29
#print "@@ 3002 D_later_27"
theorem D_later_27 : laterUses? (D.drop 27) = true := laterUses?_at (by decide +kernel) D_later_28
#print "@@ 3003 D_later_26"
theorem D_later_26 : laterUses? (D.drop 26) = true := laterUses?_at (by decide +kernel) D_later_27
#print "@@ 3004 D_later_25"
theorem D_later_25 : laterUses? (D.drop 25) = true := laterUses?_at (by decide +kernel) D_later_26
#print "@@ 3005 D_later_24"
theorem D_later_24 : laterUses? (D.drop 24) = true := laterUses?_at (by decide +kernel) D_later_25
#print "@@ 3006 D_later_23"
theorem D_later_23 : laterUses? (D.drop 23) = true := laterUses?_at (by decide +kernel) D_later_24
#print "@@ 3007 D_later_22"
theorem D_later_22 : laterUses? (D.drop 22) = true := laterUses?_at (by decide +kernel) D_later_23
#print "@@ 3008 D_later_21"
theorem D_later_21 : laterUses? (D.drop 21) = true := laterUses?_at (by decide +kernel) D_later_22
#print "@@ 3009 D_later_20"
theorem D_later_20 : laterUses? (D.drop 20) = true := laterUses?_at (by decide +kernel) D_later_21
#print "@@ 3010 D_later_19"
theorem D_later_19 : laterUses? (D.drop 19) = true := laterUses?_at (by decide +kernel) D_later_20
#print "@@ 3011 D_later_18"
theorem D_later_18 : laterUses? (D.drop 18) = true := laterUses?_at (by decide +kernel) D_later_19
#print "@@ 3012 D_later_17"
theorem D_later_17 : laterUses? (D.drop 17) = true := laterUses?_at (by decide +kernel) D_later_18
#print "@@ 3013 D_later_16"
theorem D_later_16 : laterUses? (D.drop 16) = true := laterUses?_at (by decide +kernel) D_later_17
#print "@@ 3014 D_later_15"
theorem D_later_15 : laterUses? (D.drop 15) = true := laterUses?_at (by decide +kernel) D_later_16
#print "@@ 3015 D_later_14"
theorem D_later_14 : laterUses? (D.drop 14) = true := laterUses?_at (by decide +kernel) D_later_15
#print "@@ 3016 D_later_13"
theorem D_later_13 : laterUses? (D.drop 13) = true := laterUses?_at (by decide +kernel) D_later_14
#print "@@ 3017 D_later_12"
theorem D_later_12 : laterUses? (D.drop 12) = true := laterUses?_at (by decide +kernel) D_later_13
#print "@@ 3018 D_later_11"
theorem D_later_11 : laterUses? (D.drop 11) = true := laterUses?_at (by decide +kernel) D_later_12
#print "@@ 3019 D_later_10"
theorem D_later_10 : laterUses? (D.drop 10) = true := laterUses?_at (by decide +kernel) D_later_11
#print "@@ 3020 D_later_9"
theorem D_later_9 : laterUses? (D.drop 9) = true := laterUses?_at (by decide +kernel) D_later_10
#print "@@ 3021 D_later_8"
theorem D_later_8 : laterUses? (D.drop 8) = true := laterUses?_at (by decide +kernel) D_later_9
#print "@@ 3022 D_later_7"
theorem D_later_7 : laterUses? (D.drop 7) = true := laterUses?_at (by decide +kernel) D_later_8
#print "@@ 3023 D_later_6"
theorem D_later_6 : laterUses? (D.drop 6) = true := laterUses?_at (by decide +kernel) D_later_7
#print "@@ 3024 D_later_5"
theorem D_later_5 : laterUses? (D.drop 5) = true := laterUses?_at (by decide +kernel) D_later_6
#print "@@ 3025 D_later_4"
theorem D_later_4 : laterUses? (D.drop 4) = true := laterUses?_at (by decide +kernel) D_later_5
#print "@@ 3026 D_later_3"
theorem D_later_3 : laterUses? (D.drop 3) = true := laterUses?_at (by decide +kernel) D_later_4
#print "@@ 3027 D_later_2"
theorem D_later_2 : laterUses? (D.drop 2) = true := laterUses?_at (by decide +kernel) D_later_3
#print "@@ 3028 D_later_1"
theorem D_later_1 : laterUses? (D.drop 1) = true := laterUses?_at (by decide +kernel) D_later_2
#print "@@ 3029 D_later_0"
theorem D_later_0 : laterUses? (D.drop 0) = true := laterUses?_at (by decide +kernel) D_later_1

#print "@@ 3031 D_later"
theorem D_later : Later D := laterUses?_sound D_later_0

#print "@@ 3033 D_nodup"
theorem D_nodup : (D.map (·.1)).Nodup := nodup_of_keys (by decide +kernel)

#print "@@ 3035 sem_eq"
set_option maxHeartbeats 4000000 in
/-- The module as written means what its definitions do. -/
theorem sem_eq {U : Type} (M : Model U) (c : Consts U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  rw [sem, ← M.modSem_prune dropped mods0 (mods.length + 1) m prunable (by rfl), mods_eq, M.modSem_flat (plain?_sound (by kdecide)) D_nodup (scoped?_sound (by rw [scoped?_fast]; kdecide))
    D_later, show flatPlain mods (mods.length + 1) m = D from rfl, Model.sem, scopeRec_flat D_later]
  rfl

#print "@@ 3043 «lookup_NType»"
/-- NType == N \in Nat -/
theorem «lookup_NType» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "NType" = some (.exp (M.den (S M c) (.op "\\in" [.name "N", .name "Nat"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 0) rfl)
    (by decide +kernel)

#print "@@ 3049 «lookup_maxClockType»"
/-- maxClockType == maxClock \in Nat -/
theorem «lookup_maxClockType» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "maxClockType" = some (.exp (M.den (S M c) (.op "\\in" [.name "maxClock", .name "Nat"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 1) rfl)
    (by decide +kernel)

#print "@@ 3055 «lookup_Proc»"
/-- Proc == 1 .. N -/
theorem «lookup_Proc» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Proc" = some (.exp (M.den (S M c) (.op ".." [.int 1, .name "N"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 2) rfl)
    (by decide +kernel)

#print "@@ 3061 «lookup_Clock»"
/-- Clock == Nat \ {0} -/
theorem «lookup_Clock» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Clock" = some (.exp (M.den (S M c) (.op
  "\\"
  [.name "Nat", .op "{}" [.int 0]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

#print "@@ 3069 «lookup_ReqMessage»"
/-- ReqMessage(c) == [type |-> "req", clock |-> c] -/
theorem «lookup_ReqMessage» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ReqMessage" = some (.op fun as => M.den (M.bindParams ["c"] as ++ S M c) (.record
  [("type", .str "req"), ("clock", .name "c")])) :=
  lookup_flat (D := D) (ps := ["c"]) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

#print "@@ 3076 «lookup_AckMessage»"
/-- AckMessage == [type |-> "ack", clock |-> 0] -/
theorem «lookup_AckMessage» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AckMessage" = some (.exp (M.den (S M c) (.record
  [("type", .str "ack"), ("clock", .int 0)]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

#print "@@ 3083 «lookup_RelMessage»"
/-- RelMessage == [type |-> "rel", clock |-> 0] -/
theorem «lookup_RelMessage» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "RelMessage" = some (.exp (M.den (S M c) (.record
  [("type", .str "rel"), ("clock", .int 0)]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

#print "@@ 3090 «lookup_Message»"
/-- Message == {AckMessage, RelMessage} \cup {ReqMessage(c) : c \in Clock} -/
theorem «lookup_Message» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Message" = some (.exp (M.den (S M c) (.op
  "\\cup"
  [.op
     "{}"
     [.name "AckMessage", .name "RelMessage"],
   .bind
     (.map)
     "c"
     (.name "Clock")
     (.op "ReqMessage" [.name "c"])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

#print "@@ 3105 «lookup_TypeOK»"
/-- TypeOK == clock \in [Proc -> Clock] /\ req \in [Proc -> [Proc -> Nat]] /\ ack \in [Proc -> (SUBSET Proc)] /\ network \in [Proc -> [Proc -> Seq(Message)]] /\ crit \in SUBSET Proc -/
theorem «lookup_TypeOK» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "TypeOK" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "\\in"
              [.name "clock",
               .op
                 "->"
                 [.name "Proc", .name "Clock"]],
            .op
              "\\in"
              [.name "req",
               .op
                 "->"
                 [.name "Proc",
                  .op
                    "->"
                    [.name "Proc", .name "Nat"]]]],
         .op
           "\\in"
           [.name "ack",
            .op
              "->"
              [.name "Proc",
               .op "SUBSET" [.name "Proc"]]]],
      .op
        "\\in"
        [.name "network",
         .op
           "->"
           [.name "Proc",
            .op
              "->"
              [.name "Proc",
               .op "Seq" [.name "Message"]]]]],
   .op
     "\\in"
     [.name "crit",
      .op "SUBSET" [.name "Proc"]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
    (by decide +kernel)

#print "@@ 3154 «lookup_Init»"
/-- Init == clock = [p \in Proc |-> 1] /\ req = [p \in Proc |-> [q \in Proc |-> 0]] /\ ack = [p \in Proc |-> {}] /\ network = [p \in Proc |-> [q \in Proc |-> <<>>]] /\ crit = {} -/
theorem «lookup_Init» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Init" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "="
              [.name "clock",
               .bind
                 (.fcn)
                 "p"
                 (.name "Proc")
                 (.int 1)],
            .op
              "="
              [.name "req",
               .bind
                 (.fcn)
                 "p"
                 (.name "Proc")
                 (.bind
                   (.fcn)
                   "q"
                   (.name "Proc")
                   (.int 0))]],
         .op
           "="
           [.name "ack",
            .bind
              (.fcn)
              "p"
              (.name "Proc")
              (.op "{}" [])]],
      .op
        "="
        [.name "network",
         .bind
           (.fcn)
           "p"
           (.name "Proc")
           (.bind
             (.fcn)
             "q"
             (.name "Proc")
             (.op "<<>>" []))]],
   .op "=" [.name "crit", .op "{}" []]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 9) rfl)
    (by decide +kernel)

#print "@@ 3208 «lookup_beats»"
/-- beats(p, q) == req[p][q] = 0 \/ req[p][p] < req[p][q] \/ (req[p][p] = req[p][q] /\ p < q) -/
theorem «lookup_beats» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "beats" = some (.op fun as => M.den (M.bindParams ["p", "q"] as ++ S M c) (.op
  "\\/"
  [.op
     "\\/"
     [.op
        "="
        [.op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "q"],
         .int 0],
      .op
        "<"
        [.op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "p"],
         .op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "q"]]],
   .op
     "/\\"
     [.op
        "="
        [.op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "p"],
         .op
           "app"
           [.op
              "app"
              [.name "req", .name "p"],
            .name "q"]],
      .op "<" [.name "p", .name "q"]]])) :=
  lookup_flat (D := D) (ps := ["p", "q"]) D_later D_nodup (List.mem_of_getElem? (i := 10) rfl)
    (by decide +kernel)

#print "@@ 3257 «lookup_Broadcast»"
/-- Broadcast(s, m) == [r \in Proc |-> IF s = r THEN network[s][r] ELSE Append(network[s][r], m)] -/
theorem «lookup_Broadcast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Broadcast" = some (.op fun as => M.den (M.bindParams ["s", "m"] as ++ S M c) (.bind
  (.fcn)
  "r"
  (.name "Proc")
  (.op
    "IF"
    [.op "=" [.name "s", .name "r"],
     .op
       "app"
       [.op
          "app"
          [.name "network", .name "s"],
        .name "r"],
     .op
       "Append"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "s"],
           .name "r"],
        .name "m"]]))) :=
  lookup_flat (D := D) (ps := ["s", "m"]) D_later D_nodup (List.mem_of_getElem? (i := 11) rfl)
    (by decide +kernel)

#print "@@ 3284 «lookup_Request»"
/-- Request(p) == req[p][p] = 0 /\ req' = [req EXCEPT ![p][p] = clock[p]] /\ network' = [network EXCEPT ![p] = Broadcast(p, ReqMessage(clock[p]))] /\ ack' = [ack EXCEPT ![p] = {p}] /\ UNCHANGED <<clock, crit>> -/
theorem «lookup_Request» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Request" = some (.op fun as => M.den (M.bindParams ["p"] as ++ S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "="
              [.op
                 "app"
                 [.op
                    "app"
                    [.name "req", .name "p"],
                  .name "p"],
               .int 0],
            .op
              "="
              [.op "'" [.name "req"],
               .except
                 (.name "req")
                 [([.name "p", .name "p"],
                   .op
                     "app"
                     [.name "clock", .name "p"])]]],
         .op
           "="
           [.op "'" [.name "network"],
            .except
              (.name "network")
              [([.name "p"],
                .op
                  "Broadcast"
                  [.name "p",
                   .op
                     "ReqMessage"
                     [.op
                        "app"
                        [.name "clock", .name "p"]]])]]],
      .op
        "="
        [.op "'" [.name "ack"],
         .except
           (.name "ack")
           [([.name "p"],
             .op "{}" [.name "p"])]]],
   .op
     "UNCHANGED"
     [.op
        "<<>>"
        [.name "clock", .name "crit"]]])) :=
  lookup_flat (D := D) (ps := ["p"]) D_later D_nodup (List.mem_of_getElem? (i := 12) rfl)
    (by decide +kernel)

#print "@@ 3341 «lookup_ReceiveRequest»"
/-- ReceiveRequest(p, q) == network[q][p] # <<>> /\ LET m == Head(network[q][p]) IN LET c == m["clock"] IN m["type"] = "req" /\ req' = [req EXCEPT ![p][q] = c] /\ clock' = [clock EXCEPT ![p] = IF c > clock[p] THEN c + 1 ELSE @ + 1] /\ network' = [network EXCEPT ![q][p] = Tail(@), ![p][q] = Append(@, AckMessage)] /\ UNCHANGED <<ack, crit>> -/
theorem «lookup_ReceiveRequest» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ReceiveRequest" = some (.op fun as => M.den (M.bindParams ["p", "q"] as ++ S M c) (.op
  "/\\"
  [.op
     "#"
     [.op
        "app"
        [.op
           "app"
           [.name "network", .name "q"],
         .name "p"],
      .op "<<>>" []],
   .letIn
     "m"
     []
     (.op
       "Head"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "q"],
           .name "p"]])
     (.letIn
       "c"
       []
       (.op "app" [.name "m", .str "clock"])
       (.op
         "/\\"
         [.op
            "/\\"
            [.op
               "/\\"
               [.op
                  "/\\"
                  [.op
                     "="
                     [.op
                        "app"
                        [.name "m", .str "type"],
                      .str "req"],
                   .op
                     "="
                     [.op "'" [.name "req"],
                      .except
                        (.name "req")
                        [([.name "p", .name "q"],
                          .name "c")]]],
                .op
                  "="
                  [.op "'" [.name "clock"],
                   .except
                     (.name "clock")
                     [([.name "p"],
                       .op
                         "IF"
                         [.op
                            ">"
                            [.name "c",
                             .op
                               "app"
                               [.name "clock", .name "p"]],
                          .op
                            "+"
                            [.name "c", .int 1],
                          .op
                            "+"
                            [.name "@", .int 1]])]]],
             .op
               "="
               [.op "'" [.name "network"],
                .except
                  (.name "network")
                  [([.name "q", .name "p"],
                    .op "Tail" [.name "@"]),
                   ([.name "p", .name "q"],
                    .op
                      "Append"
                      [.name "@", .name "AckMessage"])]]],
          .op
            "UNCHANGED"
            [.op
               "<<>>"
               [.name "ack", .name "crit"]]]))])) :=
  lookup_flat (D := D) (ps := ["p", "q"]) D_later D_nodup (List.mem_of_getElem? (i := 13) rfl)
    (by decide +kernel)

#print "@@ 3429 «lookup_ReceiveAck»"
/-- ReceiveAck(p, q) == network[q][p] # <<>> /\ LET m == Head(network[q][p]) IN m["type"] = "ack" /\ ack' = [ack EXCEPT ![p] = @ \cup {q}] /\ network' = [network EXCEPT ![q][p] = Tail(@)] /\ UNCHANGED <<clock, req, crit>> -/
theorem «lookup_ReceiveAck» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ReceiveAck" = some (.op fun as => M.den (M.bindParams ["p", "q"] as ++ S M c) (.op
  "/\\"
  [.op
     "#"
     [.op
        "app"
        [.op
           "app"
           [.name "network", .name "q"],
         .name "p"],
      .op "<<>>" []],
   .letIn
     "m"
     []
     (.op
       "Head"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "q"],
           .name "p"]])
     (.op
       "/\\"
       [.op
          "/\\"
          [.op
             "/\\"
             [.op
                "="
                [.op
                   "app"
                   [.name "m", .str "type"],
                 .str "ack"],
              .op
                "="
                [.op "'" [.name "ack"],
                 .except
                   (.name "ack")
                   [([.name "p"],
                     .op
                       "\\cup"
                       [.name "@",
                        .op "{}" [.name "q"]])]]],
           .op
             "="
             [.op "'" [.name "network"],
              .except
                (.name "network")
                [([.name "q", .name "p"],
                  .op "Tail" [.name "@"])]]],
        .op
          "UNCHANGED"
          [.op
             "<<>>"
             [.name "clock",
              .name "req",
              .name "crit"]]])])) :=
  lookup_flat (D := D) (ps := ["p", "q"]) D_later D_nodup (List.mem_of_getElem? (i := 14) rfl)
    (by decide +kernel)

#print "@@ 3492 «lookup_Enter»"
/-- Enter(p) == (ack[p] = Proc /\ \A q \in Proc \ {p} : beats(p, q)) /\ crit' = crit \cup {p} /\ UNCHANGED <<clock, req, ack, network>> -/
theorem «lookup_Enter» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Enter" = some (.op fun as => M.den (M.bindParams ["p"] as ++ S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "="
           [.op
              "app"
              [.name "ack", .name "p"],
            .name "Proc"],
         .bind
           (.all)
           "q"
           (.op
             "\\"
             [.name "Proc",
              .op "{}" [.name "p"]])
           (.op
             "beats"
             [.name "p", .name "q"])],
      .op
        "="
        [.op "'" [.name "crit"],
         .op
           "\\cup"
           [.name "crit",
            .op "{}" [.name "p"]]]],
   .op
     "UNCHANGED"
     [.op
        "<<>>"
        [.name "clock",
         .name "req",
         .name "ack",
         .name "network"]]])) :=
  lookup_flat (D := D) (ps := ["p"]) D_later D_nodup (List.mem_of_getElem? (i := 15) rfl)
    (by decide +kernel)

#print "@@ 3534 «lookup_Exit»"
/-- Exit(p) == p \in crit /\ crit' = crit \ {p} /\ network' = [network EXCEPT ![p] = Broadcast(p, RelMessage)] /\ req' = [req EXCEPT ![p][p] = 0] /\ ack' = [ack EXCEPT ![p] = {}] /\ UNCHANGED clock -/
theorem «lookup_Exit» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Exit" = some (.op fun as => M.den (M.bindParams ["p"] as ++ S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "/\\"
              [.op
                 "\\in"
                 [.name "p", .name "crit"],
               .op
                 "="
                 [.op "'" [.name "crit"],
                  .op
                    "\\"
                    [.name "crit",
                     .op "{}" [.name "p"]]]],
            .op
              "="
              [.op "'" [.name "network"],
               .except
                 (.name "network")
                 [([.name "p"],
                   .op
                     "Broadcast"
                     [.name "p", .name "RelMessage"])]]],
         .op
           "="
           [.op "'" [.name "req"],
            .except
              (.name "req")
              [([.name "p", .name "p"],
                .int 0)]]],
      .op
        "="
        [.op "'" [.name "ack"],
         .except
           (.name "ack")
           [([.name "p"], .op "{}" [])]]],
   .op "UNCHANGED" [.name "clock"]])) :=
  lookup_flat (D := D) (ps := ["p"]) D_later D_nodup (List.mem_of_getElem? (i := 16) rfl)
    (by decide +kernel)

#print "@@ 3582 «lookup_ReceiveRelease»"
/-- ReceiveRelease(p, q) == network[q][p] # <<>> /\ LET m == Head(network[q][p]) IN m["type"] = "rel" /\ req' = [req EXCEPT ![p][q] = 0] /\ network' = [network EXCEPT ![q][p] = Tail(@)] /\ UNCHANGED <<clock, ack, crit>> -/
theorem «lookup_ReceiveRelease» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ReceiveRelease" = some (.op fun as => M.den (M.bindParams ["p", "q"] as ++ S M c) (.op
  "/\\"
  [.op
     "#"
     [.op
        "app"
        [.op
           "app"
           [.name "network", .name "q"],
         .name "p"],
      .op "<<>>" []],
   .letIn
     "m"
     []
     (.op
       "Head"
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "q"],
           .name "p"]])
     (.op
       "/\\"
       [.op
          "/\\"
          [.op
             "/\\"
             [.op
                "="
                [.op
                   "app"
                   [.name "m", .str "type"],
                 .str "rel"],
              .op
                "="
                [.op "'" [.name "req"],
                 .except
                   (.name "req")
                   [([.name "p", .name "q"],
                     .int 0)]]],
           .op
             "="
             [.op "'" [.name "network"],
              .except
                (.name "network")
                [([.name "q", .name "p"],
                  .op "Tail" [.name "@"])]]],
        .op
          "UNCHANGED"
          [.op
             "<<>>"
             [.name "clock",
              .name "ack",
              .name "crit"]]])])) :=
  lookup_flat (D := D) (ps := ["p", "q"]) D_later D_nodup (List.mem_of_getElem? (i := 17) rfl)
    (by decide +kernel)

#print "@@ 3642 «lookup_Next»"
/-- Next == (\E p \in Proc : Request(p) \/ Enter(p) \/ Exit(p)) \/ \E p \in Proc : \E q \in Proc \ {p} : ReceiveRequest(p, q) \/ ReceiveAck(p, q) \/ ReceiveRelease(p, q) -/
theorem «lookup_Next» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Next" = some (.exp (M.den (S M c) (.op
  "\\/"
  [.bind
     (.ex)
     "p"
     (.name "Proc")
     (.op
       "\\/"
       [.op
          "\\/"
          [.op "Request" [.name "p"],
           .op "Enter" [.name "p"]],
        .op "Exit" [.name "p"]]),
   .bind
     (.ex)
     "p"
     (.name "Proc")
     (.bind
       (.ex)
       "q"
       (.op
         "\\"
         [.name "Proc", .op "{}" [.name "p"]])
       (.op
         "\\/"
         [.op
            "\\/"
            [.op
               "ReceiveRequest"
               [.name "p", .name "q"],
             .op
               "ReceiveAck"
               [.name "p", .name "q"]],
          .op
            "ReceiveRelease"
            [.name "p", .name "q"]]))]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 18) rfl)
    (by decide +kernel)

#print "@@ 3683 «lookup_vars»"
/-- vars == <<req, network, clock, ack, crit>> -/
theorem «lookup_vars» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "vars" = some (.exp (M.den (S M c) (.op
  "<<>>"
  [.name "req",
   .name "network",
   .name "clock",
   .name "ack",
   .name "crit"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 19) rfl)
    (by decide +kernel)

#print "@@ 3695 «lookup_Spec»"
/-- Spec == Init /\ [] [Next]_vars -/
theorem «lookup_Spec» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Spec" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op
        "[A]_"
        [.name "Next", .name "vars"]]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 20) rfl)
    (by decide +kernel)

#print "@@ 3708 «lookup_ClockConstraint»"
/-- ClockConstraint == \A p \in Proc : clock[p] <= maxClock -/
theorem «lookup_ClockConstraint» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ClockConstraint" = some (.exp (M.den (S M c) (.bind
  (.all)
  "p"
  (.name "Proc")
  (.op
    "<="
    [.op "app" [.name "clock", .name "p"],
     .name "maxClock"])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 21) rfl)
    (by decide +kernel)

#print "@@ 3721 «lookup_BoundedNetwork»"
/-- BoundedNetwork == \A p \in Proc : \A q \in Proc : Len(network[p][q]) <= 3 -/
theorem «lookup_BoundedNetwork» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "BoundedNetwork" = some (.exp (M.den (S M c) (.bind
  (.all)
  "p"
  (.name "Proc")
  (.bind
    (.all)
    "q"
    (.name "Proc")
    (.op
      "<="
      [.op
         "Len"
         [.op
            "app"
            [.op
               "app"
               [.name "network", .name "p"],
             .name "q"]],
       .int 3]))))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 22) rfl)
    (by decide +kernel)

#print "@@ 3745 «lookup_Mutex»"
/-- Mutex == \A p \in crit : \A q \in crit : p = q -/
theorem «lookup_Mutex» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Mutex" = some (.exp (M.den (S M c) (.bind
  (.all)
  "p"
  (.name "crit")
  (.bind
    (.all)
    "q"
    (.name "crit")
    (.op "=" [.name "p", .name "q"]))))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 23) rfl)
    (by decide +kernel)

#print "@@ 3759 «lookup_MapThenFoldSet»"
/-- MapThenFoldSet(op, base, f, choose, S) == ? -/
theorem «lookup_MapThenFoldSet» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "MapThenFoldSet" = some (.op fun as => M.den (M.bindParams ["op", "base", "f", "choose", "S"] as ++ S M c) (.letIn
  "iter"
  []
  (.bind
    (.recfcn)
    "s"
    (.op "SUBSET" [.name "S"])
    (.letIn
      "iter"
      []
      (.name "$self")
      (.op
        "IF"
        [.op "=" [.name "s", .op "{}" []],
         .name "base",
         .letIn
           "x"
           []
           (.op "choose" [.name "s"])
           (.op
             "op"
             [.op "f" [.name "x"],
              .op
                "app"
                [.name "iter",
                 .op
                   "\\"
                   [.name "s",
                    .op "{}" [.name "x"]]]])])))
  (.op "app" [.name "iter", .name "S"]))) :=
  lookup_flat (D := D) (ps := ["op", "base", "f", "choose", "S"]) D_later D_nodup (List.mem_of_getElem? (i := 24) rfl)
    (by decide +kernel)

#print "@@ 3794 «lookup_Restrict»"
/-- Restrict(f, S) == [x \in S |-> f[x]] -/
theorem «lookup_Restrict» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Restrict" = some (.op fun as => M.den (M.bindParams ["f", "S"] as ++ S M c) (.bind
  (.fcn)
  "x"
  (.name "S")
  (.op "app" [.name "f", .name "x"]))) :=
  lookup_flat (D := D) (ps := ["f", "S"]) D_later D_nodup (List.mem_of_getElem? (i := 25) rfl)
    (by decide +kernel)

#print "@@ 3804 «lookup_RestrictDomain»"
/-- RestrictDomain(f, Test) == Restrict(f, {x \in (DOMAIN f) : Test(x)}) -/
theorem «lookup_RestrictDomain» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "RestrictDomain" = some (.op fun as => M.den (M.bindParams ["f", "Test"] as ++ S M c) (.op
  "Restrict"
  [.name "f",
   .bind
     (.filter)
     "x"
     (.op "DOMAIN" [.name "f"])
     (.op "Test" [.name "x"])])) :=
  lookup_flat (D := D) (ps := ["f", "Test"]) D_later D_nodup (List.mem_of_getElem? (i := 26) rfl)
    (by decide +kernel)

#print "@@ 3817 «lookup_RestrictValues»"
/-- RestrictValues(f, Test) == LET S == {x \in (DOMAIN f) : Test(f[x])} IN Restrict(f, S) -/
theorem «lookup_RestrictValues» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "RestrictValues" = some (.op fun as => M.den (M.bindParams ["f", "Test"] as ++ S M c) (.letIn
  "S"
  []
  (.bind
    (.filter)
    "x"
    (.op "DOMAIN" [.name "f"])
    (.op
      "Test"
      [.op "app" [.name "f", .name "x"]]))
  (.op "Restrict" [.name "f", .name "S"]))) :=
  lookup_flat (D := D) (ps := ["f", "Test"]) D_later D_nodup (List.mem_of_getElem? (i := 27) rfl)
    (by decide +kernel)

#print "@@ 3833 «lookup_IsRestriction»"
/-- IsRestriction(narrow, wide) == DOMAIN narrow \subseteq DOMAIN wide /\ \A x \in (DOMAIN narrow \cap DOMAIN wide) : narrow[x] = wide[x] -/
theorem «lookup_IsRestriction» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IsRestriction" = some (.op fun as => M.den (M.bindParams ["narrow", "wide"] as ++ S M c) (.op
  "/\\"
  [.op
     "\\subseteq"
     [.op "DOMAIN" [.name "narrow"],
      .op "DOMAIN" [.name "wide"]],
   .bind
     (.all)
     "x"
     (.op
       "\\cap"
       [.op "DOMAIN" [.name "narrow"],
        .op "DOMAIN" [.name "wide"]])
     (.op
       "="
       [.op "app" [.name "narrow", .name "x"],
        .op "app" [.name "wide", .name "x"]])])) :=
  lookup_flat (D := D) (ps := ["narrow", "wide"]) D_later D_nodup (List.mem_of_getElem? (i := 28) rfl)
    (by decide +kernel)

#print "@@ 3855 «lookup_Range»"
/-- Range(f) == {f[x] : x \in (DOMAIN f)} -/
theorem «lookup_Range» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Range" = some (.op fun as => M.den (M.bindParams ["f"] as ++ S M c) (.bind
  (.map)
  "x"
  (.op "DOMAIN" [.name "f"])
  (.op "app" [.name "f", .name "x"]))) :=
  lookup_flat (D := D) (ps := ["f"]) D_later D_nodup (List.mem_of_getElem? (i := 29) rfl)
    (by decide +kernel)

#print "@@ 3865 «lookup_Pointwise»"
/-- Pointwise(f, g, T) == [e \in (DOMAIN f) |-> T(f[e], g[e])] -/
theorem «lookup_Pointwise» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Pointwise" = some (.op fun as => M.den (M.bindParams ["f", "g", "T"] as ++ S M c) (.bind
  (.fcn)
  "e"
  (.op "DOMAIN" [.name "f"])
  (.op
    "T"
    [.op "app" [.name "f", .name "e"],
     .op "app" [.name "g", .name "e"]]))) :=
  lookup_flat (D := D) (ps := ["f", "g", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 30) rfl)
    (by decide +kernel)

#print "@@ 3878 «lookup_Inverse»"
/-- Inverse(f, S, T) == [t \in T |-> CHOOSE s \in S : t \in Range(f) => f[s] = t] -/
theorem «lookup_Inverse» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Inverse" = some (.op fun as => M.den (M.bindParams ["f", "S", "T"] as ++ S M c) (.bind
  (.fcn)
  "t"
  (.name "T")
  (.bind
    (.choose)
    "s"
    (.name "S")
    (.op
      "=>"
      [.op
         "\\in"
         [.name "t", .op "Range" [.name "f"]],
       .op
         "="
         [.op "app" [.name "f", .name "s"],
          .name "t"]])))) :=
  lookup_flat (D := D) (ps := ["f", "S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 31) rfl)
    (by decide +kernel)

#print "@@ 3900 «lookup_AntiFunction»"
/-- AntiFunction(f) == Inverse(f, DOMAIN f, Range(f)) -/
theorem «lookup_AntiFunction» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AntiFunction" = some (.op fun as => M.den (M.bindParams ["f"] as ++ S M c) (.op
  "Inverse"
  [.name "f",
   .op "DOMAIN" [.name "f"],
   .op "Range" [.name "f"]])) :=
  lookup_flat (D := D) (ps := ["f"]) D_later D_nodup (List.mem_of_getElem? (i := 32) rfl)
    (by decide +kernel)

#print "@@ 3910 «lookup_IsInjective»"
/-- IsInjective(f) == \A a \in (DOMAIN f) : \A b \in (DOMAIN f) : f[a] = f[b] => a = b -/
theorem «lookup_IsInjective» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IsInjective" = some (.op fun as => M.den (M.bindParams ["f"] as ++ S M c) (.bind
  (.all)
  "a"
  (.op "DOMAIN" [.name "f"])
  (.bind
    (.all)
    "b"
    (.op "DOMAIN" [.name "f"])
    (.op
      "=>"
      [.op
         "="
         [.op "app" [.name "f", .name "a"],
          .op "app" [.name "f", .name "b"]],
       .op "=" [.name "a", .name "b"]])))) :=
  lookup_flat (D := D) (ps := ["f"]) D_later D_nodup (List.mem_of_getElem? (i := 33) rfl)
    (by decide +kernel)

#print "@@ 3930 «lookup_Injection»"
/-- Injection(S, T) == {M \in [S -> T] : IsInjective(M)} -/
theorem «lookup_Injection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Injection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.bind
  (.filter)
  "M"
  (.op "->" [.name "S", .name "T"])
  (.op "IsInjective" [.name "M"]))) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 34) rfl)
    (by decide +kernel)

#print "@@ 3940 «lookup_Surjection»"
/-- Surjection(S, T) == {M \in [S -> T] : \A t \in T : \E s \in S : M[s] = t} -/
theorem «lookup_Surjection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Surjection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.bind
  (.filter)
  "M"
  (.op "->" [.name "S", .name "T"])
  (.bind
    (.all)
    "t"
    (.name "T")
    (.bind
      (.ex)
      "s"
      (.name "S")
      (.op
        "="
        [.op "app" [.name "M", .name "s"],
         .name "t"]))))) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 35) rfl)
    (by decide +kernel)

#print "@@ 3961 «lookup_Bijection»"
/-- Bijection(S, T) == Injection(S, T) \cap Surjection(S, T) -/
theorem «lookup_Bijection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Bijection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.op
  "\\cap"
  [.op "Injection" [.name "S", .name "T"],
   .op "Surjection" [.name "S", .name "T"]])) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 36) rfl)
    (by decide +kernel)

#print "@@ 3970 «lookup_ExistsInjection»"
/-- ExistsInjection(S, T) == Injection(S, T) # {} -/
theorem «lookup_ExistsInjection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ExistsInjection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.op
  "#"
  [.op "Injection" [.name "S", .name "T"],
   .op "{}" []])) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 37) rfl)
    (by decide +kernel)

#print "@@ 3979 «lookup_ExistsSurjection»"
/-- ExistsSurjection(S, T) == Surjection(S, T) # {} -/
theorem «lookup_ExistsSurjection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ExistsSurjection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.op
  "#"
  [.op "Surjection" [.name "S", .name "T"],
   .op "{}" []])) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 38) rfl)
    (by decide +kernel)

#print "@@ 3988 «lookup_ExistsBijection»"
/-- ExistsBijection(S, T) == Bijection(S, T) # {} -/
theorem «lookup_ExistsBijection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ExistsBijection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.op
  "#"
  [.op "Bijection" [.name "S", .name "T"],
   .op "{}" []])) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 39) rfl)
    (by decide +kernel)

#print "@@ 3997 «lookup_FoldFunctionOnSet»"
/-- FoldFunctionOnSet(op, base, fun, indices) == MapThenFoldSet(op, base, LAMBDA i : fun[i], LAMBDA s : CHOOSE x \in s : TRUE, indices) -/
theorem «lookup_FoldFunctionOnSet» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "FoldFunctionOnSet" = some (.op fun as => M.den (M.bindParams ["op", "base", "fun", "indices"] as ++ S M c) (.op
  "MapThenFoldSet"
  [.name "op",
   .name "base",
   .lambda
     ["i"]
     (.op "app" [.name "fun", .name "i"]),
   .lambda
     ["s"]
     (.bind
       (.choose)
       "x"
       (.name "s")
       (.bool true)),
   .name "indices"])) :=
  lookup_flat (D := D) (ps := ["op", "base", "fun", "indices"]) D_later D_nodup (List.mem_of_getElem? (i := 40) rfl)
    (by decide +kernel)

#print "@@ 4017 «lookup_FoldFunction»"
/-- FoldFunction(op, base, fun) == FoldFunctionOnSet(op, base, fun, DOMAIN fun) -/
theorem «lookup_FoldFunction» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "FoldFunction" = some (.op fun as => M.den (M.bindParams ["op", "base", "fun"] as ++ S M c) (.op
  "FoldFunctionOnSet"
  [.name "op",
   .name "base",
   .name "fun",
   .op "DOMAIN" [.name "fun"]])) :=
  lookup_flat (D := D) (ps := ["op", "base", "fun"]) D_later D_nodup (List.mem_of_getElem? (i := 41) rfl)
    (by decide +kernel)

#print "@@ 4028 «lookup_SumFunctionOnSet»"
/-- SumFunctionOnSet(fun, indices) == FoldFunctionOnSet( +, 0, fun, indices) -/
theorem «lookup_SumFunctionOnSet» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SumFunctionOnSet" = some (.op fun as => M.den (M.bindParams ["fun", "indices"] as ++ S M c) (.op
  "FoldFunctionOnSet"
  [.lambda
     ["$a", "$b"]
     (.op "+" [.name "$a", .name "$b"]),
   .int 0,
   .name "fun",
   .name "indices"])) :=
  lookup_flat (D := D) (ps := ["fun", "indices"]) D_later D_nodup (List.mem_of_getElem? (i := 42) rfl)
    (by decide +kernel)

#print "@@ 4041 «lookup_SumFunction»"
/-- SumFunction(fun) == SumFunctionOnSet(fun, DOMAIN fun) -/
theorem «lookup_SumFunction» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SumFunction" = some (.op fun as => M.den (M.bindParams ["fun"] as ++ S M c) (.op
  "SumFunctionOnSet"
  [.name "fun", .op "DOMAIN" [.name "fun"]])) :=
  lookup_flat (D := D) (ps := ["fun"]) D_later D_nodup (List.mem_of_getElem? (i := 43) rfl)
    (by decide +kernel)

#print "@@ 4049 «lookup_SeqDef»"
/-- SeqDef == \A S : Seq(S) = UNION {[1 .. n -> S] : n \in Nat} -/
theorem «lookup_SeqDef» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SeqDef" = some (.exp (M.den (S M c) (.bind
  (.all)
  "S"
  (.name "$any")
  (.op
    "="
    [.op "Seq" [.name "S"],
     .op
       "UNION"
       [.bind
          (.map)
          "n"
          (.name "Nat")
          (.op
            "->"
            [.op ".." [.int 1, .name "n"],
             .name "S"])]])))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 44) rfl)
    (by decide +kernel)

#print "@@ 4071 «lookup_ConcatSimplifications»"
/-- ConcatSimplifications == ((((\A S : \A s \in Seq(S) : \A t \in Seq(S) : s \o t = s => t = <<>>) /\ \A S : \A s \in Seq(S) : \A t \in Seq(S) : s \o t = t => s = <<>>) /\ \A S : \A s \in Seq(S) : \A t \in Seq(S) : s \o t = <<>> => s = <<>> /\ t = <<>>) /\ \A S : \A s \in Seq(S) : \A t \in Seq(S) : \A v \in Seq(S) : s \o t = s \o v => t = v) /\ \A S : \A s \in Seq(S) : \A t \in Seq(S) : \A v \in Seq(S) : s \o v = t \o v => s = t -/
theorem «lookup_ConcatSimplifications» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ConcatSimplifications" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.bind
              (.all)
              "S"
              (.name "$any")
              (.bind
                (.all)
                "s"
                (.op "Seq" [.name "S"])
                (.bind
                  (.all)
                  "t"
                  (.op "Seq" [.name "S"])
                  (.op
                    "=>"
                    [.op
                       "="
                       [.op
                          "\\o"
                          [.name "s", .name "t"],
                        .name "s"],
                     .op
                       "="
                       [.name "t", .op "<<>>" []]]))),
            .bind
              (.all)
              "S"
              (.name "$any")
              (.bind
                (.all)
                "s"
                (.op "Seq" [.name "S"])
                (.bind
                  (.all)
                  "t"
                  (.op "Seq" [.name "S"])
                  (.op
                    "=>"
                    [.op
                       "="
                       [.op
                          "\\o"
                          [.name "s", .name "t"],
                        .name "t"],
                     .op
                       "="
                       [.name "s", .op "<<>>" []]])))],
         .bind
           (.all)
           "S"
           (.name "$any")
           (.bind
             (.all)
             "s"
             (.op "Seq" [.name "S"])
             (.bind
               (.all)
               "t"
               (.op "Seq" [.name "S"])
               (.op
                 "=>"
                 [.op
                    "="
                    [.op
                       "\\o"
                       [.name "s", .name "t"],
                     .op "<<>>" []],
                  .op
                    "/\\"
                    [.op
                       "="
                       [.name "s", .op "<<>>" []],
                     .op
                       "="
                       [.name "t", .op "<<>>" []]]])))],
      .bind
        (.all)
        "S"
        (.name "$any")
        (.bind
          (.all)
          "s"
          (.op "Seq" [.name "S"])
          (.bind
            (.all)
            "t"
            (.op "Seq" [.name "S"])
            (.bind
              (.all)
              "v"
              (.op "Seq" [.name "S"])
              (.op
                "=>"
                [.op
                   "="
                   [.op
                      "\\o"
                      [.name "s", .name "t"],
                    .op
                      "\\o"
                      [.name "s", .name "v"]],
                 .op
                   "="
                   [.name "t", .name "v"]]))))],
   .bind
     (.all)
     "S"
     (.name "$any")
     (.bind
       (.all)
       "s"
       (.op "Seq" [.name "S"])
       (.bind
         (.all)
         "t"
         (.op "Seq" [.name "S"])
         (.bind
           (.all)
           "v"
           (.op "Seq" [.name "S"])
           (.op
             "=>"
             [.op
                "="
                [.op
                   "\\o"
                   [.name "s", .name "v"],
                 .op
                   "\\o"
                   [.name "t", .name "v"]],
              .op
                "="
                [.name "s", .name "t"]]))))]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 45) rfl)
    (by decide +kernel)

#print "@@ 4216 «lookup_EmptySingletonIsInjective»"
/-- EmptySingletonIsInjective == IsInjective(<<>>) /\ \A e : IsInjective(<<e>>) -/
theorem «lookup_EmptySingletonIsInjective» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "EmptySingletonIsInjective" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.op "IsInjective" [.op "<<>>" []],
   .bind
     (.all)
     "e"
     (.name "$any")
     (.op
       "IsInjective"
       [.op "<<>>" [.name "e"]])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 46) rfl)
    (by decide +kernel)

#print "@@ 4231 «lookup_SimpleArithmetic»"
/-- SimpleArithmetic == TRUE -/
theorem «lookup_SimpleArithmetic» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SimpleArithmetic" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 47) rfl)
    (by decide +kernel)

#print "@@ 4237 «lookup_SMT»"
/-- SMT == TRUE -/
theorem «lookup_SMT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SMT" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 48) rfl)
    (by decide +kernel)

#print "@@ 4243 «lookup_SMTT»"
/-- SMTT(X) == TRUE -/
theorem «lookup_SMTT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SMTT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 49) rfl)
    (by decide +kernel)

#print "@@ 4249 «lookup_CVC3»"
/-- CVC3 == TRUE -/
theorem «lookup_CVC3» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CVC3" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 50) rfl)
    (by decide +kernel)

#print "@@ 4255 «lookup_CVC3T»"
/-- CVC3T(X) == TRUE -/
theorem «lookup_CVC3T» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CVC3T" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 51) rfl)
    (by decide +kernel)

#print "@@ 4261 «lookup_CVC4»"
/-- CVC4 == TRUE -/
theorem «lookup_CVC4» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CVC4" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 52) rfl)
    (by decide +kernel)

#print "@@ 4267 «lookup_CVC4T»"
/-- CVC4T(X) == TRUE -/
theorem «lookup_CVC4T» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CVC4T" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 53) rfl)
    (by decide +kernel)

#print "@@ 4273 «lookup_Yices»"
/-- Yices == TRUE -/
theorem «lookup_Yices» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Yices" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 54) rfl)
    (by decide +kernel)

#print "@@ 4279 «lookup_YicesT»"
/-- YicesT(X) == TRUE -/
theorem «lookup_YicesT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "YicesT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 55) rfl)
    (by decide +kernel)

#print "@@ 4285 «lookup_veriT»"
/-- veriT == TRUE -/
theorem «lookup_veriT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "veriT" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 56) rfl)
    (by decide +kernel)

#print "@@ 4291 «lookup_veriTT»"
/-- veriTT(X) == TRUE -/
theorem «lookup_veriTT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "veriTT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 57) rfl)
    (by decide +kernel)

#print "@@ 4297 «lookup_Zipper»"
/-- Zipper == TRUE -/
theorem «lookup_Zipper» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Zipper" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 58) rfl)
    (by decide +kernel)

#print "@@ 4303 «lookup_ZipperT»"
/-- ZipperT(X) == TRUE -/
theorem «lookup_ZipperT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ZipperT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 59) rfl)
    (by decide +kernel)

#print "@@ 4309 «lookup_Z3»"
/-- Z3 == TRUE -/
theorem «lookup_Z3» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Z3" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 60) rfl)
    (by decide +kernel)

#print "@@ 4315 «lookup_Z3T»"
/-- Z3T(X) == TRUE -/
theorem «lookup_Z3T» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Z3T" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 61) rfl)
    (by decide +kernel)

#print "@@ 4321 «lookup_Spass»"
/-- Spass == TRUE -/
theorem «lookup_Spass» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Spass" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 62) rfl)
    (by decide +kernel)

#print "@@ 4327 «lookup_SpassT»"
/-- SpassT(X) == TRUE -/
theorem «lookup_SpassT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SpassT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 63) rfl)
    (by decide +kernel)

#print "@@ 4333 «lookup_LS4»"
/-- LS4 == TRUE -/
theorem «lookup_LS4» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "LS4" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 64) rfl)
    (by decide +kernel)

#print "@@ 4339 «lookup_LS4T»"
/-- LS4T(X) == TRUE -/
theorem «lookup_LS4T» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "LS4T" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 65) rfl)
    (by decide +kernel)

#print "@@ 4345 «lookup_PTL»"
/-- PTL == TRUE -/
theorem «lookup_PTL» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "PTL" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 66) rfl)
    (by decide +kernel)

#print "@@ 4351 «lookup_Zenon»"
/-- Zenon == TRUE -/
theorem «lookup_Zenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Zenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 67) rfl)
    (by decide +kernel)

#print "@@ 4357 «lookup_ZenonT»"
/-- ZenonT(X) == TRUE -/
theorem «lookup_ZenonT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ZenonT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 68) rfl)
    (by decide +kernel)

#print "@@ 4363 «lookup_Isa»"
/-- Isa == TRUE -/
theorem «lookup_Isa» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Isa" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 69) rfl)
    (by decide +kernel)

#print "@@ 4369 «lookup_IsaT»"
/-- IsaT(X) == TRUE -/
theorem «lookup_IsaT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IsaT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 70) rfl)
    (by decide +kernel)

#print "@@ 4375 «lookup_IsaM»"
/-- IsaM(X) == TRUE -/
theorem «lookup_IsaM» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IsaM" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 71) rfl)
    (by decide +kernel)

#print "@@ 4381 «lookup_IsaMT»"
/-- IsaMT(X, Y) == TRUE -/
theorem «lookup_IsaMT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IsaMT" = some (.op fun as => M.den (M.bindParams ["X", "Y"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X", "Y"]) D_later D_nodup (List.mem_of_getElem? (i := 72) rfl)
    (by decide +kernel)

#print "@@ 4387 «lookup_IsaWithSetExtensionality»"
/-- IsaWithSetExtensionality == TRUE -/
theorem «lookup_IsaWithSetExtensionality» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IsaWithSetExtensionality" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 73) rfl)
    (by decide +kernel)

#print "@@ 4393 «lookup_SetExtensionality»"
/-- SetExtensionality == \A S : \A T : (\A x : x \in S <=> x \in T) => S = T -/
theorem «lookup_SetExtensionality» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SetExtensionality" = some (.exp (M.den (S M c) (.bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.all)
    "T"
    (.name "$any")
    (.op
      "=>"
      [.bind
         (.all)
         "x"
         (.name "$any")
         (.op
           "<=>"
           [.op "\\in" [.name "x", .name "S"],
            .op
              "\\in"
              [.name "x", .name "T"]]),
       .op "=" [.name "S", .name "T"]]))))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 74) rfl)
    (by decide +kernel)

#print "@@ 4419 «lookup_NoSetContainsEverything»"
/-- NoSetContainsEverything == \A S : \E x : x \notin S -/
theorem «lookup_NoSetContainsEverything» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "NoSetContainsEverything" = some (.exp (M.den (S M c) (.bind
  (.all)
  "S"
  (.name "$any")
  (.bind
    (.ex)
    "x"
    (.name "$any")
    (.op "\\notin" [.name "x", .name "S"]))))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 75) rfl)
    (by decide +kernel)

#print "@@ 4433 «lookup_SlowZenon»"
/-- SlowZenon == TRUE -/
theorem «lookup_SlowZenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowZenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 76) rfl)
    (by decide +kernel)

#print "@@ 4439 «lookup_SlowerZenon»"
/-- SlowerZenon == TRUE -/
theorem «lookup_SlowerZenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerZenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 77) rfl)
    (by decide +kernel)

#print "@@ 4445 «lookup_VerySlowZenon»"
/-- VerySlowZenon == TRUE -/
theorem «lookup_VerySlowZenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "VerySlowZenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 78) rfl)
    (by decide +kernel)

#print "@@ 4451 «lookup_SlowestZenon»"
/-- SlowestZenon == TRUE -/
theorem «lookup_SlowestZenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestZenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 79) rfl)
    (by decide +kernel)

#print "@@ 4457 «lookup_Auto»"
/-- Auto == TRUE -/
theorem «lookup_Auto» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Auto" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 80) rfl)
    (by decide +kernel)

#print "@@ 4463 «lookup_SlowAuto»"
/-- SlowAuto == TRUE -/
theorem «lookup_SlowAuto» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowAuto" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 81) rfl)
    (by decide +kernel)

#print "@@ 4469 «lookup_SlowerAuto»"
/-- SlowerAuto == TRUE -/
theorem «lookup_SlowerAuto» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerAuto" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 82) rfl)
    (by decide +kernel)

#print "@@ 4475 «lookup_SlowestAuto»"
/-- SlowestAuto == TRUE -/
theorem «lookup_SlowestAuto» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestAuto" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 83) rfl)
    (by decide +kernel)

#print "@@ 4481 «lookup_Force»"
/-- Force == TRUE -/
theorem «lookup_Force» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Force" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 84) rfl)
    (by decide +kernel)

#print "@@ 4487 «lookup_SlowForce»"
/-- SlowForce == TRUE -/
theorem «lookup_SlowForce» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowForce" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 85) rfl)
    (by decide +kernel)

#print "@@ 4493 «lookup_SlowerForce»"
/-- SlowerForce == TRUE -/
theorem «lookup_SlowerForce» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerForce" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 86) rfl)
    (by decide +kernel)

#print "@@ 4499 «lookup_SlowestForce»"
/-- SlowestForce == TRUE -/
theorem «lookup_SlowestForce» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestForce" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 87) rfl)
    (by decide +kernel)

#print "@@ 4505 «lookup_SimplifyAndSolve»"
/-- SimplifyAndSolve == TRUE -/
theorem «lookup_SimplifyAndSolve» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SimplifyAndSolve" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 88) rfl)
    (by decide +kernel)

#print "@@ 4511 «lookup_SlowSimplifyAndSolve»"
/-- SlowSimplifyAndSolve == TRUE -/
theorem «lookup_SlowSimplifyAndSolve» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowSimplifyAndSolve" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 89) rfl)
    (by decide +kernel)

#print "@@ 4517 «lookup_SlowerSimplifyAndSolve»"
/-- SlowerSimplifyAndSolve == TRUE -/
theorem «lookup_SlowerSimplifyAndSolve» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerSimplifyAndSolve" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 90) rfl)
    (by decide +kernel)

#print "@@ 4523 «lookup_SlowestSimplifyAndSolve»"
/-- SlowestSimplifyAndSolve == TRUE -/
theorem «lookup_SlowestSimplifyAndSolve» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestSimplifyAndSolve" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 91) rfl)
    (by decide +kernel)

#print "@@ 4529 «lookup_Simplification»"
/-- Simplification == TRUE -/
theorem «lookup_Simplification» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Simplification" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 92) rfl)
    (by decide +kernel)

#print "@@ 4535 «lookup_SlowSimplification»"
/-- SlowSimplification == TRUE -/
theorem «lookup_SlowSimplification» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowSimplification" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 93) rfl)
    (by decide +kernel)

#print "@@ 4541 «lookup_SlowerSimplification»"
/-- SlowerSimplification == TRUE -/
theorem «lookup_SlowerSimplification» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerSimplification" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 94) rfl)
    (by decide +kernel)

#print "@@ 4547 «lookup_SlowestSimplification»"
/-- SlowestSimplification == TRUE -/
theorem «lookup_SlowestSimplification» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestSimplification" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 95) rfl)
    (by decide +kernel)

#print "@@ 4553 «lookup_Blast»"
/-- Blast == TRUE -/
theorem «lookup_Blast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Blast" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 96) rfl)
    (by decide +kernel)

#print "@@ 4559 «lookup_SlowBlast»"
/-- SlowBlast == TRUE -/
theorem «lookup_SlowBlast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowBlast" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 97) rfl)
    (by decide +kernel)

#print "@@ 4565 «lookup_SlowerBlast»"
/-- SlowerBlast == TRUE -/
theorem «lookup_SlowerBlast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerBlast" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 98) rfl)
    (by decide +kernel)

#print "@@ 4571 «lookup_SlowestBlast»"
/-- SlowestBlast == TRUE -/
theorem «lookup_SlowestBlast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestBlast" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 99) rfl)
    (by decide +kernel)

#print "@@ 4577 «lookup_AutoBlast»"
/-- AutoBlast == TRUE -/
theorem «lookup_AutoBlast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AutoBlast" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 100) rfl)
    (by decide +kernel)

#print "@@ 4583 «lookup_AllProvers»"
/-- AllProvers == TRUE -/
theorem «lookup_AllProvers» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllProvers" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 101) rfl)
    (by decide +kernel)

#print "@@ 4589 «lookup_AllProversT»"
/-- AllProversT(X) == TRUE -/
theorem «lookup_AllProversT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllProversT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 102) rfl)
    (by decide +kernel)

#print "@@ 4595 «lookup_AllSMT»"
/-- AllSMT == TRUE -/
theorem «lookup_AllSMT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllSMT" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 103) rfl)
    (by decide +kernel)

#print "@@ 4601 «lookup_AllSMTT»"
/-- AllSMTT(X) == TRUE -/
theorem «lookup_AllSMTT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllSMTT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 104) rfl)
    (by decide +kernel)

#print "@@ 4607 «lookup_AllIsa»"
/-- AllIsa == TRUE -/
theorem «lookup_AllIsa» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllIsa" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 105) rfl)
    (by decide +kernel)

#print "@@ 4613 «lookup_AllIsaT»"
/-- AllIsaT(X) == TRUE -/
theorem «lookup_AllIsaT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllIsaT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 106) rfl)
    (by decide +kernel)

#print "@@ 4619 «lookup_ExpandENABLED»"
/-- ExpandENABLED == TRUE -/
theorem «lookup_ExpandENABLED» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ExpandENABLED" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 107) rfl)
    (by decide +kernel)

#print "@@ 4625 «lookup_ExpandCdot»"
/-- ExpandCdot == TRUE -/
theorem «lookup_ExpandCdot» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ExpandCdot" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 108) rfl)
    (by decide +kernel)

#print "@@ 4631 «lookup_AutoUSE»"
/-- AutoUSE == TRUE -/
theorem «lookup_AutoUSE» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AutoUSE" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 109) rfl)
    (by decide +kernel)

#print "@@ 4637 «lookup_Lambdify»"
/-- Lambdify == TRUE -/
theorem «lookup_Lambdify» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Lambdify" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 110) rfl)
    (by decide +kernel)

#print "@@ 4643 «lookup_ENABLEDaxioms»"
/-- ENABLEDaxioms == TRUE -/
theorem «lookup_ENABLEDaxioms» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ENABLEDaxioms" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 111) rfl)
    (by decide +kernel)

#print "@@ 4649 «lookup_LevelComparison»"
/-- LevelComparison == TRUE -/
theorem «lookup_LevelComparison» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "LevelComparison" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 112) rfl)
    (by decide +kernel)

#print "@@ 4655 «lookup_EnabledWrapper»"
/-- EnabledWrapper(Op) == FALSE -/
theorem «lookup_EnabledWrapper» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "EnabledWrapper" = some (.op fun as => M.den (M.bindParams ["Op"] as ++ S M c) (.bool false)) :=
  lookup_flat (D := D) (ps := ["Op"]) D_later D_nodup (List.mem_of_getElem? (i := 113) rfl)
    (by decide +kernel)

#print "@@ 4661 «lookup_CdotWrapper»"
/-- CdotWrapper(Op) == FALSE -/
theorem «lookup_CdotWrapper» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CdotWrapper" = some (.op fun as => M.den (M.bindParams ["Op"] as ++ S M c) (.bool false)) :=
  lookup_flat (D := D) (ps := ["Op"]) D_later D_nodup (List.mem_of_getElem? (i := 114) rfl)
    (by decide +kernel)

#print "@@ 4667 «lookup_Trivial»"
/-- Trivial == TRUE -/
theorem «lookup_Trivial» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Trivial" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 115) rfl)
    (by decide +kernel)

#print "@@ 4673 «lookup_TypeCorrect»"
/-- TypeCorrect == Spec => [] TypeOK -/
theorem «lookup_TypeCorrect» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "TypeCorrect" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec", .op "[]" [.name "TypeOK"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 116) rfl)
    (by decide +kernel)

#print "@@ 4681 «lookup_Contains»"
/-- Contains(s, mtype) == \E i \in 1 .. Len(s) : s[i]["type"] = mtype -/
theorem «lookup_Contains» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Contains" = some (.op fun as => M.den (M.bindParams ["s", "mtype"] as ++ S M c) (.bind
  (.ex)
  "i"
  (.op
    ".."
    [.int 1, .op "Len" [.name "s"]])
  (.op
    "="
    [.op
       "app"
       [.op "app" [.name "s", .name "i"],
        .str "type"],
     .name "mtype"]))) :=
  lookup_flat (D := D) (ps := ["s", "mtype"]) D_later D_nodup (List.mem_of_getElem? (i := 117) rfl)
    (by decide +kernel)

#print "@@ 4699 «lookup_AtMostOne»"
/-- AtMostOne(s, mtype) == \A i \in 1 .. Len(s) : \A j \in 1 .. Len(s) : s[i]["type"] = mtype /\ s[j]["type"] = mtype => i = j -/
theorem «lookup_AtMostOne» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AtMostOne" = some (.op fun as => M.den (M.bindParams ["s", "mtype"] as ++ S M c) (.bind
  (.all)
  "i"
  (.op
    ".."
    [.int 1, .op "Len" [.name "s"]])
  (.bind
    (.all)
    "j"
    (.op
      ".."
      [.int 1, .op "Len" [.name "s"]])
    (.op
      "=>"
      [.op
         "/\\"
         [.op
            "="
            [.op
               "app"
               [.op
                  "app"
                  [.name "s", .name "i"],
                .str "type"],
             .name "mtype"],
          .op
            "="
            [.op
               "app"
               [.op
                  "app"
                  [.name "s", .name "j"],
                .str "type"],
             .name "mtype"]],
       .op "=" [.name "i", .name "j"]])))) :=
  lookup_flat (D := D) (ps := ["s", "mtype"]) D_later D_nodup (List.mem_of_getElem? (i := 118) rfl)
    (by decide +kernel)

#print "@@ 4739 «lookup_Precedes»"
/-- Precedes(s, mt1, mt2) == \A i \in 1 .. Len(s) : \A j \in 1 .. Len(s) : s[i]["type"] = mt1 /\ s[j]["type"] = mt2 => i < j -/
theorem «lookup_Precedes» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Precedes" = some (.op fun as => M.den (M.bindParams ["s", "mt1", "mt2"] as ++ S M c) (.bind
  (.all)
  "i"
  (.op
    ".."
    [.int 1, .op "Len" [.name "s"]])
  (.bind
    (.all)
    "j"
    (.op
      ".."
      [.int 1, .op "Len" [.name "s"]])
    (.op
      "=>"
      [.op
         "/\\"
         [.op
            "="
            [.op
               "app"
               [.op
                  "app"
                  [.name "s", .name "i"],
                .str "type"],
             .name "mt1"],
          .op
            "="
            [.op
               "app"
               [.op
                  "app"
                  [.name "s", .name "j"],
                .str "type"],
             .name "mt2"]],
       .op "<" [.name "i", .name "j"]])))) :=
  lookup_flat (D := D) (ps := ["s", "mt1", "mt2"]) D_later D_nodup (List.mem_of_getElem? (i := 119) rfl)
    (by decide +kernel)

#print "@@ 4779 «lookup_NetworkInv»"
/-- NetworkInv(p, q) == LET s == network[p][q] IN AtMostOne(s, "req") /\ AtMostOne(s, "ack") /\ AtMostOne(s, "rel") /\ network[p][p] = <<>> -/
theorem «lookup_NetworkInv» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "NetworkInv" = some (.op fun as => M.den (M.bindParams ["p", "q"] as ++ S M c) (.letIn
  "s"
  []
  (.op
    "app"
    [.op "app" [.name "network", .name "p"],
     .name "q"])
  (.op
    "/\\"
    [.op
       "/\\"
       [.op
          "/\\"
          [.op
             "AtMostOne"
             [.name "s", .str "req"],
           .op
             "AtMostOne"
             [.name "s", .str "ack"]],
        .op
          "AtMostOne"
          [.name "s", .str "rel"]],
     .op
       "="
       [.op
          "app"
          [.op
             "app"
             [.name "network", .name "p"],
           .name "p"],
        .op "<<>>" []]]))) :=
  lookup_flat (D := D) (ps := ["p", "q"]) D_later D_nodup (List.mem_of_getElem? (i := 120) rfl)
    (by decide +kernel)

#print "@@ 4815 «lookup_CommInv»"
/-- CommInv(p) == (req[p][p] = 0 /\ ack[p] = {} /\ p \notin crit /\ \A q \in Proc : ~ Contains(network[p][q], "req") /\ ~ Contains(network[q][p], "ack")) \/ (req[p][p] > 0 /\ p \in ack[p] /\ (p \in crit => ack[p] = Proc) /\ \A q \in Proc : LET pq == network[p][q] IN LET qp == network[q][p] IN (q \in ack[p] /\ (~ Contains(pq, "req") /\ ~ Contains(qp, "ack") /\ ~ Contains(pq, "rel"))) \/ (q \notin ack[p] /\ Contains(qp, "ack") /\ (~ Contains(pq, "req") /\ ~ Contains(pq, "rel"))) \/ (q \notin ack[p] /\ Contains(pq, "req") /\ (~ Contains(qp, "ack") /\ Precedes(pq, "rel", "req")))) -/
theorem «lookup_CommInv» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CommInv" = some (.op fun as => M.den (M.bindParams ["p"] as ++ S M c) (.op
  "\\/"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "="
              [.op
                 "app"
                 [.op
                    "app"
                    [.name "req", .name "p"],
                  .name "p"],
               .int 0],
            .op
              "="
              [.op
                 "app"
                 [.name "ack", .name "p"],
               .op "{}" []]],
         .op
           "\\notin"
           [.name "p", .name "crit"]],
      .bind
        (.all)
        "q"
        (.name "Proc")
        (.op
          "/\\"
          [.op
             "~"
             [.op
                "Contains"
                [.op
                   "app"
                   [.op
                      "app"
                      [.name "network", .name "p"],
                    .name "q"],
                 .str "req"]],
           .op
             "~"
             [.op
                "Contains"
                [.op
                   "app"
                   [.op
                      "app"
                      [.name "network", .name "q"],
                    .name "p"],
                 .str "ack"]]])],
   .op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              ">"
              [.op
                 "app"
                 [.op
                    "app"
                    [.name "req", .name "p"],
                  .name "p"],
               .int 0],
            .op
              "\\in"
              [.name "p",
               .op
                 "app"
                 [.name "ack", .name "p"]]],
         .op
           "=>"
           [.op
              "\\in"
              [.name "p", .name "crit"],
            .op
              "="
              [.op
                 "app"
                 [.name "ack", .name "p"],
               .name "Proc"]]],
      .bind
        (.all)
        "q"
        (.name "Proc")
        (.letIn
          "pq"
          []
          (.op
            "app"
            [.op
               "app"
               [.name "network", .name "p"],
             .name "q"])
          (.letIn
            "qp"
            []
            (.op
              "app"
              [.op
                 "app"
                 [.name "network", .name "q"],
               .name "p"])
            (.op
              "\\/"
              [.op
                 "\\/"
                 [.op
                    "/\\"
                    [.op
                       "\\in"
                       [.name "q",
                        .op
                          "app"
                          [.name "ack", .name "p"]],
                     .op
                       "/\\"
                       [.op
                          "/\\"
                          [.op
                             "~"
                             [.op
                                "Contains"
                                [.name "pq", .str "req"]],
                           .op
                             "~"
                             [.op
                                "Contains"
                                [.name "qp", .str "ack"]]],
                        .op
                          "~"
                          [.op
                             "Contains"
                             [.name "pq", .str "rel"]]]],
                  .op
                    "/\\"
                    [.op
                       "/\\"
                       [.op
                          "\\notin"
                          [.name "q",
                           .op
                             "app"
                             [.name "ack", .name "p"]],
                        .op
                          "Contains"
                          [.name "qp", .str "ack"]],
                     .op
                       "/\\"
                       [.op
                          "~"
                          [.op
                             "Contains"
                             [.name "pq", .str "req"]],
                        .op
                          "~"
                          [.op
                             "Contains"
                             [.name "pq", .str "rel"]]]]],
               .op
                 "/\\"
                 [.op
                    "/\\"
                    [.op
                       "\\notin"
                       [.name "q",
                        .op
                          "app"
                          [.name "ack", .name "p"]],
                     .op
                       "Contains"
                       [.name "pq", .str "req"]],
                  .op
                    "/\\"
                    [.op
                       "~"
                       [.op
                          "Contains"
                          [.name "qp", .str "ack"]],
                     .op
                       "Precedes"
                       [.name "pq",
                        .str "rel",
                        .str "req"]]]])))]])) :=
  lookup_flat (D := D) (ps := ["p"]) D_later D_nodup (List.mem_of_getElem? (i := 121) rfl)
    (by decide +kernel)

#print "@@ 5009 «lookup_BasicInv»"
/-- BasicInv == (\A p \in Proc : \A q \in Proc : NetworkInv(p, q)) /\ \A p \in Proc : CommInv(p) -/
theorem «lookup_BasicInv» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "BasicInv" = some (.exp (M.den (S M c) (.op
  "/\\"
  [.bind
     (.all)
     "p"
     (.name "Proc")
     (.bind
       (.all)
       "q"
       (.name "Proc")
       (.op
         "NetworkInv"
         [.name "p", .name "q"])),
   .bind
     (.all)
     "p"
     (.name "Proc")
     (.op "CommInv" [.name "p"])]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 122) rfl)
    (by decide +kernel)

#print "@@ 5032 «lookup_BasicInvariant»"
/-- BasicInvariant == Spec => [] BasicInv -/
theorem «lookup_BasicInvariant» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "BasicInvariant" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec", .op "[]" [.name "BasicInv"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 123) rfl)
    (by decide +kernel)

#print "@@ 5040 «lookup_ClockInvInner»"
/-- ClockInvInner(p, q) == LET pq == network[p][q] IN LET qp == network[q][p] IN (\A i \in 1 .. Len(pq) : pq[i]["type"] = "req" => pq[i]["clock"] = req[p][p]) /\ (Contains(qp, "ack") \/ q \in ack[p] => req[q][p] = req[p][p] /\ clock[q] > req[p][p] /\ (Precedes(qp, "ack", "req") => \A i \in 1 .. Len(qp) : qp[i]["type"] = "req" => qp[i]["clock"] > req[p][p])) /\ (p \in crit => beats(p, q)) -/
theorem «lookup_ClockInvInner» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ClockInvInner" = some (.op fun as => M.den (M.bindParams ["p", "q"] as ++ S M c) (.letIn
  "pq"
  []
  (.op
    "app"
    [.op "app" [.name "network", .name "p"],
     .name "q"])
  (.letIn
    "qp"
    []
    (.op
      "app"
      [.op "app" [.name "network", .name "q"],
       .name "p"])
    (.op
      "/\\"
      [.op
         "/\\"
         [.bind
            (.all)
            "i"
            (.op
              ".."
              [.int 1,
               .op "Len" [.name "pq"]])
            (.op
              "=>"
              [.op
                 "="
                 [.op
                    "app"
                    [.op
                       "app"
                       [.name "pq", .name "i"],
                     .str "type"],
                  .str "req"],
               .op
                 "="
                 [.op
                    "app"
                    [.op
                       "app"
                       [.name "pq", .name "i"],
                     .str "clock"],
                  .op
                    "app"
                    [.op
                       "app"
                       [.name "req", .name "p"],
                     .name "p"]]]),
          .op
            "=>"
            [.op
               "\\/"
               [.op
                  "Contains"
                  [.name "qp", .str "ack"],
                .op
                  "\\in"
                  [.name "q",
                   .op
                     "app"
                     [.name "ack", .name "p"]]],
             .op
               "/\\"
               [.op
                  "/\\"
                  [.op
                     "="
                     [.op
                        "app"
                        [.op
                           "app"
                           [.name "req", .name "q"],
                         .name "p"],
                      .op
                        "app"
                        [.op
                           "app"
                           [.name "req", .name "p"],
                         .name "p"]],
                   .op
                     ">"
                     [.op
                        "app"
                        [.name "clock", .name "q"],
                      .op
                        "app"
                        [.op
                           "app"
                           [.name "req", .name "p"],
                         .name "p"]]],
                .op
                  "=>"
                  [.op
                     "Precedes"
                     [.name "qp",
                      .str "ack",
                      .str "req"],
                   .bind
                     (.all)
                     "i"
                     (.op
                       ".."
                       [.int 1,
                        .op "Len" [.name "qp"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "qp", .name "i"],
                              .str "type"],
                           .str "req"],
                        .op
                          ">"
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "qp", .name "i"],
                              .str "clock"],
                           .op
                             "app"
                             [.op
                                "app"
                                [.name "req", .name "p"],
                              .name "p"]]])]]]],
       .op
         "=>"
         [.op
            "\\in"
            [.name "p", .name "crit"],
          .op
            "beats"
            [.name "p", .name "q"]]])))) :=
  lookup_flat (D := D) (ps := ["p", "q"]) D_later D_nodup (List.mem_of_getElem? (i := 124) rfl)
    (by decide +kernel)

#print "@@ 5184 «lookup_ClockInv»"
/-- ClockInv == \A p \in Proc : \A q \in Proc \ {p} : ClockInvInner(p, q) -/
theorem «lookup_ClockInv» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ClockInv" = some (.exp (M.den (S M c) (.bind
  (.all)
  "p"
  (.name "Proc")
  (.bind
    (.all)
    "q"
    (.op
      "\\"
      [.name "Proc", .op "{}" [.name "p"]])
    (.op
      "ClockInvInner"
      [.name "p", .name "q"]))))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 125) rfl)
    (by decide +kernel)

#print "@@ 5202 «lookup_ClockInvariant»"
/-- ClockInvariant == Spec => [] ClockInv -/
theorem «lookup_ClockInvariant» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ClockInvariant" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec", .op "[]" [.name "ClockInv"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 126) rfl)
    (by decide +kernel)

#print "@@ 5210 «lookup_Safety»"
/-- Safety == Spec => [] Mutex -/
theorem «lookup_Safety» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Safety" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec", .op "[]" [.name "Mutex"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 127) rfl)
    (by decide +kernel)

#print "@@ 5218 «lookup_BoundedNetworkInv»"
/-- BoundedNetworkInv == Spec => [] BoundedNetwork -/
theorem «lookup_BoundedNetworkInv» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "BoundedNetworkInv" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec",
   .op "[]" [.name "BoundedNetwork"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 128) rfl)
    (by decide +kernel)


#print "@@ 5228 S_none"
/-- A name neither the module defines, nor a constant, nor the prelude:
a variable, or an operator TLAPS has. -/
theorem S_none {U : Type} (M : Model U) (c : Consts U) (x : _root_.String)
    (h : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains x = false) : (S M c).lookup x = none :=
  constsScope_none h

#print "@@ 5234 Valid"
/-- `e` holds of every two states, in the module's definitions. -/
def Valid {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Prop :=
  ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t })

#print "@@ 5238 Assumed"
/-- The assumptions hold. -/
def Assumed {U : Type} (M : Model U) (c : Consts U) : Prop :=
  Valid M c (.name "NType") ∧ Valid M c (.name "maxClockType")

#print "@@ 5242 inv1"
/-- INV1: `Init /\ [][Next]_v => []P` of an invariant `Inv` of `Init`
and of `[Next]_v` that gives `P`, `Inv` a state predicate. -/
theorem inv1 {U : Type} (M : Model U) (c : Consts U) {i n v p : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op "=>" [i, Inv]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "'" [Inv]]))
    (h3 : Valid M c (.op "=>" [Inv, p])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k))) →
      ∀ k, M.holds (M.den (S M c) p (stepAt b k)) := by
  intro b h0 hb k
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact inv_rule_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hI)
    (hv _ h1) (hv _ h2) (hv _ h3) b h0 hb k

#print "@@ 5258 refine"
/-- Refinement: `Init /\\ [][N]_v => AInit /\\ [][AN]_w` of an
invariant `Inv` under which `[N]_v`'s steps are `[AN]_w`'s. -/
theorem refine {U : Type} (M : Model U) (c : Consts U) {i n v ai an w : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op "=>" [i, ai])) (h2 : Valid M c (.op "=>" [i, Inv]))
    (h3 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "'" [Inv]]))
    (h4 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "[A]_" [an, w]])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k))) →
      M.holds (M.den (S M c) ai (stepAt b 0)) ∧ ∀ k, M.holds (M.den (S M c) (.op "[A]_" [an, w]) (stepAt b k)) := by
  intro b h0 hb
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact refine_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hI)
    (hv _ h1) (hv _ h2) (hv _ h3) (hv _ h4) b h0 hb

#print "@@ 5274 progress"
/-- The progress rule of `<<A>>_v` taken where `P` holds from some state on,
`P` and `Q` state predicates. -/
theorem progress {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hfair : ∀ i, (∀ j, i ≤ j → M.holds (M.den (S M c) p (stepAt b j))) →
      ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [M.den (S M c) a, M.den (S M c) v] (stepAt b j))) :
    M.LeadsTo (M.den (S M c) p) (M.den (S M c) q) b := by
  have hs : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_"],
      (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact progress_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hP)
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hQ) h1 h2 b hb hfair

#print "@@ 5290 den_enabled"
/-- `ENABLED <<A>>_v` of the module's definitions: the prelude's. -/
theorem den_enabled {U : Type} (M : Model U) (c : Consts U) (a v : Expr) :
    M.den (S M c) (.op "ENABLED" [.op "<<A>>_" [a, v]]) =
      M.prim "ENABLED" [M.prim "<<A>>_" [M.den (S M c) a, M.den (S M c) v]] := by
  rw [den_prim1 (S_none M c _ (by decide +kernel)), den_prim2 (S_none M c _ (by decide +kernel))]

#print "@@ 5296 wf1"
/-- WF1: `[][N]_v /\\ WF_v(A) => (P ~> Q)` of its three premises. -/
theorem wf1 {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (h3 : Valid M c (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hwf : M.WF (M.den (S M c) a) (M.den (S M c) v) b) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  progress M c hP hQ h1 h2 b hb (fair_wf (fun s t hp => by
    rw [← den_enabled]
    have h3 := h3 s t
    rw [den_prim2 (S_none M c "=>" (by decide +kernel))] at h3
    exact holds_imp.1 h3 hp) hwf)

#print "@@ 5311 sf1"
/-- SF1, of `P => ENABLED <<A>>_v`. -/
theorem sf1 {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (h3 : Valid M c (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hsf : M.SF (M.den (S M c) a) (M.den (S M c) v) b) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  wf1 M c hP hQ h1 h2 h3 b hb (sf_wf hsf)

#print "@@ 5322 sf1lt"
/-- SF1: `[][N]_v /\\ SF_v(A) => (P ~> Q)`, its third premise
`P ~> ENABLED <<A>>_v`. -/
theorem sf1lt {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hsf : M.SF (M.den (S M c) a) (M.den (S M c) v) b)
    (h3 : ∀ k, M.holds (M.den (S M c) p (stepAt b k)) →
      ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "ENABLED" [.op "<<A>>_" [a, v]]) (stepAt b j))) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  progress M c hP hQ h1 h2 b hb (fair_sf (by rw [← den_enabled]; exact h3) hsf)

#print "@@ 5335 wf1a"
/-- WF1 of each `x \in s`: its premises of each, and a fairness condition of each. -/
theorem wf1a {U : Type} (M : Model U) (c : Consts U) {x : _root_.String} {s n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (hx : x ∉ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"])
    (hNv : x ∉ allNames (.op "[A]_" [n, v]))
    (h1 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]])))
    (h2 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]])))
    (h3 : Valid M c (.bind .all x s (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]])))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hwf : ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.WF (M.den ((x, .exp fun _ => u) :: S M c) a) (M.den ((x, .exp fun _ => u) :: S M c) v) b) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: S M c) p) (M.den ((x, .exp fun _ => u) :: S M c) q) b := by
  have hs : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"],
      (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact wf1_all (fun o ho => S_none M c o (hs o ho)) hx
    (fun u => by unfold S; exact statePred_cons_of_scope (constsScope_state _ _ _) hP x u)
    (fun u => by unfold S; exact statePred_cons_of_scope (constsScope_state _ _ _) hQ x u) hNv h1 h2 h3 b hb hwf

#print "@@ 5355 sf1a"
/-- SF1 of each `x \in s`. -/
theorem sf1a {U : Type} (M : Model U) (c : Consts U) {x : _root_.String} {s n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (hx : x ∉ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"])
    (hNv : x ∉ allNames (.op "[A]_" [n, v]))
    (h1 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]])))
    (h2 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]])))
    (h3 : Valid M c (.bind .all x s (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]])))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hsf : ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.SF (M.den ((x, .exp fun _ => u) :: S M c) a) (M.den ((x, .exp fun _ => u) :: S M c) v) b) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: S M c) p) (M.den ((x, .exp fun _ => u) :: S M c) q) b :=
  wf1a M c hP hQ hx hNv h1 h2 h3 b hb fun u hu => sf_wf (hsf u hu)

#print "@@ 5370 self_imp"
/-- `a => a`, of a context `hs`. -/
theorem self_imp {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (a : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true) : Valid M c (closeE hs (.op "=>" [a, a])) :=
  fun _ _ => closeE_imp_self (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _

#print "@@ 5376 pick"
/-- `PICK xs : p`, of a context `hs`. -/
theorem pick {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (xs : List (_root_.String × Expr)) (p g : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true)
    (hxs : (xs.all fun q => q.1 != "=>" && !(allNames g).contains q.1) = true)
    (h1 : Valid M c (closeE hs (xs.foldr (fun q e => .bind .ex q.1 q.2 e) p)))
    (h2 : Valid M c (closeE hs (xs.foldr (fun q e => .bind .all q.1 q.2 e) (.op "=>" [p, g])))) :
    Valid M c (closeE hs g) :=
  fun s' t => closeE_pick (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) (fun q hq => by
    simpa using List.all_eq_true.1 hxs q hq) _ (h1 s' t) (h2 s' t)

#print "@@ 5387 mp"
/-- Modus ponens, of a context `hs`. -/
theorem mp {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (a g : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true)
    (h1 : Valid M c (closeE hs (.op "=>" [a, g]))) (h2 : Valid M c (closeE hs a)) : Valid M c (closeE hs g) :=
  fun s t => closeE_mp (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _ (h1 s t) (h2 s t)

#print "@@ 5394 imp_lt"
/-- `P => Q` gives `P ~> Q`. -/
theorem imp_lt {U : Type} (M : Model U) (c : Consts U) {p q : Expr}
    (h : Valid M c (.op "=>" [p, q])) (b : _root_.Nat → _root_.String → U) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  fun k hk => ⟨k, Nat.le_refl _, by
    have h := h (b k) (b (k + 1))
    rw [den_prim2 (S_none M c "=>" (by decide +kernel))] at h
    exact holds_imp.1 h hk⟩

#print "@@ 5403 or_lt"
/-- `P \\/ Q` of the module's definitions: the prelude's. -/
theorem or_lt {U : Type} (M : Model U) (c : Consts U) {p q : Expr}
    (hs : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains "\\/" = false) (b : _root_.Nat → _root_.String → U) (k : _root_.Nat)
    (h : M.holds (M.den (S M c) (.op "\\/" [p, q]) (stepAt b k))) :
    M.holds (M.den (S M c) p (stepAt b k)) ∨ M.holds (M.den (S M c) q (stepAt b k)) := by
  rw [den_prim2 (S_none M c _ hs)] at h
  exact holds_disj.1 h

#print "@@ 5411 const_N"
theorem const_N {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "N" = some (.exp fun _ => c.val "N") :=
  constsScope_const (by decide +kernel) (by decide +kernel)

#print "@@ 5415 const_maxClock"
theorem const_maxClock {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "maxClock" = some (.exp fun _ => c.val "maxClock") :=
  constsScope_const (by decide +kernel) (by decide +kernel)

#print "@@ 5419 none_1"
/-- \in -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\in" = none := S_none M c _ (by decide +kernel)

#print "@@ 5423 none_2"
/-- Nat -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Nat" = none := S_none M c _ (by decide +kernel)

#print "@@ 5427 none_3"
/-- .. -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup ".." = none := S_none M c _ (by decide +kernel)

#print "@@ 5431 none_4"
/-- \ -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\" = none := S_none M c _ (by decide +kernel)

#print "@@ 5435 none_5"
/-- {} -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "{}" = none := S_none M c _ (by decide +kernel)

#print "@@ 5439 none_6"
/-- \cup -/
theorem none_6 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\cup" = none := S_none M c _ (by decide +kernel)

#print "@@ 5443 none_7"
/-- /\ -/
theorem none_7 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

#print "@@ 5447 none_8"
/-- clock -/
theorem none_8 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "clock" = none := S_none M c _ (by decide +kernel)

#print "@@ 5451 none_9"
/-- -> -/
theorem none_9 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "->" = none := S_none M c _ (by decide +kernel)

#print "@@ 5455 none_10"
/-- req -/
theorem none_10 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "req" = none := S_none M c _ (by decide +kernel)

#print "@@ 5459 none_11"
/-- ack -/
theorem none_11 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ack" = none := S_none M c _ (by decide +kernel)

#print "@@ 5463 none_12"
/-- SUBSET -/
theorem none_12 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SUBSET" = none := S_none M c _ (by decide +kernel)

#print "@@ 5467 none_13"
/-- network -/
theorem none_13 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "network" = none := S_none M c _ (by decide +kernel)

#print "@@ 5471 none_14"
/-- Seq -/
theorem none_14 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Seq" = none := S_none M c _ (by decide +kernel)

#print "@@ 5475 none_15"
/-- crit -/
theorem none_15 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "crit" = none := S_none M c _ (by decide +kernel)

#print "@@ 5479 none_16"
/-- = -/
theorem none_16 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

#print "@@ 5483 none_17"
/-- <<>> -/
theorem none_17 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<<>>" = none := S_none M c _ (by decide +kernel)

#print "@@ 5487 none_18"
/-- \/ -/
theorem none_18 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\/" = none := S_none M c _ (by decide +kernel)

#print "@@ 5491 none_19"
/-- app -/
theorem none_19 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "app" = none := S_none M c _ (by decide +kernel)

#print "@@ 5495 none_20"
/-- < -/
theorem none_20 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<" = none := S_none M c _ (by decide +kernel)

#print "@@ 5499 none_21"
/-- IF -/
theorem none_21 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IF" = none := S_none M c _ (by decide +kernel)

#print "@@ 5503 none_22"
/-- ' -/
theorem none_22 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "'" = none := S_none M c _ (by decide +kernel)

#print "@@ 5507 none_23"
/-- UNCHANGED -/
theorem none_23 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "UNCHANGED" = none := S_none M c _ (by decide +kernel)

#print "@@ 5511 none_24"
/-- # -/
theorem none_24 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "#" = none := S_none M c _ (by decide +kernel)

#print "@@ 5515 none_25"
/-- > -/
theorem none_25 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup ">" = none := S_none M c _ (by decide +kernel)

#print "@@ 5519 none_26"
/-- + -/
theorem none_26 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "+" = none := S_none M c _ (by decide +kernel)

#print "@@ 5523 none_27"
/-- @ -/
theorem none_27 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "@" = none := S_none M c _ (by decide +kernel)

#print "@@ 5527 none_28"
/-- [] -/
theorem none_28 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[]" = none := S_none M c _ (by decide +kernel)

#print "@@ 5531 none_29"
/-- [A]_ -/
theorem none_29 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[A]_" = none := S_none M c _ (by decide +kernel)

#print "@@ 5535 none_30"
/-- <= -/
theorem none_30 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<=" = none := S_none M c _ (by decide +kernel)

#print "@@ 5539 none_31"
/-- Len -/
theorem none_31 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Len" = none := S_none M c _ (by decide +kernel)

#print "@@ 5543 none_32"
/-- $self -/
theorem none_32 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "$self" = none := S_none M c _ (by decide +kernel)

#print "@@ 5547 none_33"
/-- DOMAIN -/
theorem none_33 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "DOMAIN" = none := S_none M c _ (by decide +kernel)

#print "@@ 5551 none_34"
/-- \subseteq -/
theorem none_34 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\subseteq" = none := S_none M c _ (by decide +kernel)

#print "@@ 5555 none_35"
/-- \cap -/
theorem none_35 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\cap" = none := S_none M c _ (by decide +kernel)

#print "@@ 5559 none_36"
/-- => -/
theorem none_36 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

#print "@@ 5563 none_37"
/-- $any -/
theorem none_37 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "$any" = none := S_none M c _ (by decide +kernel)

#print "@@ 5567 none_38"
/-- UNION -/
theorem none_38 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "UNION" = none := S_none M c _ (by decide +kernel)

#print "@@ 5571 none_39"
/-- <=> -/
theorem none_39 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<=>" = none := S_none M c _ (by decide +kernel)

#print "@@ 5575 none_40"
/-- \notin -/
theorem none_40 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\notin" = none := S_none M c _ (by decide +kernel)

#print "@@ 5579 none_41"
/-- ~ -/
theorem none_41 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "~" = none := S_none M c _ (by decide +kernel)

#print "@@ 5583 none_42"
/-- - -/
theorem none_42 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "-" = none := S_none M c _ (by decide +kernel)

#print "@@ 5587 none_43"
/-- CommInv!2!3!() -/
theorem none_43 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CommInv!2!3!()" = none := S_none M c _ (by decide +kernel)

#print "@@ 5591 pre_1"
theorem pre_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Append" = some (.op (M.preFun "Append")) :=
  lookup_prelude_op (k := 2) (by decide) (by decide +kernel)
    (by simp [κ, Model.constsScope, cnames, onames, Function.comp_def])

#print "@@ 5596 pre_2"
theorem pre_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Head" = some (.op (M.preFun "Head")) :=
  lookup_prelude_op (k := 1) (by decide) (by decide +kernel)
    (by simp [κ, Model.constsScope, cnames, onames, Function.comp_def])

#print "@@ 5601 pre_3"
theorem pre_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Tail" = some (.op (M.preFun "Tail")) :=
  lookup_prelude_op (k := 1) (by decide) (by decide +kernel)
    (by simp [κ, Model.constsScope, cnames, onames, Function.comp_def])

#print "@@ 5606 pre_4"
theorem pre_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\o" = some (.op (M.preFun "\\o")) :=
  lookup_prelude_op (k := 2) (by decide) (by decide +kernel)
    (by simp [κ, Model.constsScope, cnames, onames, Function.comp_def])

#print "@@ 5611 claim_BroadcastType"
/-- THEOREM network \in [Proc -> [Proc -> Seq(Message)]] => \A s \in Proc : \A m \in Message : Broadcast(s, m) \in [Proc -> Seq(Message)] -/
def claim_BroadcastType : Expr :=
  .op
  "=>"
  [.op
     "\\in"
     [.name "network",
      .op
        "->"
        [.name "Proc",
         .op
           "->"
           [.name "Proc",
            .op "Seq" [.name "Message"]]]],
   .bind
     (.all)
     "s"
     (.name "Proc")
     (.bind
       (.all)
       "m"
       (.name "Message")
       (.op
         "\\in"
         [.op
            "Broadcast"
            [.name "s", .name "m"],
          .op
            "->"
            [.name "Proc",
             .op "Seq" [.name "Message"]]]))]

#print "@@ 5643 claim_TypeCorrect_11"
/-- <1>1. Init => TypeOK -/
def claim_TypeCorrect_11 : Expr :=
  .op "=>" [.name "Init", .name "TypeOK"]

#print "@@ 5647 claim_TypeCorrect_12_2"
/-- <2>. SUFFICES TypeOK' -/
def claim_TypeCorrect_12_2 : Expr :=
  .op
  "=>"
  [.op
     "=>"
     [.name "TypeOK",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .op "'" [.name "TypeOK"]]],
   .op
     "=>"
     [.op
        "/\\"
        [.name "TypeOK",
         .op
           "[A]_"
           [.name "Next", .name "vars"]],
      .op "'" [.name "TypeOK"]]]

#print "@@ 5670 claim_TypeCorrect_12_21"
/-- <2>1. ASSUME ... PROVE TypeOK' -/
def claim_TypeCorrect_12_21 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.op
          "=>"
          [.op "Request" [.name "p"],
           .op "'" [.name "TypeOK"]])]]

#print "@@ 5687 claim_TypeCorrect_12_22"
/-- <2>2. ASSUME ... PROVE TypeOK' -/
def claim_TypeCorrect_12_22 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.op
          "=>"
          [.op "Enter" [.name "p"],
           .op "'" [.name "TypeOK"]])]]

#print "@@ 5704 claim_TypeCorrect_12_23"
/-- <2>3. ASSUME ... PROVE TypeOK' -/
def claim_TypeCorrect_12_23 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.op
          "=>"
          [.op "Exit" [.name "p"],
           .op "'" [.name "TypeOK"]])]]

#print "@@ 5721 claim_TypeCorrect_12_24_31"
/-- <3>1. network[q][p] # <<>> /\ Head(network[q][p])["type"] = "req" /\ req' = [req EXCEPT ![p][q] = Head(network[q][p])["clock"]] /\ clock' = [clock EXCEPT ![p] = IF Head(network[q][p])["clock"] > clock[p] THEN Head(network[q][p])["clock"] + 1 ELSE @ + 1] /\ network' = [network EXCEPT ![q][p] = Tail(@), ![p][q] = Append(@, AckMessage)] /\ UNCHANGED <<ack, crit>> -/
def claim_TypeCorrect_12_24_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveRequest"
               [.name "p", .name "q"],
             .op
               "/\\"
               [.op
                  "/\\"
                  [.op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "/\\"
                           [.op
                              "#"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "network",
                                     .name "q"],
                                  .name "p"],
                               .op "<<>>" []],
                            .op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "Head"
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.name "network",
                                           .name "q"],
                                        .name "p"]],
                                  .str "type"],
                               .str "req"]],
                         .op
                           "="
                           [.op "'" [.name "req"],
                            .except
                              (.name "req")
                              [([.name "p", .name "q"],
                                .op
                                  "app"
                                  [.op
                                     "Head"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]],
                                   .str "clock"])]]],
                      .op
                        "="
                        [.op "'" [.name "clock"],
                         .except
                           (.name "clock")
                           [([.name "p"],
                             .op
                               "IF"
                               [.op
                                  ">"
                                  [.op
                                     "app"
                                     [.op
                                        "Head"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"]],
                                      .str "clock"],
                                   .op
                                     "app"
                                     [.name "clock",
                                      .name "p"]],
                                .op
                                  "+"
                                  [.op
                                     "app"
                                     [.op
                                        "Head"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"]],
                                      .str "clock"],
                                   .int 1],
                                .op
                                  "+"
                                  [.name "@", .int 1]])]]],
                   .op
                     "="
                     [.op "'" [.name "network"],
                      .except
                        (.name "network")
                        [([.name "q", .name "p"],
                          .op "Tail" [.name "@"]),
                         ([.name "p", .name "q"],
                          .op
                            "Append"
                            [.name "@", .name "AckMessage"])]]],
                .op
                  "UNCHANGED"
                  [.op
                     "<<>>"
                     [.name "ack", .name "crit"]]]]))]]

#print "@@ 5859 claim_TypeCorrect_12_24_32"
/-- <3>2. Head(network[q][p]) \in Message -/
def claim_TypeCorrect_12_24_32 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveRequest"
               [.name "p", .name "q"],
             .op
               "\\in"
               [.op
                  "Head"
                  [.op
                     "app"
                     [.op
                        "app"
                        [.name "network", .name "q"],
                      .name "p"]],
                .name "Message"]]))]]

#print "@@ 5895 claim_TypeCorrect_12_24_33"
/-- <3>3. Head(network[q][p]) \in {ReqMessage(cc) : cc \in Clock} -/
def claim_TypeCorrect_12_24_33 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveRequest"
               [.name "p", .name "q"],
             .op
               "\\in"
               [.op
                  "Head"
                  [.op
                     "app"
                     [.op
                        "app"
                        [.name "network", .name "q"],
                      .name "p"]],
                .bind
                  (.map)
                  "cc"
                  (.name "Clock")
                  (.op "ReqMessage" [.name "cc"])]]))]]

#print "@@ 5935 claim_TypeCorrect_12_24_34"
/-- <3>4. clock' \in [Proc -> Clock] /\ req' \in [Proc -> [Proc -> Nat]] -/
def claim_TypeCorrect_12_24_34 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveRequest"
               [.name "p", .name "q"],
             .op
               "/\\"
               [.op
                  "\\in"
                  [.op "'" [.name "clock"],
                   .op
                     "->"
                     [.name "Proc", .name "Clock"]],
                .op
                  "\\in"
                  [.op "'" [.name "req"],
                   .op
                     "->"
                     [.name "Proc",
                      .op
                        "->"
                        [.name "Proc", .name "Nat"]]]]]))]]

#print "@@ 5977 claim_TypeCorrect_12_24_35"
/-- <3>5. network' \in [Proc -> [Proc -> Seq(Message)]] -/
def claim_TypeCorrect_12_24_35 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveRequest"
               [.name "p", .name "q"],
             .op
               "\\in"
               [.op "'" [.name "network"],
                .op
                  "->"
                  [.name "Proc",
                   .op
                     "->"
                     [.name "Proc",
                      .op "Seq" [.name "Message"]]]]]))]]

#print "@@ 6012 claim_TypeCorrect_12_24_36"
/-- <3>6. ack' \in [Proc -> (SUBSET Proc)] /\ crit' \in SUBSET Proc -/
def claim_TypeCorrect_12_24_36 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveRequest"
               [.name "p", .name "q"],
             .op
               "/\\"
               [.op
                  "\\in"
                  [.op "'" [.name "ack"],
                   .op
                     "->"
                     [.name "Proc",
                      .op "SUBSET" [.name "Proc"]]],
                .op
                  "\\in"
                  [.op "'" [.name "crit"],
                   .op "SUBSET" [.name "Proc"]]]]))]]

#print "@@ 6050 claim_TypeCorrect_12_24_qed"
/-- <3> QED of <2>4. ASSUME ... PROVE TypeOK' -/
def claim_TypeCorrect_12_24_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveRequest"
               [.name "p", .name "q"],
             .op "'" [.name "TypeOK"]]))]]

#print "@@ 6076 claim_TypeCorrect_12_25_31"
/-- <3>1. network[q][p] # <<>> /\ ack' = [ack EXCEPT ![p] = @ \cup {q}] /\ network' = [network EXCEPT ![q][p] = Tail(@)] /\ UNCHANGED <<clock, req, crit>> -/
def claim_TypeCorrect_12_25_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveAck"
               [.name "p", .name "q"],
             .op
               "/\\"
               [.op
                  "/\\"
                  [.op
                     "/\\"
                     [.op
                        "#"
                        [.op
                           "app"
                           [.op
                              "app"
                              [.name "network", .name "q"],
                            .name "p"],
                         .op "<<>>" []],
                      .op
                        "="
                        [.op "'" [.name "ack"],
                         .except
                           (.name "ack")
                           [([.name "p"],
                             .op
                               "\\cup"
                               [.name "@",
                                .op "{}" [.name "q"]])]]],
                   .op
                     "="
                     [.op "'" [.name "network"],
                      .except
                        (.name "network")
                        [([.name "q", .name "p"],
                          .op "Tail" [.name "@"])]]],
                .op
                  "UNCHANGED"
                  [.op
                     "<<>>"
                     [.name "clock",
                      .name "req",
                      .name "crit"]]]]))]]

#print "@@ 6140 claim_TypeCorrect_12_25_qed"
/-- <3> QED of <2>5. ASSUME ... PROVE TypeOK' -/
def claim_TypeCorrect_12_25_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveAck"
               [.name "p", .name "q"],
             .op "'" [.name "TypeOK"]]))]]

#print "@@ 6166 claim_TypeCorrect_12_26_31"
/-- <3>1. network[q][p] # <<>> /\ req' = [req EXCEPT ![p][q] = 0] /\ network' = [network EXCEPT ![q][p] = Tail(@)] /\ UNCHANGED <<clock, ack, crit>> -/
def claim_TypeCorrect_12_26_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveRelease"
               [.name "p", .name "q"],
             .op
               "/\\"
               [.op
                  "/\\"
                  [.op
                     "/\\"
                     [.op
                        "#"
                        [.op
                           "app"
                           [.op
                              "app"
                              [.name "network", .name "q"],
                            .name "p"],
                         .op "<<>>" []],
                      .op
                        "="
                        [.op "'" [.name "req"],
                         .except
                           (.name "req")
                           [([.name "p", .name "q"],
                             .int 0)]]],
                   .op
                     "="
                     [.op "'" [.name "network"],
                      .except
                        (.name "network")
                        [([.name "q", .name "p"],
                          .op "Tail" [.name "@"])]]],
                .op
                  "UNCHANGED"
                  [.op
                     "<<>>"
                     [.name "clock",
                      .name "ack",
                      .name "crit"]]]]))]]

#print "@@ 6227 claim_TypeCorrect_12_26_qed"
/-- <3> QED of <2>6. ASSUME ... PROVE TypeOK' -/
def claim_TypeCorrect_12_26_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.op
            "\\"
            [.name "Proc",
             .op "{}" [.name "p"]])
          (.op
            "=>"
            [.op
               "ReceiveRelease"
               [.name "p", .name "q"],
             .op "'" [.name "TypeOK"]]))]]

#print "@@ 6253 claim_TypeCorrect_12_27"
/-- <2>7. CASE UNCHANGED vars -/
def claim_TypeCorrect_12_27 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .op
        "=>"
        [.op "UNCHANGED" [.name "vars"],
         .op "'" [.name "TypeOK"]]]]

#print "@@ 6266 claim_TypeCorrect_12_2_qed"
/-- <2>8 QED of <1>2. TypeOK /\ [Next]_vars => TypeOK' -/
def claim_TypeCorrect_12_2_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .op "'" [.name "TypeOK"]]]

#print "@@ 6276 claim_TypeCorrect_12_qed"
/-- QED of <1>2. TypeOK /\ [Next]_vars => TypeOK' -/
def claim_TypeCorrect_12_qed : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.name "TypeOK",
      .op
        "[A]_"
        [.name "Next", .name "vars"]],
   .op "'" [.name "TypeOK"]]

#print "@@ 6288 claim_TypeCorrect_qed"
/-- <1> QED of THEOREM Spec => [] TypeOK -/
def claim_TypeCorrect_qed : Expr :=
  .op
  "=>"
  [.name "Spec", .op "[]" [.name "TypeOK"]]

#print "@@ 6294 claim_NotContainsAtMostOne"
/-- THEOREM \A s \in Seq(Message) : \A mtype : ~ Contains(s, mtype) => AtMostOne(s, mtype) -/
def claim_NotContainsAtMostOne : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mtype"
    (.name "$any")
    (.op
      "=>"
      [.op
         "~"
         [.op
            "Contains"
            [.name "s", .name "mtype"]],
       .op
         "AtMostOne"
         [.name "s", .name "mtype"]]))

#print "@@ 6315 claim_NotContainsPrecedes"
/-- THEOREM \A s \in Seq(Message) : \A mt1 : \A mt2 : ~ Contains(s, mt2) => Precedes(s, mt1, mt2) /\ Precedes(s, mt2, mt1) -/
def claim_NotContainsPrecedes : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mt1"
    (.name "$any")
    (.bind
      (.all)
      "mt2"
      (.name "$any")
      (.op
        "=>"
        [.op
           "~"
           [.op
              "Contains"
              [.name "s", .name "mt2"]],
         .op
           "/\\"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .op
              "Precedes"
              [.name "s",
               .name "mt2",
               .name "mt1"]]])))

#print "@@ 6349 claim_PrecedesHead_1"
/-- <1>. SUFFICES FALSE -/
def claim_PrecedesHead_1 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mt1"
    (.name "$any")
    (.bind
      (.all)
      "mt2"
      (.name "$any")
      (.op
        "=>"
        [.op "#" [.name "s", .op "<<>>" []],
         .op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .op
              "=>"
              [.op
                 "="
                 [.op
                    "app"
                    [.op "Head" [.name "s"],
                     .str "type"],
                  .name "mt2"],
               .op
                 "=>"
                 [.op
                    "=>"
                    [.op
                       "Contains"
                       [.name "s", .name "mt1"],
                     .bool false],
                  .op
                    "~"
                    [.op
                       "Contains"
                       [.name "s", .name "mt1"]]]]]])))

#print "@@ 6396 claim_PrecedesHead_11"
/-- <1>1. PICK i -/
def claim_PrecedesHead_11 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mt1"
    (.name "$any")
    (.bind
      (.all)
      "mt2"
      (.name "$any")
      (.op
        "=>"
        [.op "#" [.name "s", .op "<<>>" []],
         .op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .op
              "=>"
              [.op
                 "="
                 [.op
                    "app"
                    [.op "Head" [.name "s"],
                     .str "type"],
                  .name "mt2"],
               .op
                 "=>"
                 [.op
                    "Contains"
                    [.name "s", .name "mt1"],
                  .bind
                    (.ex)
                    "i"
                    (.op
                      ".."
                      [.int 1,
                       .op "Len" [.name "s"]])
                    (.op
                      "="
                      [.op
                         "app"
                         [.op
                            "app"
                            [.name "s", .name "i"],
                          .str "type"],
                       .name "mt1"])]]]])))

#print "@@ 6451 claim_PrecedesHead_12"
/-- <1>2. i < 1 -/
def claim_PrecedesHead_12 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mt1"
    (.name "$any")
    (.bind
      (.all)
      "mt2"
      (.name "$any")
      (.op
        "=>"
        [.op "#" [.name "s", .op "<<>>" []],
         .op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .op
              "=>"
              [.op
                 "="
                 [.op
                    "app"
                    [.op "Head" [.name "s"],
                     .str "type"],
                  .name "mt2"],
               .op
                 "=>"
                 [.op
                    "Contains"
                    [.name "s", .name "mt1"],
                  .bind
                    (.all)
                    "i"
                    (.op
                      ".."
                      [.int 1,
                       .op "Len" [.name "s"]])
                    (.op
                      "=>"
                      [.op
                         "="
                         [.op
                            "app"
                            [.op
                               "app"
                               [.name "s", .name "i"],
                             .str "type"],
                          .name "mt1"],
                       .op
                         "<"
                         [.name "i", .int 1]])]]]])))

#print "@@ 6511 claim_PrecedesHead_11_qed"
/-- <1> QED of THEOREM \A s \in Seq(Message) : \A mt1 : \A mt2 : s # <<>> => (Precedes(s, mt1, mt2) => (Head(s)["type"] = mt2 => ~ Contains(s, mt1))) -/
def claim_PrecedesHead_11_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mt1"
    (.name "$any")
    (.bind
      (.all)
      "mt2"
      (.name "$any")
      (.op
        "=>"
        [.op "#" [.name "s", .op "<<>>" []],
         .op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .op
              "=>"
              [.op
                 "="
                 [.op
                    "app"
                    [.op "Head" [.name "s"],
                     .str "type"],
                  .name "mt2"],
               .op
                 "=>"
                 [.op
                    "Contains"
                    [.name "s", .name "mt1"],
                  .bind
                    (.all)
                    "i"
                    (.op
                      ".."
                      [.int 1,
                       .op "Len" [.name "s"]])
                    (.op
                      "=>"
                      [.op
                         "="
                         [.op
                            "app"
                            [.op
                               "app"
                               [.name "s", .name "i"],
                             .str "type"],
                          .name "mt1"],
                       .bool false])]]]])))

#print "@@ 6569 claim_PrecedesHead_1_qed"
/-- QED of THEOREM \A s \in Seq(Message) : \A mt1 : \A mt2 : s # <<>> => (Precedes(s, mt1, mt2) => (Head(s)["type"] = mt2 => ~ Contains(s, mt1))) -/
def claim_PrecedesHead_1_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mt1"
    (.name "$any")
    (.bind
      (.all)
      "mt2"
      (.name "$any")
      (.op
        "=>"
        [.op "#" [.name "s", .op "<<>>" []],
         .op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .op
              "=>"
              [.op
                 "="
                 [.op
                    "app"
                    [.op "Head" [.name "s"],
                     .str "type"],
                  .name "mt2"],
               .op
                 "=>"
                 [.op
                    "Contains"
                    [.name "s", .name "mt1"],
                  .bool false]]]])))

#print "@@ 6609 claim_PrecedesHead_qed"
/-- QED of THEOREM \A s \in Seq(Message) : \A mt1 : \A mt2 : s # <<>> => (Precedes(s, mt1, mt2) => (Head(s)["type"] = mt2 => ~ Contains(s, mt1))) -/
def claim_PrecedesHead_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mt1"
    (.name "$any")
    (.bind
      (.all)
      "mt2"
      (.name "$any")
      (.op
        "=>"
        [.op "#" [.name "s", .op "<<>>" []],
         .op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .op
              "=>"
              [.op
                 "="
                 [.op
                    "app"
                    [.op "Head" [.name "s"],
                     .str "type"],
                  .name "mt2"],
               .op
                 "~"
                 [.op
                    "Contains"
                    [.name "s", .name "mt1"]]]]])))

#print "@@ 6648 claim_AtMostOneTail"
/-- THEOREM \A s \in Seq(Message) : \A mtype : s # <<>> => (AtMostOne(s, mtype) => AtMostOne(Tail(s), mtype)) -/
def claim_AtMostOneTail : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mtype"
    (.name "$any")
    (.op
      "=>"
      [.op "#" [.name "s", .op "<<>>" []],
       .op
         "=>"
         [.op
            "AtMostOne"
            [.name "s", .name "mtype"],
          .op
            "AtMostOne"
            [.op "Tail" [.name "s"],
             .name "mtype"]]]))

#print "@@ 6671 claim_ContainsTail_11"
/-- <1>1. ASSUME ... PROVE Contains(s, mtype) /\ Head(s)["type"] # mtype -/
def claim_ContainsTail_11 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mtype"
       (.name "$any")
       (.op
         "=>"
         [.op
            "AtMostOne"
            [.name "s", .name "mtype"],
          .op
            "=>"
            [.op
               "Contains"
               [.op "Tail" [.name "s"],
                .name "mtype"],
             .op
               "/\\"
               [.op
                  "Contains"
                  [.name "s", .name "mtype"],
                .op
                  "#"
                  [.op
                     "app"
                     [.op "Head" [.name "s"],
                      .str "type"],
                   .name "mtype"]]]])])

#print "@@ 6708 claim_ContainsTail_12"
/-- <1>2. ASSUME ... PROVE Contains(Tail(s), mtype) -/
def claim_ContainsTail_12 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mtype"
       (.name "$any")
       (.op
         "=>"
         [.op
            "AtMostOne"
            [.name "s", .name "mtype"],
          .op
            "=>"
            [.op
               "Contains"
               [.name "s", .name "mtype"],
             .op
               "=>"
               [.op
                  "#"
                  [.op
                     "app"
                     [.op "Head" [.name "s"],
                      .str "type"],
                   .name "mtype"],
                .op
                  "Contains"
                  [.op "Tail" [.name "s"],
                   .name "mtype"]]]])])

#print "@@ 6745 claim_ContainsTail_qed"
/-- <1> QED of THEOREM \A s \in Seq(Message) : s # <<>> => \A mtype : AtMostOne(s, mtype) => Contains(Tail(s), mtype) <=> Contains(s, mtype) /\ Head(s)["type"] # mtype -/
def claim_ContainsTail_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mtype"
       (.name "$any")
       (.op
         "=>"
         [.op
            "AtMostOne"
            [.name "s", .name "mtype"],
          .op
            "<=>"
            [.op
               "Contains"
               [.op "Tail" [.name "s"],
                .name "mtype"],
             .op
               "/\\"
               [.op
                  "Contains"
                  [.name "s", .name "mtype"],
                .op
                  "#"
                  [.op
                     "app"
                     [.op "Head" [.name "s"],
                      .str "type"],
                   .name "mtype"]]]])])

#print "@@ 6782 claim_AtMostOneHead"
/-- THEOREM \A s \in Seq(Message) : \A mtype : AtMostOne(s, mtype) => (s # <<>> => (Head(s)["type"] = mtype => ~ Contains(Tail(s), mtype))) -/
def claim_AtMostOneHead : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mtype"
    (.name "$any")
    (.op
      "=>"
      [.op
         "AtMostOne"
         [.name "s", .name "mtype"],
       .op
         "=>"
         [.op "#" [.name "s", .op "<<>>" []],
          .op
            "=>"
            [.op
               "="
               [.op
                  "app"
                  [.op "Head" [.name "s"],
                   .str "type"],
                .name "mtype"],
             .op
               "~"
               [.op
                  "Contains"
                  [.op "Tail" [.name "s"],
                   .name "mtype"]]]]]))

#print "@@ 6816 claim_ContainsSend"
/-- THEOREM \A s \in Seq(Message) : \A mtype : \A m \in Message : Contains(Append(s, m), mtype) <=> m["type"] = mtype \/ Contains(s, mtype) -/
def claim_ContainsSend : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mtype"
    (.name "$any")
    (.bind
      (.all)
      "m"
      (.name "Message")
      (.op
        "<=>"
        [.op
           "Contains"
           [.op
              "Append"
              [.name "s", .name "m"],
            .name "mtype"],
         .op
           "\\/"
           [.op
              "="
              [.op
                 "app"
                 [.name "m", .str "type"],
               .name "mtype"],
            .op
              "Contains"
              [.name "s", .name "mtype"]]])))

#print "@@ 6850 claim_NotContainsSend"
/-- THEOREM \A s \in Seq(Message) : \A mtype : ~ Contains(s, mtype) => \A m \in Message : AtMostOne(Append(s, m), mtype) /\ (m["type"] # mtype => ~ Contains(Append(s, m), mtype)) -/
def claim_NotContainsSend : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mtype"
    (.name "$any")
    (.op
      "=>"
      [.op
         "~"
         [.op
            "Contains"
            [.name "s", .name "mtype"]],
       .bind
         (.all)
         "m"
         (.name "Message")
         (.op
           "/\\"
           [.op
              "AtMostOne"
              [.op
                 "Append"
                 [.name "s", .name "m"],
               .name "mtype"],
            .op
              "=>"
              [.op
                 "#"
                 [.op
                    "app"
                    [.name "m", .str "type"],
                  .name "mtype"],
               .op
                 "~"
                 [.op
                    "Contains"
                    [.op
                       "Append"
                       [.name "s", .name "m"],
                     .name "mtype"]]]])]))

#print "@@ 6896 claim_AtMostOneSend"
/-- THEOREM \A s \in Seq(Message) : \A mtype : AtMostOne(s, mtype) => \A m \in Message : m["type"] # mtype => AtMostOne(Append(s, m), mtype) -/
def claim_AtMostOneSend : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mtype"
    (.name "$any")
    (.op
      "=>"
      [.op
         "AtMostOne"
         [.name "s", .name "mtype"],
       .bind
         (.all)
         "m"
         (.name "Message")
         (.op
           "=>"
           [.op
              "#"
              [.op
                 "app"
                 [.name "m", .str "type"],
               .name "mtype"],
            .op
              "AtMostOne"
              [.op
                 "Append"
                 [.name "s", .name "m"],
               .name "mtype"]])]))

#print "@@ 6930 claim_PrecedesSend_11"
/-- <1>1. ASSUME ... PROVE Precedes(s, mt1, mt2) -/
def claim_PrecedesSend_11 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mt1"
    (.name "$any")
    (.bind
      (.all)
      "mt2"
      (.name "$any")
      (.bind
        (.all)
        "m"
        (.name "Message")
        (.op
          "=>"
          [.op
             "#"
             [.op
                "app"
                [.name "m", .str "type"],
              .name "mt1"],
           .op
             "=>"
             [.op
                "Precedes"
                [.op
                   "Append"
                   [.name "s", .name "m"],
                 .name "mt1",
                 .name "mt2"],
              .op
                "Precedes"
                [.name "s",
                 .name "mt1",
                 .name "mt2"]]]))))

#print "@@ 6971 claim_PrecedesSend_12"
/-- <1>2. ASSUME ... PROVE Precedes(Append(s, m), mt1, mt2) -/
def claim_PrecedesSend_12 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mt1"
    (.name "$any")
    (.bind
      (.all)
      "mt2"
      (.name "$any")
      (.bind
        (.all)
        "m"
        (.name "Message")
        (.op
          "=>"
          [.op
             "#"
             [.op
                "app"
                [.name "m", .str "type"],
              .name "mt1"],
           .op
             "=>"
             [.op
                "Precedes"
                [.name "s",
                 .name "mt1",
                 .name "mt2"],
              .op
                "Precedes"
                [.op
                   "Append"
                   [.name "s", .name "m"],
                 .name "mt1",
                 .name "mt2"]]]))))

#print "@@ 7012 claim_PrecedesSend_qed"
/-- <1> QED of THEOREM \A s \in Seq(Message) : \A mt1 : \A mt2 : \A m \in Message : m["type"] # mt1 => Precedes(Append(s, m), mt1, mt2) <=> Precedes(s, mt1, mt2) -/
def claim_PrecedesSend_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.bind
    (.all)
    "mt1"
    (.name "$any")
    (.bind
      (.all)
      "mt2"
      (.name "$any")
      (.bind
        (.all)
        "m"
        (.name "Message")
        (.op
          "=>"
          [.op
             "#"
             [.op
                "app"
                [.name "m", .str "type"],
              .name "mt1"],
           .op
             "<=>"
             [.op
                "Precedes"
                [.op
                   "Append"
                   [.name "s", .name "m"],
                 .name "mt1",
                 .name "mt2"],
              .op
                "Precedes"
                [.name "s",
                 .name "mt1",
                 .name "mt2"]]]))))

#print "@@ 7053 claim_PrecedesTail_1"
/-- <1>. SUFFICES i < j -/
def claim_PrecedesTail_1 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .op
              "=>"
              [.bind
                 (.all)
                 "i"
                 (.op
                   ".."
                   [.int 1,
                    .op
                      "Len"
                      [.op "Tail" [.name "s"]]])
                 (.bind
                   (.all)
                   "j"
                   (.op
                     ".."
                     [.int 1,
                      .op
                        "Len"
                        [.op "Tail" [.name "s"]]])
                   (.op
                     "=>"
                     [.op
                        "="
                        [.op
                           "app"
                           [.op
                              "app"
                              [.op "Tail" [.name "s"],
                               .name "i"],
                            .str "type"],
                         .name "mt1"],
                      .op
                        "=>"
                        [.op
                           "="
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.op "Tail" [.name "s"],
                                  .name "j"],
                               .str "type"],
                            .name "mt2"],
                         .op
                           "<"
                           [.name "i", .name "j"]]])),
               .op
                 "Precedes"
                 [.op "Tail" [.name "s"],
                  .name "mt1",
                  .name "mt2"]]]))])

#print "@@ 7130 claim_PrecedesTail_11"
/-- <1>1. i + 1 \in 1 .. Len(s) /\ s[i + 1]["type"] = mt1 /\ (j + 1 \in 1 .. Len(s) /\ s[j + 1]["type"] = mt2) -/
def claim_PrecedesTail_11 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .bind
              (.all)
              "i"
              (.op
                ".."
                [.int 1,
                 .op
                   "Len"
                   [.op "Tail" [.name "s"]]])
              (.bind
                (.all)
                "j"
                (.op
                  ".."
                  [.int 1,
                   .op
                     "Len"
                     [.op "Tail" [.name "s"]]])
                (.op
                  "=>"
                  [.op
                     "="
                     [.op
                        "app"
                        [.op
                           "app"
                           [.op "Tail" [.name "s"],
                            .name "i"],
                         .str "type"],
                      .name "mt1"],
                   .op
                     "=>"
                     [.op
                        "="
                        [.op
                           "app"
                           [.op
                              "app"
                              [.op "Tail" [.name "s"],
                               .name "j"],
                            .str "type"],
                         .name "mt2"],
                      .op
                        "/\\"
                        [.op
                           "/\\"
                           [.op
                              "\\in"
                              [.op
                                 "+"
                                 [.name "i", .int 1],
                               .op
                                 ".."
                                 [.int 1,
                                  .op "Len" [.name "s"]]],
                            .op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "s",
                                     .op
                                       "+"
                                       [.name "i", .int 1]],
                                  .str "type"],
                               .name "mt1"]],
                         .op
                           "/\\"
                           [.op
                              "\\in"
                              [.op
                                 "+"
                                 [.name "j", .int 1],
                               .op
                                 ".."
                                 [.int 1,
                                  .op "Len" [.name "s"]]],
                            .op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "s",
                                     .op
                                       "+"
                                       [.name "j", .int 1]],
                                  .str "type"],
                               .name "mt2"]]]]]))]))])

#print "@@ 7245 claim_PrecedesTail_12"
/-- <1>2. i + 1 < j + 1 -/
def claim_PrecedesTail_12 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .bind
              (.all)
              "i"
              (.op
                ".."
                [.int 1,
                 .op
                   "Len"
                   [.op "Tail" [.name "s"]]])
              (.bind
                (.all)
                "j"
                (.op
                  ".."
                  [.int 1,
                   .op
                     "Len"
                     [.op "Tail" [.name "s"]]])
                (.op
                  "=>"
                  [.op
                     "="
                     [.op
                        "app"
                        [.op
                           "app"
                           [.op "Tail" [.name "s"],
                            .name "i"],
                         .str "type"],
                      .name "mt1"],
                   .op
                     "=>"
                     [.op
                        "="
                        [.op
                           "app"
                           [.op
                              "app"
                              [.op "Tail" [.name "s"],
                               .name "j"],
                            .str "type"],
                         .name "mt2"],
                      .op
                        "<"
                        [.op
                           "+"
                           [.name "i", .int 1],
                         .op
                           "+"
                           [.name "j", .int 1]]]]))]))])

#print "@@ 7320 claim_PrecedesTail_1_qed"
/-- <1> QED of THEOREM \A s \in Seq(Message) : s # <<>> => \A mt1 : \A mt2 : Precedes(s, mt1, mt2) => Precedes(Tail(s), mt1, mt2) -/
def claim_PrecedesTail_1_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .bind
              (.all)
              "i"
              (.op
                ".."
                [.int 1,
                 .op
                   "Len"
                   [.op "Tail" [.name "s"]]])
              (.bind
                (.all)
                "j"
                (.op
                  ".."
                  [.int 1,
                   .op
                     "Len"
                     [.op "Tail" [.name "s"]]])
                (.op
                  "=>"
                  [.op
                     "="
                     [.op
                        "app"
                        [.op
                           "app"
                           [.op "Tail" [.name "s"],
                            .name "i"],
                         .str "type"],
                      .name "mt1"],
                   .op
                     "=>"
                     [.op
                        "="
                        [.op
                           "app"
                           [.op
                              "app"
                              [.op "Tail" [.name "s"],
                               .name "j"],
                            .str "type"],
                         .name "mt2"],
                      .op
                        "<"
                        [.name "i", .name "j"]]]))]))])

#print "@@ 7390 claim_PrecedesTail_qed"
/-- QED of THEOREM \A s \in Seq(Message) : s # <<>> => \A mt1 : \A mt2 : Precedes(s, mt1, mt2) => Precedes(Tail(s), mt1, mt2) -/
def claim_PrecedesTail_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "Precedes"
              [.name "s",
               .name "mt1",
               .name "mt2"],
            .op
              "Precedes"
              [.op "Tail" [.name "s"],
               .name "mt1",
               .name "mt2"]]))])

#print "@@ 7420 claim_PrecedesInTail_1"
/-- <1>. SUFFICES i < j -/
def claim_PrecedesInTail_1 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "#"
              [.name "mt1", .name "mt2"],
            .op
              "=>"
              [.op
                 "\\/"
                 [.op
                    "="
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .name "mt1"],
                  .op
                    "\\notin"
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .op
                       "{}"
                       [.name "mt1", .name "mt2"]]],
               .op
                 "=>"
                 [.op
                    "Precedes"
                    [.op "Tail" [.name "s"],
                     .name "mt1",
                     .name "mt2"],
                  .op
                    "=>"
                    [.bind
                       (.all)
                       "i"
                       (.op
                         ".."
                         [.int 1,
                          .op "Len" [.name "s"]])
                       (.bind
                         (.all)
                         "j"
                         (.op
                           ".."
                           [.int 1,
                            .op "Len" [.name "s"]])
                         (.op
                           "=>"
                           [.op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "s", .name "i"],
                                  .str "type"],
                               .name "mt1"],
                            .op
                              "=>"
                              [.op
                                 "="
                                 [.op
                                    "app"
                                    [.op
                                       "app"
                                       [.name "s", .name "j"],
                                     .str "type"],
                                  .name "mt2"],
                               .op
                                 "<"
                                 [.name "i", .name "j"]]])),
                     .op
                       "Precedes"
                       [.name "s",
                        .name "mt1",
                        .name "mt2"]]]]]))])

#print "@@ 7516 claim_PrecedesInTail_11"
/-- <1>1. CASE i = 1 -/
def claim_PrecedesInTail_11 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "#"
              [.name "mt1", .name "mt2"],
            .op
              "=>"
              [.op
                 "\\/"
                 [.op
                    "="
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .name "mt1"],
                  .op
                    "\\notin"
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .op
                       "{}"
                       [.name "mt1", .name "mt2"]]],
               .op
                 "=>"
                 [.op
                    "Precedes"
                    [.op "Tail" [.name "s"],
                     .name "mt1",
                     .name "mt2"],
                  .bind
                    (.all)
                    "i"
                    (.op
                      ".."
                      [.int 1,
                       .op "Len" [.name "s"]])
                    (.bind
                      (.all)
                      "j"
                      (.op
                        ".."
                        [.int 1,
                         .op "Len" [.name "s"]])
                      (.op
                        "=>"
                        [.op
                           "="
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "s", .name "i"],
                               .str "type"],
                            .name "mt1"],
                         .op
                           "=>"
                           [.op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "s", .name "j"],
                                  .str "type"],
                               .name "mt2"],
                            .op
                              "=>"
                              [.op
                                 "="
                                 [.name "i", .int 1],
                               .op
                                 "<"
                                 [.name "i",
                                  .name "j"]]]]))]]]))])

#print "@@ 7611 claim_PrecedesInTail_12_21"
/-- <2>1. i - 1 \in 1 .. Len(Tail(s)) /\ Tail(s)[i - 1]["type"] = mt1 /\ j - 1 \in 1 .. Len(Tail(s)) /\ Tail(s)[j - 1]["type"] = mt2 -/
def claim_PrecedesInTail_12_21 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "#"
              [.name "mt1", .name "mt2"],
            .op
              "=>"
              [.op
                 "\\/"
                 [.op
                    "="
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .name "mt1"],
                  .op
                    "\\notin"
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .op
                       "{}"
                       [.name "mt1", .name "mt2"]]],
               .op
                 "=>"
                 [.op
                    "Precedes"
                    [.op "Tail" [.name "s"],
                     .name "mt1",
                     .name "mt2"],
                  .bind
                    (.all)
                    "i"
                    (.op
                      ".."
                      [.int 1,
                       .op "Len" [.name "s"]])
                    (.bind
                      (.all)
                      "j"
                      (.op
                        ".."
                        [.int 1,
                         .op "Len" [.name "s"]])
                      (.op
                        "=>"
                        [.op
                           "="
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "s", .name "i"],
                               .str "type"],
                            .name "mt1"],
                         .op
                           "=>"
                           [.op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "s", .name "j"],
                                  .str "type"],
                               .name "mt2"],
                            .op
                              "=>"
                              [.op
                                 ">"
                                 [.name "i", .int 1],
                               .op
                                 "/\\"
                                 [.op
                                    "/\\"
                                    [.op
                                       "/\\"
                                       [.op
                                          "\\in"
                                          [.op
                                             "-"
                                             [.name "i",
                                              .int 1],
                                           .op
                                             ".."
                                             [.int 1,
                                              .op
                                                "Len"
                                                [.op
                                                   "Tail"
                                                   [.name "s"]]]],
                                        .op
                                          "="
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.op
                                                   "Tail"
                                                   [.name "s"],
                                                 .op
                                                   "-"
                                                   [.name "i",
                                                    .int 1]],
                                              .str "type"],
                                           .name "mt1"]],
                                     .op
                                       "\\in"
                                       [.op
                                          "-"
                                          [.name "j", .int 1],
                                        .op
                                          ".."
                                          [.int 1,
                                           .op
                                             "Len"
                                             [.op
                                                "Tail"
                                                [.name "s"]]]]],
                                  .op
                                    "="
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.op
                                             "Tail"
                                             [.name "s"],
                                           .op
                                             "-"
                                             [.name "j",
                                              .int 1]],
                                        .str "type"],
                                     .name "mt2"]]]]]))]]]))])

#print "@@ 7765 claim_PrecedesInTail_12_qed"
/-- <2> QED of <1>2. CASE i > 1 -/
def claim_PrecedesInTail_12_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "#"
              [.name "mt1", .name "mt2"],
            .op
              "=>"
              [.op
                 "\\/"
                 [.op
                    "="
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .name "mt1"],
                  .op
                    "\\notin"
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .op
                       "{}"
                       [.name "mt1", .name "mt2"]]],
               .op
                 "=>"
                 [.op
                    "Precedes"
                    [.op "Tail" [.name "s"],
                     .name "mt1",
                     .name "mt2"],
                  .bind
                    (.all)
                    "i"
                    (.op
                      ".."
                      [.int 1,
                       .op "Len" [.name "s"]])
                    (.bind
                      (.all)
                      "j"
                      (.op
                        ".."
                        [.int 1,
                         .op "Len" [.name "s"]])
                      (.op
                        "=>"
                        [.op
                           "="
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "s", .name "i"],
                               .str "type"],
                            .name "mt1"],
                         .op
                           "=>"
                           [.op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "s", .name "j"],
                                  .str "type"],
                               .name "mt2"],
                            .op
                              "=>"
                              [.op
                                 ">"
                                 [.name "i", .int 1],
                               .op
                                 "<"
                                 [.name "i",
                                  .name "j"]]]]))]]]))])

#print "@@ 7860 claim_PrecedesInTail_1_qed"
/-- <1> QED of THEOREM \A s \in Seq(Message) : s # <<>> => \A mt1 : \A mt2 : mt1 # mt2 => (Head(s)["type"] = mt1 \/ Head(s)["type"] \notin {mt1, mt2} => (Precedes(Tail(s), mt1, mt2) => Precedes(s, mt1, mt2))) -/
def claim_PrecedesInTail_1_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "#"
              [.name "mt1", .name "mt2"],
            .op
              "=>"
              [.op
                 "\\/"
                 [.op
                    "="
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .name "mt1"],
                  .op
                    "\\notin"
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .op
                       "{}"
                       [.name "mt1", .name "mt2"]]],
               .op
                 "=>"
                 [.op
                    "Precedes"
                    [.op "Tail" [.name "s"],
                     .name "mt1",
                     .name "mt2"],
                  .bind
                    (.all)
                    "i"
                    (.op
                      ".."
                      [.int 1,
                       .op "Len" [.name "s"]])
                    (.bind
                      (.all)
                      "j"
                      (.op
                        ".."
                        [.int 1,
                         .op "Len" [.name "s"]])
                      (.op
                        "=>"
                        [.op
                           "="
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "s", .name "i"],
                               .str "type"],
                            .name "mt1"],
                         .op
                           "=>"
                           [.op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "s", .name "j"],
                                  .str "type"],
                               .name "mt2"],
                            .op
                              "<"
                              [.name "i", .name "j"]]]))]]]))])

#print "@@ 7949 claim_PrecedesInTail_qed"
/-- QED of THEOREM \A s \in Seq(Message) : s # <<>> => \A mt1 : \A mt2 : mt1 # mt2 => (Head(s)["type"] = mt1 \/ Head(s)["type"] \notin {mt1, mt2} => (Precedes(Tail(s), mt1, mt2) => Precedes(s, mt1, mt2))) -/
def claim_PrecedesInTail_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "#" [.name "s", .op "<<>>" []],
     .bind
       (.all)
       "mt1"
       (.name "$any")
       (.bind
         (.all)
         "mt2"
         (.name "$any")
         (.op
           "=>"
           [.op
              "#"
              [.name "mt1", .name "mt2"],
            .op
              "=>"
              [.op
                 "\\/"
                 [.op
                    "="
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .name "mt1"],
                  .op
                    "\\notin"
                    [.op
                       "app"
                       [.op "Head" [.name "s"],
                        .str "type"],
                     .op
                       "{}"
                       [.name "mt1", .name "mt2"]]],
               .op
                 "=>"
                 [.op
                    "Precedes"
                    [.op "Tail" [.name "s"],
                     .name "mt1",
                     .name "mt2"],
                  .op
                    "Precedes"
                    [.name "s",
                     .name "mt1",
                     .name "mt2"]]]]))])

#print "@@ 8004 claim_BasicInvariant_11"
/-- <1>1. Init => BasicInv -/
def claim_BasicInvariant_11 : Expr :=
  .op "=>" [.name "Init", .name "BasicInv"]

#print "@@ 8008 claim_BasicInvariant_12_2"
/-- <2>. SUFFICES BasicInv' -/
def claim_BasicInvariant_12_2 : Expr :=
  .op
  "=>"
  [.op
     "=>"
     [.name "TypeOK",
      .op
        "=>"
        [.name "BasicInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .op "'" [.name "BasicInv"]]]],
   .op
     "=>"
     [.op
        "/\\"
        [.op
           "/\\"
           [.name "TypeOK", .name "BasicInv"],
         .op
           "[A]_"
           [.name "Next", .name "vars"]],
      .op "'" [.name "BasicInv"]]]

#print "@@ 8036 claim_BasicInvariant_12_21_31"
/-- <3>1. req[n][n] = 0 /\ req' = [req EXCEPT ![n][n] = clock[n]] /\ network' = [network EXCEPT ![n] = Broadcast(n, ReqMessage(clock[n]))] /\ ack' = [ack EXCEPT ![n] = {n}] /\ crit' = crit -/
def claim_BasicInvariant_12_21_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .op
                "/\\"
                [.op
                   "/\\"
                   [.op
                      "/\\"
                      [.op
                         "/\\"
                         [.op
                            "="
                            [.op
                               "app"
                               [.op
                                  "app"
                                  [.name "req", .name "n"],
                                .name "n"],
                             .int 0],
                          .op
                            "="
                            [.op "'" [.name "req"],
                             .except
                               (.name "req")
                               [([.name "n", .name "n"],
                                 .op
                                   "app"
                                   [.name "clock",
                                    .name "n"])]]],
                       .op
                         "="
                         [.op "'" [.name "network"],
                          .except
                            (.name "network")
                            [([.name "n"],
                              .op
                                "Broadcast"
                                [.name "n",
                                 .op
                                   "ReqMessage"
                                   [.op
                                      "app"
                                      [.name "clock",
                                       .name "n"]]])]]],
                    .op
                      "="
                      [.op "'" [.name "ack"],
                       .except
                         (.name "ack")
                         [([.name "n"],
                           .op "{}" [.name "n"])]]],
                 .op
                   "="
                   [.op "'" [.name "crit"],
                    .name "crit"]]])]]]

#print "@@ 8110 claim_BasicInvariant_12_21_3"
/-- <3>. ReqMessage(clock[n]) \in Message /\ ReqMessage(clock[n])["type"] = "req" -/
def claim_BasicInvariant_12_21_3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .op
                "/\\"
                [.op
                   "\\in"
                   [.op
                      "ReqMessage"
                      [.op
                         "app"
                         [.name "clock", .name "n"]],
                    .name "Message"],
                 .op
                   "="
                   [.op
                      "app"
                      [.op
                         "ReqMessage"
                         [.op
                            "app"
                            [.name "clock", .name "n"]],
                       .str "type"],
                    .str "req"]]])]]]

#print "@@ 8152 claim_BasicInvariant_12_21_3a"
/-- <3>a. ~ req[n][n] > 0 -/
def claim_BasicInvariant_12_21_3a : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .op
                "~"
                [.op
                   ">"
                   [.op
                      "app"
                      [.op
                         "app"
                         [.name "req", .name "n"],
                       .name "n"],
                    .int 0]]])]]]

#print "@@ 8184 claim_BasicInvariant_12_21_32"
/-- <3>2. n \notin crit /\ \A q \in Proc : ~ Contains(network[n][q], "req") /\ ~ Contains(network[q][n], "ack") -/
def claim_BasicInvariant_12_21_32 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .op
                "/\\"
                [.op
                   "\\notin"
                   [.name "n", .name "crit"],
                 .bind
                   (.all)
                   "q"
                   (.name "Proc")
                   (.op
                     "/\\"
                     [.op
                        "~"
                        [.op
                           "Contains"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "network", .name "n"],
                               .name "q"],
                            .str "req"]],
                      .op
                        "~"
                        [.op
                           "Contains"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "network", .name "q"],
                               .name "n"],
                            .str "ack"]]])]])]]]

#print "@@ 8238 claim_BasicInvariant_12_21_33"
/-- <3>3. ASSUME ... PROVE NetworkInv(p, q)' -/
def claim_BasicInvariant_12_21_33 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.bind
                  (.all)
                  "q"
                  (.name "Proc")
                  (.op
                    "'"
                    [.op
                       "NetworkInv"
                       [.name "p", .name "q"]]))])]]]

#print "@@ 8272 claim_BasicInvariant_12_21_34_41_5"
/-- <5>. req'[p][p] > 0 /\ p \in ack'[p] /\ p \notin crit' -/
def claim_BasicInvariant_12_21_34_41_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "="
                     [.name "p", .name "n"],
                   .op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           ">"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.op "'" [.name "req"],
                                  .name "p"],
                               .name "p"],
                            .int 0],
                         .op
                           "\\in"
                           [.name "p",
                            .op
                              "app"
                              [.op "'" [.name "ack"],
                               .name "p"]]],
                      .op
                        "\\notin"
                        [.name "p",
                         .op "'" [.name "crit"]]]])])]]]

#print "@@ 8327 claim_BasicInvariant_12_21_34_41_5_u2"
/-- <5>. ~ Contains(network'[p][n], "req") /\ ~ Contains(network'[n][p], "ack") /\ ~ Contains(network'[p][n], "rel") -/
def claim_BasicInvariant_12_21_34_41_5_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "="
                     [.name "p", .name "n"],
                   .op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "~"
                           [.op
                              "Contains"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.op "'" [.name "network"],
                                     .name "p"],
                                  .name "n"],
                               .str "req"]],
                         .op
                           "~"
                           [.op
                              "Contains"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.op "'" [.name "network"],
                                     .name "n"],
                                  .name "p"],
                               .str "ack"]]],
                      .op
                        "~"
                        [.op
                           "Contains"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.op "'" [.name "network"],
                                  .name "p"],
                               .name "n"],
                            .str "rel"]]]])])]]]

#print "@@ 8397 claim_BasicInvariant_12_21_34_41_5_u3"
/-- <5>. ASSUME ... PROVE q \notin ack'[p] /\ Contains(network'[p][q], "req") /\ ~ Contains(network'[q][p], "ack") -/
def claim_BasicInvariant_12_21_34_41_5_u3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "="
                     [.name "p", .name "n"],
                   .bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "n"]])
                     (.op
                       "/\\"
                       [.op
                          "/\\"
                          [.op
                             "\\notin"
                             [.name "q",
                              .op
                                "app"
                                [.op "'" [.name "ack"],
                                 .name "p"]],
                           .op
                             "Contains"
                             [.op
                                "app"
                                [.op
                                   "app"
                                   [.op "'" [.name "network"],
                                    .name "p"],
                                 .name "q"],
                              .str "req"]],
                        .op
                          "~"
                          [.op
                             "Contains"
                             [.op
                                "app"
                                [.op
                                   "app"
                                   [.op "'" [.name "network"],
                                    .name "q"],
                                 .name "p"],
                              .str "ack"]]])])])]]]

#print "@@ 8467 claim_BasicInvariant_12_21_34_41_5_u4"
/-- <5>. \A q \in Proc \ {n} : Precedes(network[p][q], "rel", "req") -/
def claim_BasicInvariant_12_21_34_41_5_u4 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "="
                     [.name "p", .name "n"],
                   .bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "n"]])
                     (.op
                       "Precedes"
                       [.op
                          "app"
                          [.op
                             "app"
                             [.name "network", .name "p"],
                           .name "q"],
                        .str "rel",
                        .str "req"])])])]]]

#print "@@ 8514 claim_BasicInvariant_12_21_34_41_5_u5"
/-- <5>. \A q \in Proc \ {n} : Precedes(network'[p][q], "rel", "req") -/
def claim_BasicInvariant_12_21_34_41_5_u5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "="
                     [.name "p", .name "n"],
                   .bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "n"]])
                     (.op
                       "Precedes"
                       [.op
                          "app"
                          [.op
                             "app"
                             [.op "'" [.name "network"],
                              .name "p"],
                           .name "q"],
                        .str "rel",
                        .str "req"])])])]]]

#print "@@ 8562 claim_BasicInvariant_12_21_34_41_qed"
/-- <5> QED of <4>1. CASE p = n -/
def claim_BasicInvariant_12_21_34_41_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "="
                     [.name "p", .name "n"],
                   .op
                     "'"
                     [.op "CommInv" [.name "p"]]])])]]]

#print "@@ 8595 claim_BasicInvariant_12_21_34_42_5"
/-- <5>. CommInv(p) -/
def claim_BasicInvariant_12_21_34_42_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .op "CommInv" [.name "p"]])])]]]

#print "@@ 8626 claim_BasicInvariant_12_21_34_42_5_u2"
/-- <5>. UNCHANGED <<req[p][p], ack[p], crit>> -/
def claim_BasicInvariant_12_21_34_42_5_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .op
                     "UNCHANGED"
                     [.op
                        "<<>>"
                        [.op
                           "app"
                           [.op
                              "app"
                              [.name "req", .name "p"],
                            .name "p"],
                         .op
                           "app"
                           [.name "ack", .name "p"],
                         .name "crit"]]])])]]]

#print "@@ 8670 claim_BasicInvariant_12_21_34_42_5_u3"
/-- <5>. \A q \in Proc : UNCHANGED network[p][q] -/
def claim_BasicInvariant_12_21_34_42_5_u3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .bind
                     (.all)
                     "q"
                     (.name "Proc")
                     (.op
                       "UNCHANGED"
                       [.op
                          "app"
                          [.op
                             "app"
                             [.name "network", .name "p"],
                           .name "q"]])])])]]]

#print "@@ 8712 claim_BasicInvariant_12_21_34_42_5_u4"
/-- <5>. \A q \in Proc \ {n} : UNCHANGED network[q][p] -/
def claim_BasicInvariant_12_21_34_42_5_u4 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "n"]])
                     (.op
                       "UNCHANGED"
                       [.op
                          "app"
                          [.op
                             "app"
                             [.name "network", .name "q"],
                           .name "p"]])])])]]]

#print "@@ 8757 claim_BasicInvariant_12_21_34_42_5_u5"
/-- <5>. p = n => UNCHANGED network[n][p] -/
def claim_BasicInvariant_12_21_34_42_5_u5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .op
                     "=>"
                     [.op
                        "="
                        [.name "p", .name "n"],
                      .op
                        "UNCHANGED"
                        [.op
                           "app"
                           [.op
                              "app"
                              [.name "network", .name "n"],
                            .name "p"]]]])])]]]

#print "@@ 8800 claim_BasicInvariant_12_21_34_42_5_u6"
/-- <5>. n # p => Contains(network'[n][p], "ack") <=> Contains(network[n][p], "ack") -/
def claim_BasicInvariant_12_21_34_42_5_u6 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .op
                     "=>"
                     [.op
                        "#"
                        [.name "n", .name "p"],
                      .op
                        "<=>"
                        [.op
                           "Contains"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.op "'" [.name "network"],
                                  .name "n"],
                               .name "p"],
                            .str "ack"],
                         .op
                           "Contains"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "network", .name "n"],
                               .name "p"],
                            .str "ack"]]]])])]]]

#print "@@ 8856 claim_BasicInvariant_12_21_34_42_qed"
/-- <5> QED of <4>2. CASE p # n -/
def claim_BasicInvariant_12_21_34_42_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .op
                     "'"
                     [.op "CommInv" [.name "p"]]])])]]]

#print "@@ 8889 claim_BasicInvariant_12_21_34_qed"
/-- <4> QED of <3>4. ASSUME ... PROVE CommInv(p)' -/
def claim_BasicInvariant_12_21_34_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "'"
                  [.op "CommInv" [.name "p"]])])]]]

#print "@@ 8917 claim_BasicInvariant_12_21_qed"
/-- <3> QED of <2>1. ASSUME ... PROVE BasicInv' -/
def claim_BasicInvariant_12_21_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Request" [.name "n"],
              .op "'" [.name "BasicInv"]])]]]

#print "@@ 8939 claim_BasicInvariant_12_22"
/-- <2>2. ASSUME ... PROVE BasicInv' -/
def claim_BasicInvariant_12_22 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Enter" [.name "n"],
              .op "'" [.name "BasicInv"]])]]]

#print "@@ 8961 claim_BasicInvariant_12_23_31"
/-- <3>1. (req[n][n] > 0 /\ ack[n] = Proc /\ \A q \in Proc : ~ Contains(network[n][q], "req") /\ ~ Contains(network[q][n], "ack") /\ ~ Contains(network[n][q], "rel")) /\ network' = [network EXCEPT ![n] = [q \in Proc |-> IF n = q THEN network[n][q] ELSE Append(network[n][q], RelMessage)]] /\ crit' = crit \ {n} /\ req' = [req EXCEPT ![n][n] = 0] /\ ack' = [ack EXCEPT ![n] = {}] /\ clock' = clock -/
def claim_BasicInvariant_12_23_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .op
                "/\\"
                [.op
                   "/\\"
                   [.op
                      "/\\"
                      [.op
                         "/\\"
                         [.op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     ">"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "req",
                                            .name "n"],
                                         .name "n"],
                                      .int 0],
                                   .op
                                     "="
                                     [.op
                                        "app"
                                        [.name "ack",
                                         .name "n"],
                                      .name "Proc"]],
                                .bind
                                  (.all)
                                  "q"
                                  (.name "Proc")
                                  (.op
                                    "/\\"
                                    [.op
                                       "/\\"
                                       [.op
                                          "~"
                                          [.op
                                             "Contains"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "n"],
                                                 .name "q"],
                                              .str "req"]],
                                        .op
                                          "~"
                                          [.op
                                             "Contains"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "n"],
                                              .str "ack"]]],
                                     .op
                                       "~"
                                       [.op
                                          "Contains"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "n"],
                                              .name "q"],
                                           .str "rel"]]])],
                             .op
                               "="
                               [.op "'" [.name "network"],
                                .except
                                  (.name "network")
                                  [([.name "n"],
                                    .bind
                                      (.fcn)
                                      "q"
                                      (.name "Proc")
                                      (.op
                                        "IF"
                                        [.op
                                           "="
                                           [.name "n",
                                            .name "q"],
                                         .op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "n"],
                                            .name "q"],
                                         .op
                                           "Append"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "n"],
                                               .name "q"],
                                            .name "RelMessage"]]))]]],
                          .op
                            "="
                            [.op "'" [.name "crit"],
                             .op
                               "\\"
                               [.name "crit",
                                .op "{}" [.name "n"]]]],
                       .op
                         "="
                         [.op "'" [.name "req"],
                          .except
                            (.name "req")
                            [([.name "n", .name "n"],
                              .int 0)]]],
                    .op
                      "="
                      [.op "'" [.name "ack"],
                       .except
                         (.name "ack")
                         [([.name "n"], .op "{}" [])]]],
                 .op
                   "="
                   [.op "'" [.name "clock"],
                    .name "clock"]]])]]]

#print "@@ 9114 claim_BasicInvariant_12_23_3"
/-- <3>. RelMessage \in Message /\ RelMessage["type"] = "rel" -/
def claim_BasicInvariant_12_23_3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .op
                "/\\"
                [.op
                   "\\in"
                   [.name "RelMessage", .name "Message"],
                 .op
                   "="
                   [.op
                      "app"
                      [.name "RelMessage", .str "type"],
                    .str "rel"]]])]]]

#print "@@ 9146 claim_BasicInvariant_12_23_32_41_5"
/-- <5>. AtMostOne(network'[p][q], "req") /\ AtMostOne(network'[p][q], "rel") -/
def claim_BasicInvariant_12_23_32_41_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.bind
                  (.all)
                  "q"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .op
                       "/\\"
                       [.op
                          "AtMostOne"
                          [.op
                             "app"
                             [.op
                                "app"
                                [.op "'" [.name "network"],
                                 .name "p"],
                              .name "q"],
                           .str "req"],
                        .op
                          "AtMostOne"
                          [.op
                             "app"
                             [.op
                                "app"
                                [.op "'" [.name "network"],
                                 .name "p"],
                              .name "q"],
                           .str "rel"]]]))])]]]

#print "@@ 9202 claim_BasicInvariant_12_23_32_41_5_u2"
/-- <5>. AtMostOne(network[p][q], "ack") -/
def claim_BasicInvariant_12_23_32_41_5_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.bind
                  (.all)
                  "q"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .op
                       "AtMostOne"
                       [.op
                          "app"
                          [.op
                             "app"
                             [.name "network", .name "p"],
                           .name "q"],
                        .str "ack"]]))])]]]

#print "@@ 9245 claim_BasicInvariant_12_23_32_41_5_u3"
/-- <5>. AtMostOne(network'[p][q], "ack") -/
def claim_BasicInvariant_12_23_32_41_5_u3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.bind
                  (.all)
                  "q"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .op
                       "AtMostOne"
                       [.op
                          "app"
                          [.op
                             "app"
                             [.op "'" [.name "network"],
                              .name "p"],
                           .name "q"],
                        .str "ack"]]))])]]]

#print "@@ 9289 claim_BasicInvariant_12_23_32_41_5_u4"
/-- <5>. network'[p][p] = <<>> -/
def claim_BasicInvariant_12_23_32_41_5_u4 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.bind
                  (.all)
                  "q"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .op
                       "="
                       [.op
                          "app"
                          [.op
                             "app"
                             [.op "'" [.name "network"],
                              .name "p"],
                           .name "p"],
                        .op "<<>>" []]]))])]]]

#print "@@ 9333 claim_BasicInvariant_12_23_32_41_qed"
/-- <5> QED of <4>1. CASE p = n -/
def claim_BasicInvariant_12_23_32_41_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.bind
                  (.all)
                  "q"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .op
                       "'"
                       [.op
                          "NetworkInv"
                          [.name "p", .name "q"]]]))])]]]

#print "@@ 9372 claim_BasicInvariant_12_23_32_42"
/-- <4>2. CASE p # n -/
def claim_BasicInvariant_12_23_32_42 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.bind
                  (.all)
                  "q"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "#"
                       [.name "p", .name "n"],
                     .op
                       "'"
                       [.op
                          "NetworkInv"
                          [.name "p", .name "q"]]]))])]]]

#print "@@ 9411 claim_BasicInvariant_12_23_32_qed"
/-- <4> QED of <3>2. ASSUME ... PROVE NetworkInv(p, q)' -/
def claim_BasicInvariant_12_23_32_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.bind
                  (.all)
                  "q"
                  (.name "Proc")
                  (.op
                    "'"
                    [.op
                       "NetworkInv"
                       [.name "p", .name "q"]]))])]]]

#print "@@ 9445 claim_BasicInvariant_12_23_33_41"
/-- <4>1. CASE p = n -/
def claim_BasicInvariant_12_23_33_41 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "="
                     [.name "p", .name "n"],
                   .op
                     "'"
                     [.op "CommInv" [.name "p"]]])])]]]

#print "@@ 9478 claim_BasicInvariant_12_23_33_42_5"
/-- <5>. req'[p][p] = req[p][p] /\ ack'[p] = ack[p] /\ (p \in crit' <=> p \in crit) /\ \A q \in Proc : network'[p][q] = network[p][q] -/
def claim_BasicInvariant_12_23_33_42_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "/\\"
                           [.op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.op "'" [.name "req"],
                                     .name "p"],
                                  .name "p"],
                               .op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "req", .name "p"],
                                  .name "p"]],
                            .op
                              "="
                              [.op
                                 "app"
                                 [.op "'" [.name "ack"],
                                  .name "p"],
                               .op
                                 "app"
                                 [.name "ack", .name "p"]]],
                         .op
                           "<=>"
                           [.op
                              "\\in"
                              [.name "p",
                               .op "'" [.name "crit"]],
                            .op
                              "\\in"
                              [.name "p", .name "crit"]]],
                      .bind
                        (.all)
                        "q"
                        (.name "Proc")
                        (.op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.op "'" [.name "network"],
                                 .name "p"],
                              .name "q"],
                           .op
                             "app"
                             [.op
                                "app"
                                [.name "network", .name "p"],
                              .name "q"]])]])])]]]

#print "@@ 9566 claim_BasicInvariant_12_23_33_42_5_u2_61"
/-- <6>1. CASE n = q -/
def claim_BasicInvariant_12_23_33_42_5_u2_61 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .bind
                     (.all)
                     "q"
                     (.name "Proc")
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "n", .name "q"],
                        .op
                          "<=>"
                          [.op
                             "Contains"
                             [.op
                                "app"
                                [.op
                                   "app"
                                   [.op "'" [.name "network"],
                                    .name "q"],
                                 .name "p"],
                              .str "ack"],
                           .op
                             "Contains"
                             [.op
                                "app"
                                [.op
                                   "app"
                                   [.name "network", .name "q"],
                                 .name "p"],
                              .str "ack"]]])])])]]]

#print "@@ 9626 claim_BasicInvariant_12_23_33_42_5_u2_62"
/-- <6>2. CASE n # q -/
def claim_BasicInvariant_12_23_33_42_5_u2_62 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .bind
                     (.all)
                     "q"
                     (.name "Proc")
                     (.op
                       "=>"
                       [.op
                          "#"
                          [.name "n", .name "q"],
                        .op
                          "<=>"
                          [.op
                             "Contains"
                             [.op
                                "app"
                                [.op
                                   "app"
                                   [.op "'" [.name "network"],
                                    .name "q"],
                                 .name "p"],
                              .str "ack"],
                           .op
                             "Contains"
                             [.op
                                "app"
                                [.op
                                   "app"
                                   [.name "network", .name "q"],
                                 .name "p"],
                              .str "ack"]]])])])]]]

#print "@@ 9686 claim_BasicInvariant_12_23_33_42_5_u2_qed"
/-- <6> QED of <5>. ASSUME ... PROVE Contains(network'[q][p], "ack") <=> Contains(network[q][p], "ack") -/
def claim_BasicInvariant_12_23_33_42_5_u2_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .bind
                     (.all)
                     "q"
                     (.name "Proc")
                     (.op
                       "<=>"
                       [.op
                          "Contains"
                          [.op
                             "app"
                             [.op
                                "app"
                                [.op "'" [.name "network"],
                                 .name "q"],
                              .name "p"],
                           .str "ack"],
                        .op
                          "Contains"
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "network", .name "q"],
                              .name "p"],
                           .str "ack"]])])])]]]

#print "@@ 9741 claim_BasicInvariant_12_23_33_42_qed"
/-- <5> QED of <4>2. CASE p # n -/
def claim_BasicInvariant_12_23_33_42_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "n"],
                   .op
                     "'"
                     [.op "CommInv" [.name "p"]]])])]]]

#print "@@ 9774 claim_BasicInvariant_12_23_33_qed"
/-- <4> QED of <3>3. ASSUME ... PROVE CommInv(p)' -/
def claim_BasicInvariant_12_23_33_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .bind
                (.all)
                "p"
                (.name "Proc")
                (.op
                  "'"
                  [.op "CommInv" [.name "p"]])])]]]

#print "@@ 9802 claim_BasicInvariant_12_23_qed"
/-- <3> QED of <2>3. ASSUME ... PROVE BasicInv' -/
def claim_BasicInvariant_12_23_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.op
             "=>"
             [.op "Exit" [.name "n"],
              .op "'" [.name "BasicInv"]])]]]

#print "@@ 9824 claim_BasicInvariant_12_24_31"
/-- <3>1. network[k][n] # <<>> /\ LET m == Head(network[k][n]) IN (m["type"] = "req" /\ \A p \in Proc : req'[p][p] = req[p][p]) /\ network' = [network EXCEPT ![k][n] = Tail(network[k][n]), ![n][k] = Append(network[n][k], AckMessage)] /\ UNCHANGED <<ack, crit>> -/
def claim_BasicInvariant_12_24_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .op
                  "/\\"
                  [.op
                     "#"
                     [.op
                        "app"
                        [.op
                           "app"
                           [.name "network", .name "k"],
                         .name "n"],
                      .op "<<>>" []],
                   .letIn
                     "m"
                     []
                     (.op
                       "Head"
                       [.op
                          "app"
                          [.op
                             "app"
                             [.name "network", .name "k"],
                           .name "n"]])
                     (.op
                       "/\\"
                       [.op
                          "/\\"
                          [.op
                             "/\\"
                             [.op
                                "="
                                [.op
                                   "app"
                                   [.name "m", .str "type"],
                                 .str "req"],
                              .bind
                                (.all)
                                "p"
                                (.name "Proc")
                                (.op
                                  "="
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op "'" [.name "req"],
                                         .name "p"],
                                      .name "p"],
                                   .op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "req",
                                         .name "p"],
                                      .name "p"]])],
                           .op
                             "="
                             [.op "'" [.name "network"],
                              .except
                                (.name "network")
                                [([.name "k", .name "n"],
                                  .op
                                    "Tail"
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.name "network",
                                           .name "k"],
                                        .name "n"]]),
                                 ([.name "n", .name "k"],
                                  .op
                                    "Append"
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.name "network",
                                           .name "n"],
                                        .name "k"],
                                     .name "AckMessage"])]]],
                        .op
                          "UNCHANGED"
                          [.op
                             "<<>>"
                             [.name "ack",
                              .name "crit"]]])]]))]]]

#print "@@ 9940 claim_BasicInvariant_12_24_32"
/-- <3>2. Contains(network[k][n], "req") -/
def claim_BasicInvariant_12_24_32 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .op
                  "Contains"
                  [.op
                     "app"
                     [.op
                        "app"
                        [.name "network", .name "k"],
                      .name "n"],
                   .str "req"]]))]]]

#print "@@ 9979 claim_BasicInvariant_12_24_33"
/-- <3>3. req[k][k] > 0 /\ k \in ack[k] /\ (k \in crit => ack[k] = Proc) /\ n \notin ack[k] /\ (~ Contains(network[n][k], "ack") /\ ~ Contains(network[k][n], "rel")) -/
def claim_BasicInvariant_12_24_33 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .op
                  "/\\"
                  [.op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "/\\"
                           [.op
                              ">"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "req", .name "k"],
                                  .name "k"],
                               .int 0],
                            .op
                              "\\in"
                              [.name "k",
                               .op
                                 "app"
                                 [.name "ack", .name "k"]]],
                         .op
                           "=>"
                           [.op
                              "\\in"
                              [.name "k", .name "crit"],
                            .op
                              "="
                              [.op
                                 "app"
                                 [.name "ack", .name "k"],
                               .name "Proc"]]],
                      .op
                        "\\notin"
                        [.name "n",
                         .op
                           "app"
                           [.name "ack", .name "k"]]],
                   .op
                     "/\\"
                     [.op
                        "~"
                        [.op
                           "Contains"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "network", .name "n"],
                               .name "k"],
                            .str "ack"]],
                      .op
                        "~"
                        [.op
                           "Contains"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "network", .name "k"],
                               .name "n"],
                            .str "rel"]]]]]))]]]

#print "@@ 10073 claim_BasicInvariant_12_24_3"
/-- <3>. AckMessage \in Message /\ AckMessage["type"] = "ack" -/
def claim_BasicInvariant_12_24_3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .op
                  "/\\"
                  [.op
                     "\\in"
                     [.name "AckMessage", .name "Message"],
                   .op
                     "="
                     [.op
                        "app"
                        [.name "AckMessage", .str "type"],
                      .str "ack"]]]))]]]

#print "@@ 10114 claim_BasicInvariant_12_24_34_41"
/-- <4>1. AtMostOne(network'[p][q], "req") -/
def claim_BasicInvariant_12_24_34_41 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "AtMostOne"
                      [.op
                         "app"
                         [.op
                            "app"
                            [.op "'" [.name "network"],
                             .name "p"],
                          .name "q"],
                       .str "req"]))]))]]]

#print "@@ 10162 claim_BasicInvariant_12_24_34_42_51"
/-- <5>1. [network EXCEPT ![k][n] = Tail(network[k][n])] \in [Proc -> [Proc -> Seq(Message)]] -/
def claim_BasicInvariant_12_24_34_42_51 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "\\in"
                      [.except
                         (.name "network")
                         [([.name "k", .name "n"],
                           .op
                             "Tail"
                             [.op
                                "app"
                                [.op
                                   "app"
                                   [.name "network", .name "k"],
                                 .name "n"]])],
                       .op
                         "->"
                         [.name "Proc",
                          .op
                            "->"
                            [.name "Proc",
                             .op
                               "Seq"
                               [.name "Message"]]]]))]))]]]

#print "@@ 10222 claim_BasicInvariant_12_24_34_42_52"
/-- <5>2. AtMostOne([network EXCEPT ![k][n] = Tail(network[k][n])][p][q], "ack") -/
def claim_BasicInvariant_12_24_34_42_52 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "AtMostOne"
                      [.op
                         "app"
                         [.op
                            "app"
                            [.except
                               (.name "network")
                               [([.name "k", .name "n"],
                                 .op
                                   "Tail"
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.name "network",
                                          .name "k"],
                                       .name "n"]])],
                             .name "p"],
                          .name "q"],
                       .str "ack"]))]))]]]

#print "@@ 10281 claim_BasicInvariant_12_24_34_42_53"
/-- <5>3. ~ Contains([network EXCEPT ![k][n] = Tail(network[k][n])][n][k], "ack") -/
def claim_BasicInvariant_12_24_34_42_53 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "~"
                      [.op
                         "Contains"
                         [.op
                            "app"
                            [.op
                               "app"
                               [.except
                                  (.name "network")
                                  [([.name "k", .name "n"],
                                    .op
                                      "Tail"
                                      [.op
                                         "app"
                                         [.op
                                            "app"
                                            [.name "network",
                                             .name "k"],
                                          .name "n"]])],
                                .name "n"],
                             .name "k"],
                          .str "ack"]]))]))]]]

#print "@@ 10342 claim_BasicInvariant_12_24_34_42_55"
/-- <5>5. AtMostOne([[network EXCEPT ![k][n] = Tail(network[k][n])] EXCEPT ![n][k] = Append(network[n][k], AckMessage)][p][q], "ack") -/
def claim_BasicInvariant_12_24_34_42_55 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "AtMostOne"
                      [.op
                         "app"
                         [.op
                            "app"
                            [.except
                               (.except
                                 (.name "network")
                                 [([.name "k", .name "n"],
                                   .op
                                     "Tail"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "k"],
                                         .name "n"]])])
                               [([.name "n", .name "k"],
                                 .op
                                   "Append"
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.name "network",
                                          .name "n"],
                                       .name "k"],
                                    .name "AckMessage"])],
                             .name "p"],
                          .name "q"],
                       .str "ack"]))]))]]]

#print "@@ 10413 claim_BasicInvariant_12_24_34_42_qed"
/-- <5> QED of <4>2. AtMostOne(network'[p][q], "ack") -/
def claim_BasicInvariant_12_24_34_42_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "AtMostOne"
                      [.op
                         "app"
                         [.op
                            "app"
                            [.op "'" [.name "network"],
                             .name "p"],
                          .name "q"],
                       .str "ack"]))]))]]]

#print "@@ 10461 claim_BasicInvariant_12_24_34_43"
/-- <4>3. AtMostOne(network'[p][q], "rel") -/
def claim_BasicInvariant_12_24_34_43 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "AtMostOne"
                      [.op
                         "app"
                         [.op
                            "app"
                            [.op "'" [.name "network"],
                             .name "p"],
                          .name "q"],
                       .str "rel"]))]))]]]

#print "@@ 10509 claim_BasicInvariant_12_24_34_44"
/-- <4>4. network'[p][p] = <<>> -/
def claim_BasicInvariant_12_24_34_44 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "="
                      [.op
                         "app"
                         [.op
                            "app"
                            [.op "'" [.name "network"],
                             .name "p"],
                          .name "p"],
                       .op "<<>>" []]))]))]]]

#print "@@ 10557 claim_BasicInvariant_12_24_34_qed"
/-- <4> QED of <3>4. ASSUME ... PROVE NetworkInv(p, q)' -/
def claim_BasicInvariant_12_24_34_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "'"
                      [.op
                         "NetworkInv"
                         [.name "p", .name "q"]]))]))]]]

#print "@@ 10600 claim_BasicInvariant_12_24_35_41_5"
/-- <5>. SUFFICES ? -/
def claim_BasicInvariant_12_24_35_41_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .op
                       "=>"
                       [.bind
                          (.all)
                          "q"
                          (.name "Proc")
                          (.op
                            "'"
                            [.op
                               "CommInv!2!3!()"
                               [.name "p", .name "q"]]),
                        .op
                          "'"
                          [.op "CommInv" [.name "p"]]]])]))]]]

#print "@@ 10653 claim_BasicInvariant_12_24_35_41_51_6"
/-- <6>. q \notin ack'[p] -/
def claim_BasicInvariant_12_24_35_41_51_6 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "="
                            [.name "q", .name "n"],
                          .op
                            "\\notin"
                            [.name "q",
                             .op
                               "app"
                               [.op "'" [.name "ack"],
                                .name "p"]]])])]))]]]

#print "@@ 10708 claim_BasicInvariant_12_24_35_41_51_6_u2"
/-- <6>. network[p][q] # <<>> /\ network[p][q]' = Tail(network[p][q]) /\ network[q][p]' = Append(network[q][p], AckMessage) /\ (AtMostOne(network[p][q], "req") /\ Head(network[p][q])["type"] = "req") /\ ~ Contains(network[p][q], "rel") -/
def claim_BasicInvariant_12_24_35_41_51_6_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "="
                            [.name "q", .name "n"],
                          .op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     "/\\"
                                     [.op
                                        "#"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "p"],
                                            .name "q"],
                                         .op "<<>>" []],
                                      .op
                                        "="
                                        [.op
                                           "'"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "p"],
                                               .name "q"]],
                                         .op
                                           "Tail"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "p"],
                                               .name "q"]]]],
                                   .op
                                     "="
                                     [.op
                                        "'"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"]],
                                      .op
                                        "Append"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"],
                                         .name "AckMessage"]]],
                                .op
                                  "/\\"
                                  [.op
                                     "AtMostOne"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "p"],
                                         .name "q"],
                                      .str "req"],
                                   .op
                                     "="
                                     [.op
                                        "app"
                                        [.op
                                           "Head"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "p"],
                                               .name "q"]],
                                         .str "type"],
                                      .str "req"]]],
                             .op
                               "~"
                               [.op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"],
                                   .str "rel"]]]])])]))]]]

#print "@@ 10854 claim_BasicInvariant_12_24_35_41_51_6_u3"
/-- <6>. Contains(network[q][p]', "ack") /\ ~ Contains(network[p][q]', "req") /\ ~ Contains(network[p][q]', "rel") -/
def claim_BasicInvariant_12_24_35_41_51_6_u3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "="
                            [.name "q", .name "n"],
                          .op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "Contains"
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]],
                                   .str "ack"],
                                .op
                                  "~"
                                  [.op
                                     "Contains"
                                     [.op
                                        "'"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "p"],
                                            .name "q"]],
                                      .str "req"]]],
                             .op
                               "~"
                               [.op
                                  "Contains"
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "p"],
                                         .name "q"]],
                                   .str "rel"]]]])])]))]]]

#print "@@ 10946 claim_BasicInvariant_12_24_35_41_51_qed"
/-- <6> QED of <5>1. CASE q = n -/
def claim_BasicInvariant_12_24_35_41_51_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "="
                            [.name "q", .name "n"],
                          .op
                            "'"
                            [.op
                               "CommInv!2!3!()"
                               [.name "p", .name "q"]]])])]))]]]

#print "@@ 10999 claim_BasicInvariant_12_24_35_41_52_6"
/-- <6>. network[p][q]' = network[p][q] /\ network[q][p]' = network[q][p] /\ ack'[p] = ack[p] -/
def claim_BasicInvariant_12_24_35_41_52_6 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "#"
                            [.name "q", .name "n"],
                          .op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "p"],
                                         .name "q"]],
                                   .op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"]],
                                .op
                                  "="
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]],
                                   .op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"]]],
                             .op
                               "="
                               [.op
                                  "app"
                                  [.op "'" [.name "ack"],
                                   .name "p"],
                                .op
                                  "app"
                                  [.name "ack",
                                   .name "p"]]]])])]))]]]

#print "@@ 11097 claim_BasicInvariant_12_24_35_41_52_6_u2"
/-- <6>. ? -/
def claim_BasicInvariant_12_24_35_41_52_6_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "#"
                            [.name "q", .name "n"],
                          .op
                            "CommInv!2!3!()"
                            [.name "p", .name "q"]])])]))]]]

#print "@@ 11148 claim_BasicInvariant_12_24_35_41_52_qed"
/-- <6> QED of <5>2. CASE q # n -/
def claim_BasicInvariant_12_24_35_41_52_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "#"
                            [.name "q", .name "n"],
                          .op
                            "'"
                            [.op
                               "CommInv!2!3!()"
                               [.name "p", .name "q"]]])])]))]]]

#print "@@ 11201 claim_BasicInvariant_12_24_35_41_5_qed"
/-- <5> QED of <4>1. CASE p = k -/
def claim_BasicInvariant_12_24_35_41_5_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "'"
                         [.op
                            "CommInv!2!3!()"
                            [.name "p", .name "q"]])])]))]]]

#print "@@ 11249 claim_BasicInvariant_12_24_35_41_qed"
/-- QED of <4>1. CASE p = k -/
def claim_BasicInvariant_12_24_35_41_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .op
                       "'"
                       [.op "CommInv" [.name "p"]]])]))]]]

#print "@@ 11291 claim_BasicInvariant_12_24_35_42_5"
/-- <5>. UNCHANGED <<req[p][p], ack[p], crit>> -/
def claim_BasicInvariant_12_24_35_42_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .op
                       "UNCHANGED"
                       [.op
                          "<<>>"
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "req", .name "p"],
                              .name "p"],
                           .op
                             "app"
                             [.name "ack", .name "p"],
                           .name "crit"]]])]))]]]

#print "@@ 11344 claim_BasicInvariant_12_24_35_42_5_u2_61_7"
/-- <7>. network'[p][q] = Append(network[p][q], AckMessage) /\ (network[q][p] # <<>> /\ Head(network[q][p])["type"] = "req") /\ network'[q][p] = Tail(network[q][p]) -/
def claim_BasicInvariant_12_24_35_42_5_u2_61_7 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "="
                            [.name "q", .name "k"],
                          .op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.name "network"],
                                         .name "p"],
                                      .name "q"],
                                   .op
                                     "Append"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "p"],
                                         .name "q"],
                                      .name "AckMessage"]],
                                .op
                                  "/\\"
                                  [.op
                                     "#"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"],
                                      .op "<<>>" []],
                                   .op
                                     "="
                                     [.op
                                        "app"
                                        [.op
                                           "Head"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "q"],
                                               .name "p"]],
                                         .str "type"],
                                      .str "req"]]],
                             .op
                               "="
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "network"],
                                      .name "q"],
                                   .name "p"],
                                .op
                                  "Tail"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"]]]]])])]))]]]

#print "@@ 11462 claim_BasicInvariant_12_24_35_42_5_u2_61_qed"
/-- <7> QED of <6>1. CASE q = k -/
def claim_BasicInvariant_12_24_35_42_5_u2_61_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "="
                            [.name "q", .name "k"],
                          .op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     "<=>"
                                     [.op
                                        "Contains"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.op
                                                 "'"
                                                 [.name "network"],
                                               .name "p"],
                                            .name "q"],
                                         .str "req"],
                                      .op
                                        "Contains"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "p"],
                                            .name "q"],
                                         .str "req"]],
                                   .op
                                     "<=>"
                                     [.op
                                        "Contains"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.op
                                                 "'"
                                                 [.name "network"],
                                               .name "p"],
                                            .name "q"],
                                         .str "rel"],
                                      .op
                                        "Contains"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "p"],
                                            .name "q"],
                                         .str "rel"]]],
                                .op
                                  "<=>"
                                  [.op
                                     "Contains"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "network"],
                                            .name "q"],
                                         .name "p"],
                                      .str "ack"],
                                   .op
                                     "Contains"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"],
                                      .str "ack"]]],
                             .op
                               "<=>"
                               [.op
                                  "Precedes"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.name "network"],
                                         .name "p"],
                                      .name "q"],
                                   .str "rel",
                                   .str "req"],
                                .op
                                  "Precedes"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"],
                                   .str "rel",
                                   .str "req"]]]])])]))]]]

#print "@@ 11614 claim_BasicInvariant_12_24_35_42_5_u2_62"
/-- <6>2. CASE q # k -/
def claim_BasicInvariant_12_24_35_42_5_u2_62 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "#"
                            [.name "q", .name "k"],
                          .op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     "<=>"
                                     [.op
                                        "Contains"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.op
                                                 "'"
                                                 [.name "network"],
                                               .name "p"],
                                            .name "q"],
                                         .str "req"],
                                      .op
                                        "Contains"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "p"],
                                            .name "q"],
                                         .str "req"]],
                                   .op
                                     "<=>"
                                     [.op
                                        "Contains"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.op
                                                 "'"
                                                 [.name "network"],
                                               .name "p"],
                                            .name "q"],
                                         .str "rel"],
                                      .op
                                        "Contains"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "p"],
                                            .name "q"],
                                         .str "rel"]]],
                                .op
                                  "<=>"
                                  [.op
                                     "Contains"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "network"],
                                            .name "q"],
                                         .name "p"],
                                      .str "ack"],
                                   .op
                                     "Contains"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"],
                                      .str "ack"]]],
                             .op
                               "<=>"
                               [.op
                                  "Precedes"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.name "network"],
                                         .name "p"],
                                      .name "q"],
                                   .str "rel",
                                   .str "req"],
                                .op
                                  "Precedes"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"],
                                   .str "rel",
                                   .str "req"]]]])])]))]]]

#print "@@ 11766 claim_BasicInvariant_12_24_35_42_5_u2_qed"
/-- <6> QED of <5>. ASSUME ... PROVE (Contains(network'[p][q], "req") <=> Contains(network[p][q], "req")) /\ (Contains(network'[p][q], "rel") <=> Contains(network[p][q], "rel")) /\ (Contains(network'[q][p], "ack") <=> Contains(network[q][p], "ack")) /\ (Precedes(network'[p][q], "rel", "req") <=> Precedes(network[p][q], "rel", "req")) -/
def claim_BasicInvariant_12_24_35_42_5_u2_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "/\\"
                         [.op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "<=>"
                                  [.op
                                     "Contains"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "network"],
                                            .name "p"],
                                         .name "q"],
                                      .str "req"],
                                   .op
                                     "Contains"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "p"],
                                         .name "q"],
                                      .str "req"]],
                                .op
                                  "<=>"
                                  [.op
                                     "Contains"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "network"],
                                            .name "p"],
                                         .name "q"],
                                      .str "rel"],
                                   .op
                                     "Contains"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "p"],
                                         .name "q"],
                                      .str "rel"]]],
                             .op
                               "<=>"
                               [.op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.name "network"],
                                         .name "q"],
                                      .name "p"],
                                   .str "ack"],
                                .op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"],
                                   .str "ack"]]],
                          .op
                            "<=>"
                            [.op
                               "Precedes"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "network"],
                                      .name "p"],
                                   .name "q"],
                                .str "rel",
                                .str "req"],
                             .op
                               "Precedes"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "p"],
                                   .name "q"],
                                .str "rel",
                                .str "req"]]])])]))]]]

#print "@@ 11911 claim_BasicInvariant_12_24_35_42_qed"
/-- <5> QED of <4>2. CASE p = n -/
def claim_BasicInvariant_12_24_35_42_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .op
                       "'"
                       [.op "CommInv" [.name "p"]]])]))]]]

#print "@@ 11953 claim_BasicInvariant_12_24_35_43_5"
/-- <5>. \A q \in Proc : UNCHANGED <<req[p][p], ack, crit, network[p][q], network[q][p]>> -/
def claim_BasicInvariant_12_24_35_43_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "\\notin"
                       [.name "p",
                        .op
                          "{}"
                          [.name "k", .name "n"]],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "UNCHANGED"
                         [.op
                            "<<>>"
                            [.op
                               "app"
                               [.op
                                  "app"
                                  [.name "req", .name "p"],
                                .name "p"],
                             .name "ack",
                             .name "crit",
                             .op
                               "app"
                               [.op
                                  "app"
                                  [.name "network", .name "p"],
                                .name "q"],
                             .op
                               "app"
                               [.op
                                  "app"
                                  [.name "network", .name "q"],
                                .name "p"]]])])]))]]]

#print "@@ 12023 claim_BasicInvariant_12_24_35_43_qed"
/-- <5> QED of <4>3. CASE p \notin {k, n} -/
def claim_BasicInvariant_12_24_35_43_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "\\notin"
                       [.name "p",
                        .op
                          "{}"
                          [.name "k", .name "n"]],
                     .op
                       "'"
                       [.op "CommInv" [.name "p"]]])]))]]]

#print "@@ 12068 claim_BasicInvariant_12_24_35_qed"
/-- <4> QED of <3>5. ASSUME ... PROVE CommInv(p)' -/
def claim_BasicInvariant_12_24_35_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "'"
                    [.op "CommInv" [.name "p"]])]))]]]

#print "@@ 12105 claim_BasicInvariant_12_24_qed"
/-- <3> QED of <2>4. ASSUME ... PROVE BasicInv' -/
def claim_BasicInvariant_12_24_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRequest"
                  [.name "n", .name "k"],
                .op "'" [.name "BasicInv"]]))]]]

#print "@@ 12136 claim_BasicInvariant_12_25_31"
/-- <3>1. network[k][n] # <<>> /\ Head(network[k][n])["type"] = "ack" /\ ack' = [ack EXCEPT ![n] = @ \cup {k}] /\ network' = [network EXCEPT ![k][n] = Tail(@)] /\ UNCHANGED <<req, crit>> -/
def claim_BasicInvariant_12_25_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .op
                  "/\\"
                  [.op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "/\\"
                           [.op
                              "#"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "network",
                                     .name "k"],
                                  .name "n"],
                               .op "<<>>" []],
                            .op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "Head"
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.name "network",
                                           .name "k"],
                                        .name "n"]],
                                  .str "type"],
                               .str "ack"]],
                         .op
                           "="
                           [.op "'" [.name "ack"],
                            .except
                              (.name "ack")
                              [([.name "n"],
                                .op
                                  "\\cup"
                                  [.name "@",
                                   .op "{}" [.name "k"]])]]],
                      .op
                        "="
                        [.op "'" [.name "network"],
                         .except
                           (.name "network")
                           [([.name "k", .name "n"],
                             .op "Tail" [.name "@"])]]],
                   .op
                     "UNCHANGED"
                     [.op
                        "<<>>"
                        [.name "req", .name "crit"]]]]))]]]

#print "@@ 12221 claim_BasicInvariant_12_25_32"
/-- <3>2. Contains(network[k][n], "ack") -/
def claim_BasicInvariant_12_25_32 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .op
                  "Contains"
                  [.op
                     "app"
                     [.op
                        "app"
                        [.name "network", .name "k"],
                      .name "n"],
                   .str "ack"]]))]]]

#print "@@ 12260 claim_BasicInvariant_12_25_33"
/-- <3>3. req[n][n] > 0 /\ n \in ack[n] /\ (n \in crit => ack[n] = Proc) /\ k \notin ack[n] /\ (~ Contains(network[n][k], "req") /\ ~ Contains(network[n][k], "rel")) -/
def claim_BasicInvariant_12_25_33 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .op
                  "/\\"
                  [.op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "/\\"
                           [.op
                              ">"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "req", .name "n"],
                                  .name "n"],
                               .int 0],
                            .op
                              "\\in"
                              [.name "n",
                               .op
                                 "app"
                                 [.name "ack", .name "n"]]],
                         .op
                           "=>"
                           [.op
                              "\\in"
                              [.name "n", .name "crit"],
                            .op
                              "="
                              [.op
                                 "app"
                                 [.name "ack", .name "n"],
                               .name "Proc"]]],
                      .op
                        "\\notin"
                        [.name "k",
                         .op
                           "app"
                           [.name "ack", .name "n"]]],
                   .op
                     "/\\"
                     [.op
                        "~"
                        [.op
                           "Contains"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "network", .name "n"],
                               .name "k"],
                            .str "req"]],
                      .op
                        "~"
                        [.op
                           "Contains"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "network", .name "n"],
                               .name "k"],
                            .str "rel"]]]]]))]]]

#print "@@ 12354 claim_BasicInvariant_12_25_34"
/-- <3>4. ASSUME ... PROVE NetworkInv(p, q)' -/
def claim_BasicInvariant_12_25_34 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "'"
                      [.op
                         "NetworkInv"
                         [.name "p", .name "q"]]))]))]]]

#print "@@ 12397 claim_BasicInvariant_12_25_35_41_5"
/-- <5>. SUFFICES ? -/
def claim_BasicInvariant_12_25_35_41_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .op
                       "=>"
                       [.bind
                          (.all)
                          "q"
                          (.name "Proc")
                          (.op
                            "=>"
                            [.op
                               "CommInv!2!3!()"
                               [.name "p", .name "q"],
                             .op
                               "'"
                               [.op
                                  "CommInv!2!3!()"
                                  [.name "p", .name "q"]]]),
                        .op
                          "'"
                          [.op "CommInv" [.name "p"]]]])]))]]]

#print "@@ 12455 claim_BasicInvariant_12_25_35_41_51_6"
/-- <6>. q \in ack'[p] /\ ~ Contains(network'[p][q], "req") /\ ~ Contains(network'[p][q], "rel") -/
def claim_BasicInvariant_12_25_35_41_51_6 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "CommInv!2!3!()"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "="
                               [.name "q", .name "k"],
                             .op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     "\\in"
                                     [.name "q",
                                      .op
                                        "app"
                                        [.op "'" [.name "ack"],
                                         .name "p"]],
                                   .op
                                     "~"
                                     [.op
                                        "Contains"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.op
                                                 "'"
                                                 [.name "network"],
                                               .name "p"],
                                            .name "q"],
                                         .str "req"]]],
                                .op
                                  "~"
                                  [.op
                                     "Contains"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "network"],
                                            .name "p"],
                                         .name "q"],
                                      .str "rel"]]]]])])]))]]]

#print "@@ 12547 claim_BasicInvariant_12_25_35_41_51_6_u2"
/-- <6>. ~ Contains(network'[q][p], "ack") -/
def claim_BasicInvariant_12_25_35_41_51_6_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "CommInv!2!3!()"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "="
                               [.name "q", .name "k"],
                             .op
                               "~"
                               [.op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.name "network"],
                                         .name "q"],
                                      .name "p"],
                                   .str "ack"]]]])])]))]]]

#print "@@ 12614 claim_BasicInvariant_12_25_35_41_51_qed"
/-- <6> QED of <5>1. CASE q = k -/
def claim_BasicInvariant_12_25_35_41_51_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "CommInv!2!3!()"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "="
                               [.name "q", .name "k"],
                             .op
                               "'"
                               [.op
                                  "CommInv!2!3!()"
                                  [.name "p",
                                   .name "q"]]]])])]))]]]

#print "@@ 12673 claim_BasicInvariant_12_25_35_41_52"
/-- <5>2. CASE q # k -/
def claim_BasicInvariant_12_25_35_41_52 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "CommInv!2!3!()"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "#"
                               [.name "q", .name "k"],
                             .op
                               "'"
                               [.op
                                  "CommInv!2!3!()"
                                  [.name "p",
                                   .name "q"]]]])])]))]]]

#print "@@ 12732 claim_BasicInvariant_12_25_35_41_5_qed"
/-- <5> QED of <4>1. CASE p = n -/
def claim_BasicInvariant_12_25_35_41_5_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "CommInv!2!3!()"
                            [.name "p", .name "q"],
                          .op
                            "'"
                            [.op
                               "CommInv!2!3!()"
                               [.name "p", .name "q"]]])])]))]]]

#print "@@ 12785 claim_BasicInvariant_12_25_35_41_qed"
/-- QED of <4>1. CASE p = n -/
def claim_BasicInvariant_12_25_35_41_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "n"],
                     .op
                       "'"
                       [.op "CommInv" [.name "p"]]])]))]]]

#print "@@ 12827 claim_BasicInvariant_12_25_35_42_5"
/-- <5>. ASSUME ... PROVE (Contains(network'[p][q], "req") <=> Contains(network[p][q], "req")) /\ (Contains(network'[p][q], "rel") <=> Contains(network[p][q], "rel")) /\ (Precedes(network[p][q], "rel", "req") => Precedes(network'[p][q], "rel", "req")) -/
def claim_BasicInvariant_12_25_35_42_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "/\\"
                         [.op
                            "/\\"
                            [.op
                               "<=>"
                               [.op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.name "network"],
                                         .name "p"],
                                      .name "q"],
                                   .str "req"],
                                .op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"],
                                   .str "req"]],
                             .op
                               "<=>"
                               [.op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.name "network"],
                                         .name "p"],
                                      .name "q"],
                                   .str "rel"],
                                .op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"],
                                   .str "rel"]]],
                          .op
                            "=>"
                            [.op
                               "Precedes"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "p"],
                                   .name "q"],
                                .str "rel",
                                .str "req"],
                             .op
                               "Precedes"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "network"],
                                      .name "p"],
                                   .name "q"],
                                .str "rel",
                                .str "req"]]])])]))]]]

#print "@@ 12946 claim_BasicInvariant_12_25_35_42_qed"
/-- <5> QED of <4>2. CASE p = k -/
def claim_BasicInvariant_12_25_35_42_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "="
                       [.name "p", .name "k"],
                     .op
                       "'"
                       [.op "CommInv" [.name "p"]]])]))]]]

#print "@@ 12988 claim_BasicInvariant_12_25_35_43"
/-- <4>3. CASE p \notin {n, k} -/
def claim_BasicInvariant_12_25_35_43 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op
                       "\\notin"
                       [.name "p",
                        .op
                          "{}"
                          [.name "n", .name "k"]],
                     .op
                       "'"
                       [.op "CommInv" [.name "p"]]])]))]]]

#print "@@ 13033 claim_BasicInvariant_12_25_35_qed"
/-- <4> QED of <3>5. ASSUME ... PROVE CommInv(p)' -/
def claim_BasicInvariant_12_25_35_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "'"
                    [.op "CommInv" [.name "p"]])]))]]]

#print "@@ 13070 claim_BasicInvariant_12_25_qed"
/-- <3> QED of <2>5. ASSUME ... PROVE BasicInv' -/
def claim_BasicInvariant_12_25_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveAck"
                  [.name "n", .name "k"],
                .op "'" [.name "BasicInv"]]))]]]

#print "@@ 13101 claim_BasicInvariant_12_26_31"
/-- <3>1. network[k][n] # <<>> /\ Head(network[k][n])["type"] = "rel" /\ req' = [req EXCEPT ![n][k] = 0] /\ network' = [network EXCEPT ![k][n] = Tail(@)] /\ UNCHANGED <<ack, crit>> -/
def claim_BasicInvariant_12_26_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRelease"
                  [.name "n", .name "k"],
                .op
                  "/\\"
                  [.op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "/\\"
                           [.op
                              "#"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "network",
                                     .name "k"],
                                  .name "n"],
                               .op "<<>>" []],
                            .op
                              "="
                              [.op
                                 "app"
                                 [.op
                                    "Head"
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.name "network",
                                           .name "k"],
                                        .name "n"]],
                                  .str "type"],
                               .str "rel"]],
                         .op
                           "="
                           [.op "'" [.name "req"],
                            .except
                              (.name "req")
                              [([.name "n", .name "k"],
                                .int 0)]]],
                      .op
                        "="
                        [.op "'" [.name "network"],
                         .except
                           (.name "network")
                           [([.name "k", .name "n"],
                             .op "Tail" [.name "@"])]]],
                   .op
                     "UNCHANGED"
                     [.op
                        "<<>>"
                        [.name "ack", .name "crit"]]]]))]]]

#print "@@ 13183 claim_BasicInvariant_12_26_32"
/-- <3>2. ASSUME ... PROVE NetworkInv(p, q)' -/
def claim_BasicInvariant_12_26_32 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRelease"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.bind
                    (.all)
                    "q"
                    (.name "Proc")
                    (.op
                      "'"
                      [.op
                         "NetworkInv"
                         [.name "p", .name "q"]]))]))]]]

#print "@@ 13226 claim_BasicInvariant_12_26_33_4"
/-- <4>. ASSUME ... PROVE (Contains(network'[p][q], "req") <=> Contains(network[p][q], "req")) /\ (Contains(network'[q][p], "ack") <=> Contains(network[q][p], "ack")) /\ (Precedes(network[p][q], "rel", "req") => Precedes(network'[p][q], "rel", "req")) -/
def claim_BasicInvariant_12_26_33_4 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRelease"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op "CommInv" [.name "p"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "/\\"
                         [.op
                            "/\\"
                            [.op
                               "<=>"
                               [.op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.name "network"],
                                         .name "p"],
                                      .name "q"],
                                   .str "req"],
                                .op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"],
                                   .str "req"]],
                             .op
                               "<=>"
                               [.op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.name "network"],
                                         .name "q"],
                                      .name "p"],
                                   .str "ack"],
                                .op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"],
                                   .str "ack"]]],
                          .op
                            "=>"
                            [.op
                               "Precedes"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "p"],
                                   .name "q"],
                                .str "rel",
                                .str "req"],
                             .op
                               "Precedes"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "network"],
                                      .name "p"],
                                   .name "q"],
                                .str "rel",
                                .str "req"]]])])]))]]]

#print "@@ 13343 claim_BasicInvariant_12_26_33_4_u2"
/-- <4>. Contains(network[k][n], "rel") -/
def claim_BasicInvariant_12_26_33_4_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRelease"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op "CommInv" [.name "p"],
                     .op
                       "Contains"
                       [.op
                          "app"
                          [.op
                             "app"
                             [.name "network", .name "k"],
                           .name "n"],
                        .str "rel"]])]))]]]

#print "@@ 13389 claim_BasicInvariant_12_26_33_4_u3"
/-- <4>. ASSUME ... PROVE Contains(network'[p][q], "rel") <=> Contains(network[p][q], "rel") -/
def claim_BasicInvariant_12_26_33_4_u3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRelease"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op "CommInv" [.name "p"],
                     .bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "\\/"
                            [.op
                               "#"
                               [.name "p", .name "k"],
                             .op
                               "#"
                               [.name "q", .name "n"]],
                          .op
                            "<=>"
                            [.op
                               "Contains"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "network"],
                                      .name "p"],
                                   .name "q"],
                                .str "rel"],
                             .op
                               "Contains"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "p"],
                                   .name "q"],
                                .str "rel"]]])])]))]]]

#print "@@ 13462 claim_BasicInvariant_12_26_33_qed"
/-- <4> QED of <3>3. ASSUME ... PROVE CommInv(p)' -/
def claim_BasicInvariant_12_26_33_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRelease"
                  [.name "n", .name "k"],
                .bind
                  (.all)
                  "p"
                  (.name "Proc")
                  (.op
                    "=>"
                    [.op "CommInv" [.name "p"],
                     .op
                       "'"
                       [.op "CommInv" [.name "p"]]])]))]]]

#print "@@ 13502 claim_BasicInvariant_12_26_qed"
/-- <3> QED of <2>6. ASSUME ... PROVE BasicInv' -/
def claim_BasicInvariant_12_26_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .bind
           (.all)
           "n"
           (.name "Proc")
           (.bind
             (.all)
             "k"
             (.op
               "\\"
               [.name "Proc",
                .op "{}" [.name "n"]])
             (.op
               "=>"
               [.op
                  "ReceiveRelease"
                  [.name "n", .name "k"],
                .op "'" [.name "BasicInv"]]))]]]

#print "@@ 13533 claim_BasicInvariant_12_27"
/-- <2>7. CASE UNCHANGED vars -/
def claim_BasicInvariant_12_27 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .op
           "=>"
           [.op "UNCHANGED" [.name "vars"],
            .op "'" [.name "BasicInv"]]]]]

#print "@@ 13551 claim_BasicInvariant_12_2_qed"
/-- <2>8 QED of <1>2. TypeOK /\ BasicInv /\ [Next]_vars => BasicInv' -/
def claim_BasicInvariant_12_2_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.op
           "[A]_"
           [.name "Next", .name "vars"],
         .op "'" [.name "BasicInv"]]]]

#print "@@ 13566 claim_BasicInvariant_12_qed"
/-- QED of <1>2. TypeOK /\ BasicInv /\ [Next]_vars => BasicInv' -/
def claim_BasicInvariant_12_qed : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "/\\"
        [.name "TypeOK", .name "BasicInv"],
      .op
        "[A]_"
        [.name "Next", .name "vars"]],
   .op "'" [.name "BasicInv"]]

#print "@@ 13580 claim_BasicInvariant_qed"
/-- <1> QED of THEOREM Spec => [] BasicInv -/
def claim_BasicInvariant_qed : Expr :=
  .op
  "=>"
  [.name "Spec", .op "[]" [.name "BasicInv"]]

#print "@@ 13586 claim_ClockInvariant_11"
/-- <1>1. Init => ClockInv -/
def claim_ClockInvariant_11 : Expr :=
  .op "=>" [.name "Init", .name "ClockInv"]

#print "@@ 13590 claim_ClockInvariant_12_2"
/-- <2>. SUFFICES ClockInv' -/
def claim_ClockInvariant_12_2 : Expr :=
  .op
  "=>"
  [.op
     "=>"
     [.name "TypeOK",
      .op
        "=>"
        [.name "BasicInv",
         .op
           "=>"
           [.name "ClockInv",
            .op
              "=>"
              [.op
                 "[A]_"
                 [.name "Next", .name "vars"],
               .op "'" [.name "ClockInv"]]]]],
   .op
     "=>"
     [.op
        "/\\"
        [.op
           "/\\"
           [.op
              "/\\"
              [.name "TypeOK", .name "BasicInv"],
            .name "ClockInv"],
         .op
           "[A]_"
           [.name "Next", .name "vars"]],
      .op "'" [.name "ClockInv"]]]

#print "@@ 13624 claim_ClockInvariant_12_21_31"
/-- <3>1. req[n][n] = 0 /\ req' = [req EXCEPT ![n][n] = clock[n]] /\ network' = [network EXCEPT ![n] = Broadcast(n, ReqMessage(clock[n]))] /\ ack' = [ack EXCEPT ![n] = {n}] /\ UNCHANGED <<clock, crit>> /\ n \notin crit /\ \A q \in Proc : ~ Contains(network[n][q], "req") /\ ~ Contains(network[q][n], "ack") -/
def claim_ClockInvariant_12_21_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .op
                   "/\\"
                   [.op
                      "/\\"
                      [.op
                         "/\\"
                         [.op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     "="
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "req",
                                            .name "n"],
                                         .name "n"],
                                      .int 0],
                                   .op
                                     "="
                                     [.op "'" [.name "req"],
                                      .except
                                        (.name "req")
                                        [([.name "n",
                                           .name "n"],
                                          .op
                                            "app"
                                            [.name "clock",
                                             .name "n"])]]],
                                .op
                                  "="
                                  [.op "'" [.name "network"],
                                   .except
                                     (.name "network")
                                     [([.name "n"],
                                       .op
                                         "Broadcast"
                                         [.name "n",
                                          .op
                                            "ReqMessage"
                                            [.op
                                               "app"
                                               [.name "clock",
                                                .name "n"]]])]]],
                             .op
                               "="
                               [.op "'" [.name "ack"],
                                .except
                                  (.name "ack")
                                  [([.name "n"],
                                    .op "{}" [.name "n"])]]],
                          .op
                            "UNCHANGED"
                            [.op
                               "<<>>"
                               [.name "clock", .name "crit"]]],
                       .op
                         "\\notin"
                         [.name "n", .name "crit"]],
                    .bind
                      (.all)
                      "q"
                      (.name "Proc")
                      (.op
                        "/\\"
                        [.op
                           "~"
                           [.op
                              "Contains"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "network",
                                     .name "n"],
                                  .name "q"],
                               .str "req"]],
                         .op
                           "~"
                           [.op
                              "Contains"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "network",
                                     .name "q"],
                                  .name "n"],
                               .str "ack"]]])]])]]]]

#print "@@ 13741 claim_ClockInvariant_12_21_3"
/-- <3>. ReqMessage(clock[n]) \in Message /\ ReqMessage(clock[n])["type"] = "req" /\ ReqMessage(clock[n])["clock"] = req'[n][n] -/
def claim_ClockInvariant_12_21_3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .op
                   "/\\"
                   [.op
                      "/\\"
                      [.op
                         "\\in"
                         [.op
                            "ReqMessage"
                            [.op
                               "app"
                               [.name "clock", .name "n"]],
                          .name "Message"],
                       .op
                         "="
                         [.op
                            "app"
                            [.op
                               "ReqMessage"
                               [.op
                                  "app"
                                  [.name "clock", .name "n"]],
                             .str "type"],
                          .str "req"]],
                    .op
                      "="
                      [.op
                         "app"
                         [.op
                            "ReqMessage"
                            [.op
                               "app"
                               [.name "clock", .name "n"]],
                          .str "clock"],
                       .op
                         "app"
                         [.op
                            "app"
                            [.op "'" [.name "req"],
                             .name "n"],
                          .name "n"]]]])]]]]

#print "@@ 13805 claim_ClockInvariant_12_21_32_41_51_6"
/-- <6>. network'[p][q] = Append(network[p][q], ReqMessage(clock[n])) -/
def claim_ClockInvariant_12_21_32_41_51_6 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "p", .name "n"],
                        .bind
                          (.all)
                          "i"
                          (.op
                            ".."
                            [.int 1,
                             .op
                               "Len"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "network"],
                                      .name "p"],
                                   .name "q"]]])
                          (.op
                            "=>"
                            [.op
                               "="
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "network"],
                                            .name "p"],
                                         .name "q"],
                                      .name "i"],
                                   .str "type"],
                                .str "req"],
                             .op
                               "="
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "network"],
                                      .name "p"],
                                   .name "q"],
                                .op
                                  "Append"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"],
                                   .op
                                     "ReqMessage"
                                     [.op
                                        "app"
                                        [.name "clock",
                                         .name "n"]]]]])]))])]]]]

#print "@@ 13904 claim_ClockInvariant_12_21_32_41_51_qed"
/-- <6> QED of <5>1. ASSUME ... PROVE network'[p][q][i]["clock"] = req'[p][p] -/
def claim_ClockInvariant_12_21_32_41_51_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "p", .name "n"],
                        .bind
                          (.all)
                          "i"
                          (.op
                            ".."
                            [.int 1,
                             .op
                               "Len"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "network"],
                                      .name "p"],
                                   .name "q"]]])
                          (.op
                            "=>"
                            [.op
                               "="
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "network"],
                                            .name "p"],
                                         .name "q"],
                                      .name "i"],
                                   .str "type"],
                                .str "req"],
                             .op
                               "="
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "network"],
                                            .name "p"],
                                         .name "q"],
                                      .name "i"],
                                   .str "clock"],
                                .op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "req"],
                                      .name "p"],
                                   .name "p"]]])]))])]]]]

#print "@@ 14003 claim_ClockInvariant_12_21_32_41_52"
/-- <5>2. ~ Contains(network'[q][p], "ack") /\ q \notin ack'[p] -/
def claim_ClockInvariant_12_21_32_41_52 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "p", .name "n"],
                        .op
                          "/\\"
                          [.op
                             "~"
                             [.op
                                "Contains"
                                [.op
                                   "app"
                                   [.op
                                      "app"
                                      [.op
                                         "'"
                                         [.name "network"],
                                       .name "q"],
                                    .name "p"],
                                 .str "ack"]],
                           .op
                             "\\notin"
                             [.name "q",
                              .op
                                "app"
                                [.op "'" [.name "ack"],
                                 .name "p"]]]]))])]]]]

#print "@@ 14066 claim_ClockInvariant_12_21_32_41_53"
/-- <5>3. p \notin crit' -/
def claim_ClockInvariant_12_21_32_41_53 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "p", .name "n"],
                        .op
                          "\\notin"
                          [.name "p",
                           .op "'" [.name "crit"]]]))])]]]]

#print "@@ 14110 claim_ClockInvariant_12_21_32_41_qed"
/-- <5> QED of <4>1. CASE p = n -/
def claim_ClockInvariant_12_21_32_41_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "p", .name "n"],
                        .op
                          "'"
                          [.op
                             "ClockInvInner"
                             [.name "p", .name "q"]]]))])]]]]

#print "@@ 14155 claim_ClockInvariant_12_21_32_42_51"
/-- <5>1. ClockInvInner(p, q) -/
def claim_ClockInvariant_12_21_32_42_51 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "q", .name "n"],
                        .op
                          "ClockInvInner"
                          [.name "p", .name "q"]]))])]]]]

#print "@@ 14198 claim_ClockInvariant_12_21_32_42_52"
/-- <5>2. UNCHANGED <<network[p][q], req[p][p], req[p][q], req[q][p], ack[p], crit>> -/
def claim_ClockInvariant_12_21_32_42_52 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "q", .name "n"],
                        .op
                          "UNCHANGED"
                          [.op
                             "<<>>"
                             [.op
                                "app"
                                [.op
                                   "app"
                                   [.name "network", .name "p"],
                                 .name "q"],
                              .op
                                "app"
                                [.op
                                   "app"
                                   [.name "req", .name "p"],
                                 .name "p"],
                              .op
                                "app"
                                [.op
                                   "app"
                                   [.name "req", .name "p"],
                                 .name "q"],
                              .op
                                "app"
                                [.op
                                   "app"
                                   [.name "req", .name "q"],
                                 .name "p"],
                              .op
                                "app"
                                [.name "ack", .name "p"],
                              .name "crit"]]]))])]]]]

#print "@@ 14270 claim_ClockInvariant_12_21_32_42_53_61"
/-- <6>1. Contains(network[q][p], "ack") \/ q \in ack[p] -/
def claim_ClockInvariant_12_21_32_42_53_61 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "q", .name "n"],
                        .op
                          "=>"
                          [.op
                             "\\/"
                             [.op
                                "Contains"
                                [.op
                                   "'"
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.name "network",
                                          .name "q"],
                                       .name "p"]],
                                 .str "ack"],
                              .op
                                "\\in"
                                [.name "q",
                                 .op
                                   "app"
                                   [.op "'" [.name "ack"],
                                    .name "p"]]],
                           .op
                             "\\/"
                             [.op
                                "Contains"
                                [.op
                                   "app"
                                   [.op
                                      "app"
                                      [.name "network",
                                       .name "q"],
                                    .name "p"],
                                 .str "ack"],
                              .op
                                "\\in"
                                [.name "q",
                                 .op
                                   "app"
                                   [.name "ack",
                                    .name "p"]]]]]))])]]]]

#print "@@ 14352 claim_ClockInvariant_12_21_32_42_53_63"
/-- <6>3. req'[q][p] = req'[p][p] /\ clock'[q] > req'[p][p] -/
def claim_ClockInvariant_12_21_32_42_53_63 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "q", .name "n"],
                        .op
                          "=>"
                          [.op
                             "\\/"
                             [.op
                                "Contains"
                                [.op
                                   "'"
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.name "network",
                                          .name "q"],
                                       .name "p"]],
                                 .str "ack"],
                              .op
                                "\\in"
                                [.name "q",
                                 .op
                                   "app"
                                   [.op "'" [.name "ack"],
                                    .name "p"]]],
                           .op
                             "/\\"
                             [.op
                                "="
                                [.op
                                   "app"
                                   [.op
                                      "app"
                                      [.op "'" [.name "req"],
                                       .name "q"],
                                    .name "p"],
                                 .op
                                   "app"
                                   [.op
                                      "app"
                                      [.op "'" [.name "req"],
                                       .name "p"],
                                    .name "p"]],
                              .op
                                ">"
                                [.op
                                   "app"
                                   [.op "'" [.name "clock"],
                                    .name "q"],
                                 .op
                                   "app"
                                   [.op
                                      "app"
                                      [.op "'" [.name "req"],
                                       .name "p"],
                                    .name "p"]]]]]))])]]]]

#print "@@ 14446 claim_ClockInvariant_12_21_32_42_53_64"
/-- <6>4. SUFFICES network[q][p]'[i]["clock"] > req'[p][p] -/
def claim_ClockInvariant_12_21_32_42_53_64 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "q", .name "n"],
                        .op
                          "=>"
                          [.op
                             "\\/"
                             [.op
                                "Contains"
                                [.op
                                   "'"
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.name "network",
                                          .name "q"],
                                       .name "p"]],
                                 .str "ack"],
                              .op
                                "\\in"
                                [.name "q",
                                 .op
                                   "app"
                                   [.op "'" [.name "ack"],
                                    .name "p"]]],
                           .op
                             "=>"
                             [.bind
                                (.all)
                                "i"
                                (.op
                                  ".."
                                  [.int 1,
                                   .op
                                     "Len"
                                     [.op
                                        "'"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"]]]])
                                (.op
                                  "=>"
                                  [.op
                                     "="
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.op
                                                 "app"
                                                 [.op
                                                    "app"
                                                    [.name "network",
                                                     .name "q"],
                                                  .name "p"]],
                                            .name "i"],
                                         .str "type"],
                                      .str "req"],
                                   .op
                                     ">"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.op
                                                 "app"
                                                 [.op
                                                    "app"
                                                    [.name "network",
                                                     .name "q"],
                                                  .name "p"]],
                                            .name "i"],
                                         .str "clock"],
                                      .op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "req"],
                                            .name "p"],
                                         .name "p"]]]),
                              .op
                                "/\\"
                                [.op
                                   "/\\"
                                   [.op
                                      "="
                                      [.op
                                         "app"
                                         [.op
                                            "app"
                                            [.op
                                               "'"
                                               [.name "req"],
                                             .name "q"],
                                          .name "p"],
                                       .op
                                         "app"
                                         [.op
                                            "app"
                                            [.op
                                               "'"
                                               [.name "req"],
                                             .name "p"],
                                          .name "p"]],
                                    .op
                                      ">"
                                      [.op
                                         "app"
                                         [.op
                                            "'"
                                            [.name "clock"],
                                          .name "q"],
                                       .op
                                         "app"
                                         [.op
                                            "app"
                                            [.op
                                               "'"
                                               [.name "req"],
                                             .name "p"],
                                          .name "p"]]],
                                 .bind
                                   (.all)
                                   "i"
                                   (.op
                                     ".."
                                     [.int 1,
                                      .op
                                        "Len"
                                        [.op
                                           "'"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "q"],
                                               .name "p"]]]])
                                   (.op
                                     "=>"
                                     [.op
                                        "="
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.op
                                                 "'"
                                                 [.op
                                                    "app"
                                                    [.op
                                                       "app"
                                                       [.name "network",
                                                        .name "q"],
                                                     .name "p"]],
                                               .name "i"],
                                            .str "type"],
                                         .str "req"],
                                      .op
                                        ">"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.op
                                                 "'"
                                                 [.op
                                                    "app"
                                                    [.op
                                                       "app"
                                                       [.name "network",
                                                        .name "q"],
                                                     .name "p"]],
                                               .name "i"],
                                            .str "clock"],
                                         .op
                                           "app"
                                           [.op
                                              "app"
                                              [.op
                                                 "'"
                                                 [.name "req"],
                                               .name "p"],
                                            .name "p"]]])]]]]))])]]]]

#print "@@ 14678 claim_ClockInvariant_12_21_32_42_53_65"
/-- <6>5. network[q][p]' = Append(network[q][p], ReqMessage(clock[n])) -/
def claim_ClockInvariant_12_21_32_42_53_65 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "q", .name "n"],
                        .op
                          "=>"
                          [.op
                             "\\/"
                             [.op
                                "Contains"
                                [.op
                                   "'"
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.name "network",
                                          .name "q"],
                                       .name "p"]],
                                 .str "ack"],
                              .op
                                "\\in"
                                [.name "q",
                                 .op
                                   "app"
                                   [.op "'" [.name "ack"],
                                    .name "p"]]],
                           .bind
                             (.all)
                             "i"
                             (.op
                               ".."
                               [.int 1,
                                .op
                                  "Len"
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]]]])
                             (.op
                               "=>"
                               [.op
                                  "="
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "q"],
                                               .name "p"]],
                                         .name "i"],
                                      .str "type"],
                                   .str "req"],
                                .op
                                  "="
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]],
                                   .op
                                     "Append"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"],
                                      .op
                                        "ReqMessage"
                                        [.op
                                           "app"
                                           [.name "clock",
                                            .name "n"]]]]])]]))])]]]]

#print "@@ 14804 claim_ClockInvariant_12_21_32_42_53_67"
/-- <6>7. network[q][p]'[i] = ReqMessage(clock[n]) -/
def claim_ClockInvariant_12_21_32_42_53_67 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "q", .name "n"],
                        .op
                          "=>"
                          [.op
                             "\\/"
                             [.op
                                "Contains"
                                [.op
                                   "'"
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.name "network",
                                          .name "q"],
                                       .name "p"]],
                                 .str "ack"],
                              .op
                                "\\in"
                                [.name "q",
                                 .op
                                   "app"
                                   [.op "'" [.name "ack"],
                                    .name "p"]]],
                           .bind
                             (.all)
                             "i"
                             (.op
                               ".."
                               [.int 1,
                                .op
                                  "Len"
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]]]])
                             (.op
                               "=>"
                               [.op
                                  "="
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "q"],
                                               .name "p"]],
                                         .name "i"],
                                      .str "type"],
                                   .str "req"],
                                .op
                                  "="
                                  [.op
                                     "app"
                                     [.op
                                        "'"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"]],
                                      .name "i"],
                                   .op
                                     "ReqMessage"
                                     [.op
                                        "app"
                                        [.name "clock",
                                         .name "n"]]]])]]))])]]]]

#print "@@ 14924 claim_ClockInvariant_12_21_32_42_53_64_qed"
/-- <6> QED of <5>3. ASSUME ... PROVE req'[q][p] = req'[p][p] /\ clock'[q] > req'[p][p] /\ \A i \in 1 .. Len(network[q][p]') : network[q][p]'[i]["type"] = "req" => network[q][p]'[i]["clock"] > req'[p][p] -/
def claim_ClockInvariant_12_21_32_42_53_64_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "q", .name "n"],
                        .op
                          "=>"
                          [.op
                             "\\/"
                             [.op
                                "Contains"
                                [.op
                                   "'"
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.name "network",
                                          .name "q"],
                                       .name "p"]],
                                 .str "ack"],
                              .op
                                "\\in"
                                [.name "q",
                                 .op
                                   "app"
                                   [.op "'" [.name "ack"],
                                    .name "p"]]],
                           .bind
                             (.all)
                             "i"
                             (.op
                               ".."
                               [.int 1,
                                .op
                                  "Len"
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]]]])
                             (.op
                               "=>"
                               [.op
                                  "="
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "q"],
                                               .name "p"]],
                                         .name "i"],
                                      .str "type"],
                                   .str "req"],
                                .op
                                  ">"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "q"],
                                               .name "p"]],
                                         .name "i"],
                                      .str "clock"],
                                   .op
                                     "app"
                                     [.op
                                        "app"
                                        [.op "'" [.name "req"],
                                         .name "p"],
                                      .name "p"]]])]]))])]]]]

#print "@@ 15048 claim_ClockInvariant_12_21_32_42_53_qed"
/-- QED of <5>3. ASSUME ... PROVE req'[q][p] = req'[p][p] /\ clock'[q] > req'[p][p] /\ \A i \in 1 .. Len(network[q][p]') : network[q][p]'[i]["type"] = "req" => network[q][p]'[i]["clock"] > req'[p][p] -/
def claim_ClockInvariant_12_21_32_42_53_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "q", .name "n"],
                        .op
                          "=>"
                          [.op
                             "\\/"
                             [.op
                                "Contains"
                                [.op
                                   "'"
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.name "network",
                                          .name "q"],
                                       .name "p"]],
                                 .str "ack"],
                              .op
                                "\\in"
                                [.name "q",
                                 .op
                                   "app"
                                   [.op "'" [.name "ack"],
                                    .name "p"]]],
                           .op
                             "/\\"
                             [.op
                                "/\\"
                                [.op
                                   "="
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.op "'" [.name "req"],
                                          .name "q"],
                                       .name "p"],
                                    .op
                                      "app"
                                      [.op
                                         "app"
                                         [.op "'" [.name "req"],
                                          .name "p"],
                                       .name "p"]],
                                 .op
                                   ">"
                                   [.op
                                      "app"
                                      [.op "'" [.name "clock"],
                                       .name "q"],
                                    .op
                                      "app"
                                      [.op
                                         "app"
                                         [.op "'" [.name "req"],
                                          .name "p"],
                                       .name "p"]]],
                              .bind
                                (.all)
                                "i"
                                (.op
                                  ".."
                                  [.int 1,
                                   .op
                                     "Len"
                                     [.op
                                        "'"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"]]]])
                                (.op
                                  "=>"
                                  [.op
                                     "="
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.op
                                                 "app"
                                                 [.op
                                                    "app"
                                                    [.name "network",
                                                     .name "q"],
                                                  .name "p"]],
                                            .name "i"],
                                         .str "type"],
                                      .str "req"],
                                   .op
                                     ">"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.op
                                                 "app"
                                                 [.op
                                                    "app"
                                                    [.name "network",
                                                     .name "q"],
                                                  .name "p"]],
                                            .name "i"],
                                         .str "clock"],
                                      .op
                                        "app"
                                        [.op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "req"],
                                            .name "p"],
                                         .name "p"]]])]]]))])]]]]

#print "@@ 15207 claim_ClockInvariant_12_21_32_42_qed"
/-- <5> QED of <4>2. CASE q = n -/
def claim_ClockInvariant_12_21_32_42_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "q", .name "n"],
                        .op
                          "'"
                          [.op
                             "ClockInvInner"
                             [.name "p", .name "q"]]]))])]]]]

#print "@@ 15252 claim_ClockInvariant_12_21_32_43"
/-- <4>3. CASE n \notin {p, q} -/
def claim_ClockInvariant_12_21_32_43 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "\\notin"
                          [.name "n",
                           .op
                             "{}"
                             [.name "p", .name "q"]],
                        .op
                          "'"
                          [.op
                             "ClockInvInner"
                             [.name "p", .name "q"]]]))])]]]]

#print "@@ 15300 claim_ClockInvariant_12_21_32_qed"
/-- <4> QED of <3>2. ASSUME ... PROVE ClockInvInner(p, q)' -/
def claim_ClockInvariant_12_21_32_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "'"
                       [.op
                          "ClockInvInner"
                          [.name "p", .name "q"]]))])]]]]

#print "@@ 15340 claim_ClockInvariant_12_21_qed"
/-- <3> QED of <2>1. ASSUME ... PROVE ClockInv' -/
def claim_ClockInvariant_12_21_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Request" [.name "n"],
                 .op "'" [.name "ClockInv"]])]]]]

#print "@@ 15365 claim_ClockInvariant_12_22_3"
/-- <3>. SUFFICES ClockInvInner(p, q)' -/
def claim_ClockInvariant_12_22_3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Enter" [.name "n"],
                 .op
                   "=>"
                   [.bind
                      (.all)
                      "p"
                      (.name "Proc")
                      (.bind
                        (.all)
                        "q"
                        (.op
                          "\\"
                          [.name "Proc",
                           .op "{}" [.name "p"]])
                        (.op
                          "'"
                          [.op
                             "ClockInvInner"
                             [.name "p", .name "q"]])),
                    .op "'" [.name "ClockInv"]]])]]]]

#print "@@ 15408 claim_ClockInvariant_12_22_31"
/-- <3>1. CASE p = n -/
def claim_ClockInvariant_12_22_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Enter" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "p", .name "n"],
                        .op
                          "'"
                          [.op
                             "ClockInvInner"
                             [.name "p", .name "q"]]]))])]]]]

#print "@@ 15453 claim_ClockInvariant_12_22_32"
/-- <3>2. CASE p # n -/
def claim_ClockInvariant_12_22_32 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Enter" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "#"
                          [.name "p", .name "n"],
                        .op
                          "'"
                          [.op
                             "ClockInvInner"
                             [.name "p", .name "q"]]]))])]]]]

#print "@@ 15498 claim_ClockInvariant_12_22_3_qed"
/-- <3> QED of <2>2. ASSUME ... PROVE ClockInv' -/
def claim_ClockInvariant_12_22_3_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Enter" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "'"
                       [.op
                          "ClockInvInner"
                          [.name "p", .name "q"]]))])]]]]

#print "@@ 15538 claim_ClockInvariant_12_22_qed"
/-- QED of <2>2. ASSUME ... PROVE ClockInv' -/
def claim_ClockInvariant_12_22_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Enter" [.name "n"],
                 .op "'" [.name "ClockInv"]])]]]]

#print "@@ 15563 claim_ClockInvariant_12_23_31"
/-- <3>1. n \in crit /\ crit' = crit \ {n} /\ network' = [network EXCEPT ![n] = Broadcast(n, RelMessage)] /\ req' = [req EXCEPT ![n][n] = 0] /\ ack' = [ack EXCEPT ![n] = {}] /\ clock' = clock /\ \A q \in Proc : ~ Contains(network[n][q], "req") /\ ~ Contains(network[q][n], "ack") -/
def claim_ClockInvariant_12_23_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .op
                   "/\\"
                   [.op
                      "/\\"
                      [.op
                         "/\\"
                         [.op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     "\\in"
                                     [.name "n", .name "crit"],
                                   .op
                                     "="
                                     [.op "'" [.name "crit"],
                                      .op
                                        "\\"
                                        [.name "crit",
                                         .op
                                           "{}"
                                           [.name "n"]]]],
                                .op
                                  "="
                                  [.op "'" [.name "network"],
                                   .except
                                     (.name "network")
                                     [([.name "n"],
                                       .op
                                         "Broadcast"
                                         [.name "n",
                                          .name "RelMessage"])]]],
                             .op
                               "="
                               [.op "'" [.name "req"],
                                .except
                                  (.name "req")
                                  [([.name "n", .name "n"],
                                    .int 0)]]],
                          .op
                            "="
                            [.op "'" [.name "ack"],
                             .except
                               (.name "ack")
                               [([.name "n"], .op "{}" [])]]],
                       .op
                         "="
                         [.op "'" [.name "clock"],
                          .name "clock"]],
                    .bind
                      (.all)
                      "q"
                      (.name "Proc")
                      (.op
                        "/\\"
                        [.op
                           "~"
                           [.op
                              "Contains"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "network",
                                     .name "n"],
                                  .name "q"],
                               .str "req"]],
                         .op
                           "~"
                           [.op
                              "Contains"
                              [.op
                                 "app"
                                 [.op
                                    "app"
                                    [.name "network",
                                     .name "q"],
                                  .name "n"],
                               .str "ack"]]])]])]]]]

#print "@@ 15668 claim_ClockInvariant_12_23_3"
/-- <3>. RelMessage \in Message /\ RelMessage["type"] = "rel" -/
def claim_ClockInvariant_12_23_3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .op
                   "/\\"
                   [.op
                      "\\in"
                      [.name "RelMessage", .name "Message"],
                    .op
                      "="
                      [.op
                         "app"
                         [.name "RelMessage", .str "type"],
                       .str "rel"]]])]]]]

#print "@@ 15703 claim_ClockInvariant_12_23_32_41_51"
/-- <5>1. ASSUME ... PROVE network[p][q]'[i]["clock"] = req'[p][p] -/
def claim_ClockInvariant_12_23_32_41_51 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "p", .name "n"],
                        .bind
                          (.all)
                          "i"
                          (.op
                            ".."
                            [.int 1,
                             .op
                               "Len"
                               [.op
                                  "'"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"]]]])
                          (.op
                            "=>"
                            [.op
                               "="
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op
                                        "'"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "p"],
                                            .name "q"]],
                                      .name "i"],
                                   .str "type"],
                                .str "req"],
                             .op
                               "="
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op
                                        "'"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "p"],
                                            .name "q"]],
                                      .name "i"],
                                   .str "clock"],
                                .op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "req"],
                                      .name "p"],
                                   .name "p"]]])]))])]]]]

#print "@@ 15804 claim_ClockInvariant_12_23_32_41_52"
/-- <5>2. ~ (Contains(network[q][p], "ack")' \/ q \in ack'[p]) -/
def claim_ClockInvariant_12_23_32_41_52 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "p", .name "n"],
                        .op
                          "~"
                          [.op
                             "\\/"
                             [.op
                                "'"
                                [.op
                                   "Contains"
                                   [.op
                                      "app"
                                      [.op
                                         "app"
                                         [.name "network",
                                          .name "q"],
                                       .name "p"],
                                    .str "ack"]],
                              .op
                                "\\in"
                                [.name "q",
                                 .op
                                   "app"
                                   [.op "'" [.name "ack"],
                                    .name "p"]]]]]))])]]]]

#print "@@ 15867 claim_ClockInvariant_12_23_32_41_53"
/-- <5>3. p \in crit' => beats(p, q)' -/
def claim_ClockInvariant_12_23_32_41_53 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "p", .name "n"],
                        .op
                          "=>"
                          [.op
                             "\\in"
                             [.name "p",
                              .op "'" [.name "crit"]],
                           .op
                             "'"
                             [.op
                                "beats"
                                [.name "p",
                                 .name "q"]]]]))])]]]]

#print "@@ 15919 claim_ClockInvariant_12_23_32_41_qed"
/-- <5> QED of <4>1. CASE p = n -/
def claim_ClockInvariant_12_23_32_41_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "="
                          [.name "p", .name "n"],
                        .op
                          "'"
                          [.op
                             "ClockInvInner"
                             [.name "p", .name "q"]]]))])]]]]

#print "@@ 15964 claim_ClockInvariant_12_23_32_42_51"
/-- <5>1. UNCHANGED <<network[p][q], req[p][p], req[q][p], req[p][q], ack[p], clock>> /\ (p \in crit' <=> p \in crit) -/
def claim_ClockInvariant_12_23_32_42_51 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "#"
                          [.name "n", .name "p"],
                        .op
                          "/\\"
                          [.op
                             "UNCHANGED"
                             [.op
                                "<<>>"
                                [.op
                                   "app"
                                   [.op
                                      "app"
                                      [.name "network",
                                       .name "p"],
                                    .name "q"],
                                 .op
                                   "app"
                                   [.op
                                      "app"
                                      [.name "req", .name "p"],
                                    .name "p"],
                                 .op
                                   "app"
                                   [.op
                                      "app"
                                      [.name "req", .name "q"],
                                    .name "p"],
                                 .op
                                   "app"
                                   [.op
                                      "app"
                                      [.name "req", .name "p"],
                                    .name "q"],
                                 .op
                                   "app"
                                   [.name "ack", .name "p"],
                                 .name "clock"]],
                           .op
                             "<=>"
                             [.op
                                "\\in"
                                [.name "p",
                                 .op "'" [.name "crit"]],
                              .op
                                "\\in"
                                [.name "p",
                                 .name "crit"]]]]))])]]]]

#print "@@ 16049 claim_ClockInvariant_12_23_32_42_52"
/-- <5>2. n # q => network'[q][p] = network[q][p] -/
def claim_ClockInvariant_12_23_32_42_52 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "#"
                          [.name "n", .name "p"],
                        .op
                          "=>"
                          [.op
                             "#"
                             [.name "n", .name "q"],
                           .op
                             "="
                             [.op
                                "app"
                                [.op
                                   "app"
                                   [.op "'" [.name "network"],
                                    .name "q"],
                                 .name "p"],
                              .op
                                "app"
                                [.op
                                   "app"
                                   [.name "network", .name "q"],
                                 .name "p"]]]]))])]]]]

#print "@@ 16109 claim_ClockInvariant_12_23_32_42_53"
/-- <5>3. (Contains(network'[n][p], "ack") <=> Contains(network[n][p], "ack")) /\ (Precedes(network'[n][p], "ack", "req") <=> Precedes(network[n][p], "ack", "req")) -/
def claim_ClockInvariant_12_23_32_42_53 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "#"
                          [.name "n", .name "p"],
                        .op
                          "/\\"
                          [.op
                             "<=>"
                             [.op
                                "Contains"
                                [.op
                                   "app"
                                   [.op
                                      "app"
                                      [.op
                                         "'"
                                         [.name "network"],
                                       .name "n"],
                                    .name "p"],
                                 .str "ack"],
                              .op
                                "Contains"
                                [.op
                                   "app"
                                   [.op
                                      "app"
                                      [.name "network",
                                       .name "n"],
                                    .name "p"],
                                 .str "ack"]],
                           .op
                             "<=>"
                             [.op
                                "Precedes"
                                [.op
                                   "app"
                                   [.op
                                      "app"
                                      [.op
                                         "'"
                                         [.name "network"],
                                       .name "n"],
                                    .name "p"],
                                 .str "ack",
                                 .str "req"],
                              .op
                                "Precedes"
                                [.op
                                   "app"
                                   [.op
                                      "app"
                                      [.name "network",
                                       .name "n"],
                                    .name "p"],
                                 .str "ack",
                                 .str "req"]]]]))])]]]]

#print "@@ 16201 claim_ClockInvariant_12_23_32_42_54"
/-- <5>4. \A i \in 1 .. Len(network'[n][p]) : network'[n][p][i]["type"] # "req" -/
def claim_ClockInvariant_12_23_32_42_54 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "#"
                          [.name "n", .name "p"],
                        .bind
                          (.all)
                          "i"
                          (.op
                            ".."
                            [.int 1,
                             .op
                               "Len"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "network"],
                                      .name "n"],
                                   .name "p"]]])
                          (.op
                            "#"
                            [.op
                               "app"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op
                                           "'"
                                           [.name "network"],
                                         .name "n"],
                                      .name "p"],
                                   .name "i"],
                                .str "type"],
                             .str "req"])]))])]]]]

#print "@@ 16274 claim_ClockInvariant_12_23_32_42_qed"
/-- <5> QED of <4>2. CASE n # p -/
def claim_ClockInvariant_12_23_32_42_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "=>"
                       [.op
                          "#"
                          [.name "n", .name "p"],
                        .op
                          "'"
                          [.op
                             "ClockInvInner"
                             [.name "p", .name "q"]]]))])]]]]

#print "@@ 16319 claim_ClockInvariant_12_23_32_qed"
/-- <4> QED of <3>2. ASSUME ... PROVE ClockInvInner(p, q)' -/
def claim_ClockInvariant_12_23_32_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .bind
                   (.all)
                   "p"
                   (.name "Proc")
                   (.bind
                     (.all)
                     "q"
                     (.op
                       "\\"
                       [.name "Proc",
                        .op "{}" [.name "p"]])
                     (.op
                       "'"
                       [.op
                          "ClockInvInner"
                          [.name "p", .name "q"]]))])]]]]

#print "@@ 16359 claim_ClockInvariant_12_23_qed"
/-- <3> QED of <2>3. ASSUME ... PROVE ClockInv' -/
def claim_ClockInvariant_12_23_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.op
                "=>"
                [.op "Exit" [.name "n"],
                 .op "'" [.name "ClockInv"]])]]]]

#print "@@ 16384 claim_ClockInvariant_12_24_31"
/-- <3>1. network[k][n] # <<>> /\ Head(network[k][n])["type"] = "req" /\ req' = [req EXCEPT ![n][k] = Head(network[k][n])["clock"]] /\ clock' = [clock EXCEPT ![n] = IF Head(network[k][n])["clock"] > clock[n] THEN Head(network[k][n])["clock"] + 1 ELSE clock[n] + 1] /\ network' = [network EXCEPT ![k][n] = Tail(@), ![n][k] = Append(@, AckMessage)] /\ UNCHANGED <<ack, crit>> /\ Contains(network[k][n], "req") -/
def claim_ClockInvariant_12_24_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "/\\"
                           [.op
                              "/\\"
                              [.op
                                 "/\\"
                                 [.op
                                    "/\\"
                                    [.op
                                       "#"
                                       [.op
                                          "app"
                                          [.op
                                             "app"
                                             [.name "network",
                                              .name "k"],
                                           .name "n"],
                                        .op "<<>>" []],
                                     .op
                                       "="
                                       [.op
                                          "app"
                                          [.op
                                             "Head"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "k"],
                                                 .name "n"]],
                                           .str "type"],
                                        .str "req"]],
                                  .op
                                    "="
                                    [.op "'" [.name "req"],
                                     .except
                                       (.name "req")
                                       [([.name "n", .name "k"],
                                         .op
                                           "app"
                                           [.op
                                              "Head"
                                              [.op
                                                 "app"
                                                 [.op
                                                    "app"
                                                    [.name "network",
                                                     .name "k"],
                                                  .name "n"]],
                                            .str "clock"])]]],
                               .op
                                 "="
                                 [.op "'" [.name "clock"],
                                  .except
                                    (.name "clock")
                                    [([.name "n"],
                                      .op
                                        "IF"
                                        [.op
                                           ">"
                                           [.op
                                              "app"
                                              [.op
                                                 "Head"
                                                 [.op
                                                    "app"
                                                    [.op
                                                       "app"
                                                       [.name "network",
                                                        .name "k"],
                                                     .name "n"]],
                                               .str "clock"],
                                            .op
                                              "app"
                                              [.name "clock",
                                               .name "n"]],
                                         .op
                                           "+"
                                           [.op
                                              "app"
                                              [.op
                                                 "Head"
                                                 [.op
                                                    "app"
                                                    [.op
                                                       "app"
                                                       [.name "network",
                                                        .name "k"],
                                                     .name "n"]],
                                               .str "clock"],
                                            .int 1],
                                         .op
                                           "+"
                                           [.op
                                              "app"
                                              [.name "clock",
                                               .name "n"],
                                            .int 1]])]]],
                            .op
                              "="
                              [.op "'" [.name "network"],
                               .except
                                 (.name "network")
                                 [([.name "k", .name "n"],
                                   .op "Tail" [.name "@"]),
                                  ([.name "n", .name "k"],
                                   .op
                                     "Append"
                                     [.name "@",
                                      .name "AckMessage"])]]],
                         .op
                           "UNCHANGED"
                           [.op
                              "<<>>"
                              [.name "ack", .name "crit"]]],
                      .op
                        "Contains"
                        [.op
                           "app"
                           [.op
                              "app"
                              [.name "network", .name "k"],
                            .name "n"],
                         .str "req"]]]))]]]]

#print "@@ 16546 claim_ClockInvariant_12_24_3a"
/-- <3>a. ClockInvInner(k, n) -/
def claim_ClockInvariant_12_24_3a : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .op
                     "ClockInvInner"
                     [.name "k", .name "n"]]))]]]]

#print "@@ 16582 claim_ClockInvariant_12_24_32"
/-- <3>2. Head(network[k][n])["clock"] = req[k][k] -/
def claim_ClockInvariant_12_24_32 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .op
                     "="
                     [.op
                        "app"
                        [.op
                           "Head"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "network", .name "k"],
                               .name "n"]],
                         .str "clock"],
                      .op
                        "app"
                        [.op
                           "app"
                           [.name "req", .name "k"],
                         .name "k"]]]))]]]]

#print "@@ 16634 claim_ClockInvariant_12_24_33"
/-- <3>3. req[k][k] > 0 /\ (n \notin ack[k] /\ k \notin crit) -/
def claim_ClockInvariant_12_24_33 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .op
                     "/\\"
                     [.op
                        ">"
                        [.op
                           "app"
                           [.op
                              "app"
                              [.name "req", .name "k"],
                            .name "k"],
                         .int 0],
                      .op
                        "/\\"
                        [.op
                           "\\notin"
                           [.name "n",
                            .op
                              "app"
                              [.name "ack", .name "k"]],
                         .op
                           "\\notin"
                           [.name "k", .name "crit"]]]]))]]]]

#print "@@ 16689 claim_ClockInvariant_12_24_3"
/-- <3>. AckMessage \in Message /\ AckMessage["type"] = "ack" -/
def claim_ClockInvariant_12_24_3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .op
                     "/\\"
                     [.op
                        "\\in"
                        [.name "AckMessage", .name "Message"],
                      .op
                        "="
                        [.op
                           "app"
                           [.name "AckMessage", .str "type"],
                         .str "ack"]]]))]]]]

#print "@@ 16733 claim_ClockInvariant_12_24_34_4"
/-- <4>. ClockInvInner(p, q) /\ UNCHANGED req[p][p] -/
def claim_ClockInvariant_12_24_34_4 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "/\\"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "UNCHANGED"
                            [.op
                               "app"
                               [.op
                                  "app"
                                  [.name "req", .name "p"],
                                .name "p"]]]))]))]]]]

#print "@@ 16790 claim_ClockInvariant_12_24_34_41_51"
/-- <5>1. network[p][q]' = Tail(network[p][q]) -/
def claim_ClockInvariant_12_24_34_41_51 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "k"],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            "="
                            [.op
                               "'"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "p"],
                                   .name "q"]],
                             .op
                               "Tail"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "p"],
                                   .name "q"]]]]))]))]]]]

#print "@@ 16864 claim_ClockInvariant_12_24_34_41_52"
/-- <5>2. ~ Contains(network[p][q]', "req") -/
def claim_ClockInvariant_12_24_34_41_52 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "k"],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            "~"
                            [.op
                               "Contains"
                               [.op
                                  "'"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"]],
                                .str "req"]]]))]))]]]]

#print "@@ 16932 claim_ClockInvariant_12_24_34_41_53"
/-- <5>3. clock'[q] > req'[p][p] -/
def claim_ClockInvariant_12_24_34_41_53 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "k"],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            ">"
                            [.op
                               "app"
                               [.op "'" [.name "clock"],
                                .name "q"],
                             .op
                               "app"
                               [.op
                                  "app"
                                  [.op "'" [.name "req"],
                                   .name "p"],
                                .name "p"]]]))]))]]]]

#print "@@ 16999 claim_ClockInvariant_12_24_34_41_54"
/-- <5>4. req'[q][p] = req'[p][p] /\ q \notin ack'[p] /\ p \notin crit' -/
def claim_ClockInvariant_12_24_34_41_54 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "k"],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.op "'" [.name "req"],
                                         .name "q"],
                                      .name "p"],
                                   .op
                                     "app"
                                     [.op
                                        "app"
                                        [.op "'" [.name "req"],
                                         .name "p"],
                                      .name "p"]],
                                .op
                                  "\\notin"
                                  [.name "q",
                                   .op
                                     "app"
                                     [.op "'" [.name "ack"],
                                      .name "p"]]],
                             .op
                               "\\notin"
                               [.name "p",
                                .op
                                  "'"
                                  [.name "crit"]]]]))]))]]]]

#print "@@ 17086 claim_ClockInvariant_12_24_34_41_55_61"
/-- <6>1. ~ Len(network[q][p]') < i -/
def claim_ClockInvariant_12_24_34_41_55_61 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "k"],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            "=>"
                            [.op
                               "Precedes"
                               [.op
                                  "'"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"]],
                                .str "ack",
                                .str "req"],
                             .bind
                               (.all)
                               "i"
                               (.op
                                 ".."
                                 [.int 1,
                                  .op
                                    "Len"
                                    [.op
                                       "'"
                                       [.op
                                          "app"
                                          [.op
                                             "app"
                                             [.name "network",
                                              .name "q"],
                                           .name "p"]]]])
                               (.op
                                 "=>"
                                 [.op
                                    "="
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.op
                                             "'"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "p"]],
                                           .name "i"],
                                        .str "type"],
                                     .str "req"],
                                  .op
                                    "~"
                                    [.op
                                       "<"
                                       [.op
                                          "Len"
                                          [.op
                                             "'"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "p"]]],
                                        .name "i"]]])]]))]))]]]]

#print "@@ 17208 claim_ClockInvariant_12_24_34_41_55_62"
/-- <6>2. Len(network[q][p]') \in 1 .. Len(network[q][p]') /\ network[q][p]'[Len(network[q][p]')]["type"] = "ack" -/
def claim_ClockInvariant_12_24_34_41_55_62 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "k"],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            "=>"
                            [.op
                               "Precedes"
                               [.op
                                  "'"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"]],
                                .str "ack",
                                .str "req"],
                             .bind
                               (.all)
                               "i"
                               (.op
                                 ".."
                                 [.int 1,
                                  .op
                                    "Len"
                                    [.op
                                       "'"
                                       [.op
                                          "app"
                                          [.op
                                             "app"
                                             [.name "network",
                                              .name "q"],
                                           .name "p"]]]])
                               (.op
                                 "=>"
                                 [.op
                                    "="
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.op
                                             "'"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "p"]],
                                           .name "i"],
                                        .str "type"],
                                     .str "req"],
                                  .op
                                    "/\\"
                                    [.op
                                       "\\in"
                                       [.op
                                          "Len"
                                          [.op
                                             "'"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "p"]]],
                                        .op
                                          ".."
                                          [.int 1,
                                           .op
                                             "Len"
                                             [.op
                                                "'"
                                                [.op
                                                   "app"
                                                   [.op
                                                      "app"
                                                      [.name "network",
                                                       .name "q"],
                                                    .name "p"]]]]],
                                     .op
                                       "="
                                       [.op
                                          "app"
                                          [.op
                                             "app"
                                             [.op
                                                "'"
                                                [.op
                                                   "app"
                                                   [.op
                                                      "app"
                                                      [.name "network",
                                                       .name "q"],
                                                    .name "p"]],
                                              .op
                                                "Len"
                                                [.op
                                                   "'"
                                                   [.op
                                                      "app"
                                                      [.op
                                                         "app"
                                                         [.name "network",
                                                          .name "q"],
                                                       .name "p"]]]],
                                           .str "type"],
                                        .str "ack"]]])]]))]))]]]]

#print "@@ 17371 claim_ClockInvariant_12_24_34_41_55_qed"
/-- <6> QED of <5>5. ASSUME ... PROVE FALSE -/
def claim_ClockInvariant_12_24_34_41_55_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "k"],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            "=>"
                            [.op
                               "Precedes"
                               [.op
                                  "'"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"]],
                                .str "ack",
                                .str "req"],
                             .bind
                               (.all)
                               "i"
                               (.op
                                 ".."
                                 [.int 1,
                                  .op
                                    "Len"
                                    [.op
                                       "'"
                                       [.op
                                          "app"
                                          [.op
                                             "app"
                                             [.name "network",
                                              .name "q"],
                                           .name "p"]]]])
                               (.op
                                 "=>"
                                 [.op
                                    "="
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.op
                                             "'"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "p"]],
                                           .name "i"],
                                        .str "type"],
                                     .str "req"],
                                  .bool false])]]))]))]]]]

#print "@@ 17478 claim_ClockInvariant_12_24_34_41_qed"
/-- <5> QED of <4>1. CASE p = k /\ q = n -/
def claim_ClockInvariant_12_24_34_41_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "k"],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            "'"
                            [.op
                               "ClockInvInner"
                               [.name "p", .name "q"]]]))]))]]]]

#print "@@ 17537 claim_ClockInvariant_12_24_34_42"
/-- <4>2. CASE p = k /\ q # n -/
def claim_ClockInvariant_12_24_34_42 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "k"],
                             .op
                               "#"
                               [.name "q", .name "n"]],
                          .op
                            "'"
                            [.op
                               "ClockInvInner"
                               [.name "p", .name "q"]]]))]))]]]]

#print "@@ 17596 claim_ClockInvariant_12_24_34_43_51"
/-- <5>1. network[p][q]' = Append(network[p][q], AckMessage) /\ UNCHANGED <<req[q][p], clock[q], ack>> -/
def claim_ClockInvariant_12_24_34_43_51 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "="
                               [.name "q", .name "k"]],
                          .op
                            "/\\"
                            [.op
                               "="
                               [.op
                                  "'"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"]],
                                .op
                                  "Append"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "p"],
                                      .name "q"],
                                   .name "AckMessage"]],
                             .op
                               "UNCHANGED"
                               [.op
                                  "<<>>"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "req",
                                         .name "q"],
                                      .name "p"],
                                   .op
                                     "app"
                                     [.name "clock", .name "q"],
                                   .name "ack"]]]]))]))]]]]

#print "@@ 17688 claim_ClockInvariant_12_24_34_43_52"
/-- <5>2. ASSUME ... PROVE i \in 1 .. Len(network[p][q]) /\ network[p][q]'[i] = network[p][q][i] -/
def claim_ClockInvariant_12_24_34_43_52 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "="
                               [.name "q", .name "k"]],
                          .bind
                            (.all)
                            "i"
                            (.op
                              ".."
                              [.int 1,
                               .op
                                 "Len"
                                 [.op
                                    "'"
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.name "network",
                                           .name "p"],
                                        .name "q"]]]])
                            (.op
                              "=>"
                              [.op
                                 "="
                                 [.op
                                    "app"
                                    [.op
                                       "app"
                                       [.op
                                          "'"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "p"],
                                              .name "q"]],
                                        .name "i"],
                                     .str "type"],
                                  .str "req"],
                               .op
                                 "/\\"
                                 [.op
                                    "\\in"
                                    [.name "i",
                                     .op
                                       ".."
                                       [.int 1,
                                        .op
                                          "Len"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "p"],
                                              .name "q"]]]],
                                  .op
                                    "="
                                    [.op
                                       "app"
                                       [.op
                                          "'"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "p"],
                                              .name "q"]],
                                        .name "i"],
                                     .op
                                       "app"
                                       [.op
                                          "app"
                                          [.op
                                             "app"
                                             [.name "network",
                                              .name "p"],
                                           .name "q"],
                                        .name "i"]]]])]))]))]]]]

#print "@@ 17820 claim_ClockInvariant_12_24_34_43_53"
/-- <5>3. network[q][p]' = Tail(network[q][p]) /\ Head(network[q][p])["type"] = "req" /\ network[q][p] # <<>> -/
def claim_ClockInvariant_12_24_34_43_53 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "="
                               [.name "q", .name "k"]],
                          .op
                            "/\\"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]],
                                   .op
                                     "Tail"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]]],
                                .op
                                  "="
                                  [.op
                                     "app"
                                     [.op
                                        "Head"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"]],
                                      .str "type"],
                                   .str "req"]],
                             .op
                               "#"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "q"],
                                   .name "p"],
                                .op "<<>>" []]]]))]))]]]]

#print "@@ 17923 claim_ClockInvariant_12_24_34_43_54"
/-- <5>4. Contains(network[q][p]', "ack") <=> Contains(network[q][p], "ack") -/
def claim_ClockInvariant_12_24_34_43_54 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "="
                               [.name "q", .name "k"]],
                          .op
                            "<=>"
                            [.op
                               "Contains"
                               [.op
                                  "'"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"]],
                                .str "ack"],
                             .op
                               "Contains"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "q"],
                                   .name "p"],
                                .str "ack"]]]))]))]]]]

#print "@@ 18001 claim_ClockInvariant_12_24_34_43_55"
/-- <5>5. ~ Contains(network[q][p]', "req") -/
def claim_ClockInvariant_12_24_34_43_55 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "="
                               [.name "q", .name "k"]],
                          .op
                            "~"
                            [.op
                               "Contains"
                               [.op
                                  "'"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"]],
                                .str "req"]]]))]))]]]]

#print "@@ 18069 claim_ClockInvariant_12_24_34_43_57_6"
/-- <6>. p \in crit /\ q \in ack[p] /\ ~ Contains(network[q][p], "ack") -/
def claim_ClockInvariant_12_24_34_43_57_6 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "="
                               [.name "q", .name "k"]],
                          .op
                            "=>"
                            [.op
                               "\\in"
                               [.name "p",
                                .op "'" [.name "crit"]],
                             .op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     "\\in"
                                     [.name "p", .name "crit"],
                                   .op
                                     "\\in"
                                     [.name "q",
                                      .op
                                        "app"
                                        [.name "ack",
                                         .name "p"]]],
                                .op
                                  "~"
                                  [.op
                                     "Contains"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"],
                                      .str "ack"]]]]]))]))]]]]

#print "@@ 18155 claim_ClockInvariant_12_24_34_43_57_6_u2"
/-- <6>. Precedes(network[q][p], "ack", "req") -/
def claim_ClockInvariant_12_24_34_43_57_6_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "="
                               [.name "q", .name "k"]],
                          .op
                            "=>"
                            [.op
                               "\\in"
                               [.name "p",
                                .op "'" [.name "crit"]],
                             .op
                               "Precedes"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "q"],
                                   .name "p"],
                                .str "ack",
                                .str "req"]]]))]))]]]]

#print "@@ 18226 claim_ClockInvariant_12_24_34_43_57_6_u3"
/-- <6>. req'[p][q] > req[p][p] -/
def claim_ClockInvariant_12_24_34_43_57_6_u3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "="
                               [.name "q", .name "k"]],
                          .op
                            "=>"
                            [.op
                               "\\in"
                               [.name "p",
                                .op "'" [.name "crit"]],
                             .op
                               ">"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.op "'" [.name "req"],
                                      .name "p"],
                                   .name "q"],
                                .op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "req", .name "p"],
                                   .name "p"]]]]))]))]]]]

#print "@@ 18301 claim_ClockInvariant_12_24_34_43_57_qed"
/-- <6> QED of <5>7. ASSUME ... PROVE beats(p, q)' -/
def claim_ClockInvariant_12_24_34_43_57_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "="
                               [.name "q", .name "k"]],
                          .op
                            "=>"
                            [.op
                               "\\in"
                               [.name "p",
                                .op "'" [.name "crit"]],
                             .op
                               "'"
                               [.op
                                  "beats"
                                  [.name "p",
                                   .name "q"]]]]))]))]]]]

#print "@@ 18367 claim_ClockInvariant_12_24_34_43_qed"
/-- <5> QED of <4>3. CASE p = n /\ q = k -/
def claim_ClockInvariant_12_24_34_43_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "="
                               [.name "q", .name "k"]],
                          .op
                            "'"
                            [.op
                               "ClockInvInner"
                               [.name "p", .name "q"]]]))]))]]]]

#print "@@ 18426 claim_ClockInvariant_12_24_34_44"
/-- <4>4. CASE p = n /\ q # k -/
def claim_ClockInvariant_12_24_34_44 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "="
                               [.name "p", .name "n"],
                             .op
                               "#"
                               [.name "q", .name "k"]],
                          .op
                            "'"
                            [.op
                               "ClockInvInner"
                               [.name "p", .name "q"]]]))]))]]]]

#print "@@ 18485 claim_ClockInvariant_12_24_34_45_5"
/-- <5>. UNCHANGED <<network[p][q], network[q][p], req[p][q], req[q][p], ack, crit>> -/
def claim_ClockInvariant_12_24_34_45_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "\\notin"
                               [.name "p",
                                .op
                                  "{}"
                                  [.name "n", .name "k"]],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            "UNCHANGED"
                            [.op
                               "<<>>"
                               [.op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "p"],
                                   .name "q"],
                                .op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "network",
                                      .name "q"],
                                   .name "p"],
                                .op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "req", .name "p"],
                                   .name "q"],
                                .op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "req", .name "q"],
                                   .name "p"],
                                .name "ack",
                                .name "crit"]]]))]))]]]]

#print "@@ 18574 claim_ClockInvariant_12_24_34_45_5_u2"
/-- <5>. clock[q] > req[p][p] => clock'[q] > req[p][p] -/
def claim_ClockInvariant_12_24_34_45_5_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "\\notin"
                               [.name "p",
                                .op
                                  "{}"
                                  [.name "n", .name "k"]],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            "=>"
                            [.op
                               ">"
                               [.op
                                  "app"
                                  [.name "clock", .name "q"],
                                .op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "req", .name "p"],
                                   .name "p"]],
                             .op
                               ">"
                               [.op
                                  "app"
                                  [.op "'" [.name "clock"],
                                   .name "q"],
                                .op
                                  "app"
                                  [.op
                                     "app"
                                     [.name "req", .name "p"],
                                   .name "p"]]]]))]))]]]]

#print "@@ 18656 claim_ClockInvariant_12_24_34_45_qed"
/-- <5> QED of <4>5. CASE p \notin {n, k} /\ q = n -/
def claim_ClockInvariant_12_24_34_45_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "\\notin"
                               [.name "p",
                                .op
                                  "{}"
                                  [.name "n", .name "k"]],
                             .op
                               "="
                               [.name "q", .name "n"]],
                          .op
                            "'"
                            [.op
                               "ClockInvInner"
                               [.name "p", .name "q"]]]))]))]]]]

#print "@@ 18718 claim_ClockInvariant_12_24_34_46"
/-- <4>6. CASE p \notin {n, k} /\ q # n -/
def claim_ClockInvariant_12_24_34_46 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "/\\"
                            [.op
                               "\\notin"
                               [.name "p",
                                .op
                                  "{}"
                                  [.name "n", .name "k"]],
                             .op
                               "#"
                               [.name "q", .name "n"]],
                          .op
                            "'"
                            [.op
                               "ClockInvInner"
                               [.name "p", .name "q"]]]))]))]]]]

#print "@@ 18780 claim_ClockInvariant_12_24_34_qed"
/-- <4> QED of <3>4. ASSUME ... PROVE ClockInvInner(p, q)' -/
def claim_ClockInvariant_12_24_34_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "'"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"]]))]))]]]]

#print "@@ 18829 claim_ClockInvariant_12_24_qed"
/-- <3> QED of <2>4. ASSUME ... PROVE ClockInv' -/
def claim_ClockInvariant_12_24_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRequest"
                     [.name "n", .name "k"],
                   .op "'" [.name "ClockInv"]]))]]]]

#print "@@ 18863 claim_ClockInvariant_12_25_31"
/-- <3>1. network[k][n] # <<>> /\ Head(network[k][n])["type"] = "ack" /\ ack' = [ack EXCEPT ![n] = @ \cup {k}] /\ network' = [network EXCEPT ![k][n] = Tail(@)] /\ UNCHANGED <<clock, req, crit>> /\ Contains(network[k][n], "ack") -/
def claim_ClockInvariant_12_25_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "/\\"
                           [.op
                              "/\\"
                              [.op
                                 "/\\"
                                 [.op
                                    "#"
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.name "network",
                                           .name "k"],
                                        .name "n"],
                                     .op "<<>>" []],
                                  .op
                                    "="
                                    [.op
                                       "app"
                                       [.op
                                          "Head"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "k"],
                                              .name "n"]],
                                        .str "type"],
                                     .str "ack"]],
                               .op
                                 "="
                                 [.op "'" [.name "ack"],
                                  .except
                                    (.name "ack")
                                    [([.name "n"],
                                      .op
                                        "\\cup"
                                        [.name "@",
                                         .op
                                           "{}"
                                           [.name "k"]])]]],
                            .op
                              "="
                              [.op "'" [.name "network"],
                               .except
                                 (.name "network")
                                 [([.name "k", .name "n"],
                                   .op "Tail" [.name "@"])]]],
                         .op
                           "UNCHANGED"
                           [.op
                              "<<>>"
                              [.name "clock",
                               .name "req",
                               .name "crit"]]],
                      .op
                        "Contains"
                        [.op
                           "app"
                           [.op
                              "app"
                              [.name "network", .name "k"],
                            .name "n"],
                         .str "ack"]]]))]]]]

#print "@@ 18966 claim_ClockInvariant_12_25_32_41_51"
/-- <5>1. network[q][p] # <<>> /\ Head(network[q][p])["type"] = "ack" /\ Contains(network[q][p], "ack") /\ network[q][p]' = Tail(network[q][p]) /\ UNCHANGED <<network[p][q], clock, req, crit>> -/
def claim_ClockInvariant_12_25_32_41_51 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "n"],
                                .op
                                  "="
                                  [.name "q", .name "k"]],
                             .op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     "/\\"
                                     [.op
                                        "/\\"
                                        [.op
                                           "#"
                                           [.op
                                              "app"
                                              [.op
                                                 "app"
                                                 [.name "network",
                                                  .name "q"],
                                               .name "p"],
                                            .op "<<>>" []],
                                         .op
                                           "="
                                           [.op
                                              "app"
                                              [.op
                                                 "Head"
                                                 [.op
                                                    "app"
                                                    [.op
                                                       "app"
                                                       [.name "network",
                                                        .name "q"],
                                                     .name "p"]],
                                               .str "type"],
                                            .str "ack"]],
                                      .op
                                        "Contains"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"],
                                         .str "ack"]],
                                   .op
                                     "="
                                     [.op
                                        "'"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"]],
                                      .op
                                        "Tail"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"]]]],
                                .op
                                  "UNCHANGED"
                                  [.op
                                     "<<>>"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "p"],
                                         .name "q"],
                                      .name "clock",
                                      .name "req",
                                      .name "crit"]]]]]))]))]]]]

#print "@@ 19102 claim_ClockInvariant_12_25_32_41_52"
/-- <5>2. ASSUME ... PROVE Precedes(network[q][p], "ack", "req") -/
def claim_ClockInvariant_12_25_32_41_52 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "n"],
                                .op
                                  "="
                                  [.name "q", .name "k"]],
                             .op
                               "=>"
                               [.op
                                  "Precedes"
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]],
                                   .str "ack",
                                   .str "req"],
                                .op
                                  "Precedes"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"],
                                   .str "ack",
                                   .str "req"]]]]))]))]]]]

#print "@@ 19187 claim_ClockInvariant_12_25_32_41_53"
/-- <5>3. ASSUME ... PROVE i + 1 \in 1 .. Len(network[q][p]) /\ network[q][p]'[i] = network[q][p][i + 1] -/
def claim_ClockInvariant_12_25_32_41_53 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "n"],
                                .op
                                  "="
                                  [.name "q", .name "k"]],
                             .bind
                               (.all)
                               "i"
                               (.op
                                 ".."
                                 [.int 1,
                                  .op
                                    "Len"
                                    [.op
                                       "'"
                                       [.op
                                          "app"
                                          [.op
                                             "app"
                                             [.name "network",
                                              .name "q"],
                                           .name "p"]]]])
                               (.op
                                 "=>"
                                 [.op
                                    "="
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.op
                                             "'"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "p"]],
                                           .name "i"],
                                        .str "type"],
                                     .str "req"],
                                  .op
                                    "/\\"
                                    [.op
                                       "\\in"
                                       [.op
                                          "+"
                                          [.name "i", .int 1],
                                        .op
                                          ".."
                                          [.int 1,
                                           .op
                                             "Len"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "p"]]]],
                                     .op
                                       "="
                                       [.op
                                          "app"
                                          [.op
                                             "'"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "p"]],
                                           .name "i"],
                                        .op
                                          "app"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "q"],
                                              .name "p"],
                                           .op
                                             "+"
                                             [.name "i",
                                              .int 1]]]]])]]))]))]]]]

#print "@@ 19329 claim_ClockInvariant_12_25_32_41_qed"
/-- <5> QED of <4>1. CASE p = n /\ q = k -/
def claim_ClockInvariant_12_25_32_41_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "n"],
                                .op
                                  "="
                                  [.name "q", .name "k"]],
                             .op
                               "'"
                               [.op
                                  "ClockInvInner"
                                  [.name "p",
                                   .name "q"]]]]))]))]]]]

#print "@@ 19394 claim_ClockInvariant_12_25_32_42_51"
/-- <5>1. UNCHANGED <<network[q][p], ack[p], clock, req, crit>> -/
def claim_ClockInvariant_12_25_32_42_51 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "k"],
                                .op
                                  "="
                                  [.name "q", .name "n"]],
                             .op
                               "UNCHANGED"
                               [.op
                                  "<<>>"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"],
                                   .op
                                     "app"
                                     [.name "ack", .name "p"],
                                   .name "clock",
                                   .name "req",
                                   .name "crit"]]]]))]))]]]]

#print "@@ 19470 claim_ClockInvariant_12_25_32_42_52"
/-- <5>2. ASSUME ... PROVE i + 1 \in 1 .. Len(network[p][q]) /\ network[p][q]'[i] = network[p][q][i + 1] -/
def claim_ClockInvariant_12_25_32_42_52 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "k"],
                                .op
                                  "="
                                  [.name "q", .name "n"]],
                             .bind
                               (.all)
                               "i"
                               (.op
                                 ".."
                                 [.int 1,
                                  .op
                                    "Len"
                                    [.op
                                       "'"
                                       [.op
                                          "app"
                                          [.op
                                             "app"
                                             [.name "network",
                                              .name "p"],
                                           .name "q"]]]])
                               (.op
                                 "/\\"
                                 [.op
                                    "\\in"
                                    [.op
                                       "+"
                                       [.name "i", .int 1],
                                     .op
                                       ".."
                                       [.int 1,
                                        .op
                                          "Len"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "p"],
                                              .name "q"]]]],
                                  .op
                                    "="
                                    [.op
                                       "app"
                                       [.op
                                          "'"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "p"],
                                              .name "q"]],
                                        .name "i"],
                                     .op
                                       "app"
                                       [.op
                                          "app"
                                          [.op
                                             "app"
                                             [.name "network",
                                              .name "p"],
                                           .name "q"],
                                        .op
                                          "+"
                                          [.name "i",
                                           .int 1]]]])]]))]))]]]]

#print "@@ 19592 claim_ClockInvariant_12_25_32_42_qed"
/-- <5> QED of <4>2. CASE p = k /\ q = n -/
def claim_ClockInvariant_12_25_32_42_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "k"],
                                .op
                                  "="
                                  [.name "q", .name "n"]],
                             .op
                               "'"
                               [.op
                                  "ClockInvInner"
                                  [.name "p",
                                   .name "q"]]]]))]))]]]]

#print "@@ 19657 claim_ClockInvariant_12_25_32_43"
/-- <4>3. CASE {p, q} # {n, k} -/
def claim_ClockInvariant_12_25_32_43 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "#"
                               [.op
                                  "{}"
                                  [.name "p", .name "q"],
                                .op
                                  "{}"
                                  [.name "n", .name "k"]],
                             .op
                               "'"
                               [.op
                                  "ClockInvInner"
                                  [.name "p",
                                   .name "q"]]]]))]))]]]]

#print "@@ 19722 claim_ClockInvariant_12_25_32_qed"
/-- <4> QED of <3>2. ASSUME ... PROVE ClockInvInner(p, q)' -/
def claim_ClockInvariant_12_25_32_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.op
                         "\\"
                         [.name "Proc",
                          .op "{}" [.name "p"]])
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "'"
                            [.op
                               "ClockInvInner"
                               [.name "p", .name "q"]]]))]))]]]]

#print "@@ 19776 claim_ClockInvariant_12_25_qed"
/-- <3> QED of <2>5. ASSUME ... PROVE ClockInv' -/
def claim_ClockInvariant_12_25_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveAck"
                     [.name "n", .name "k"],
                   .op "'" [.name "ClockInv"]]))]]]]

#print "@@ 19810 claim_ClockInvariant_12_26_31"
/-- <3>1. network[k][n] # <<>> /\ Head(network[k][n])["type"] = "rel" /\ req' = [req EXCEPT ![n][k] = 0] /\ network' = [network EXCEPT ![k][n] = Tail(@)] /\ UNCHANGED <<clock, ack, crit>> /\ Contains(network[k][n], "rel") -/
def claim_ClockInvariant_12_26_31 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "/\\"
                           [.op
                              "/\\"
                              [.op
                                 "/\\"
                                 [.op
                                    "#"
                                    [.op
                                       "app"
                                       [.op
                                          "app"
                                          [.name "network",
                                           .name "k"],
                                        .name "n"],
                                     .op "<<>>" []],
                                  .op
                                    "="
                                    [.op
                                       "app"
                                       [.op
                                          "Head"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "k"],
                                              .name "n"]],
                                        .str "type"],
                                     .str "rel"]],
                               .op
                                 "="
                                 [.op "'" [.name "req"],
                                  .except
                                    (.name "req")
                                    [([.name "n", .name "k"],
                                      .int 0)]]],
                            .op
                              "="
                              [.op "'" [.name "network"],
                               .except
                                 (.name "network")
                                 [([.name "k", .name "n"],
                                   .op "Tail" [.name "@"])]]],
                         .op
                           "UNCHANGED"
                           [.op
                              "<<>>"
                              [.name "clock",
                               .name "ack",
                               .name "crit"]]],
                      .op
                        "Contains"
                        [.op
                           "app"
                           [.op
                              "app"
                              [.name "network", .name "k"],
                            .name "n"],
                         .str "rel"]]]))]]]]

#print "@@ 19908 claim_ClockInvariant_12_26_32"
/-- <3>2. ~ Contains(network[n][k], "ack") /\ n \notin ack[k] -/
def claim_ClockInvariant_12_26_32 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .op
                     "/\\"
                     [.op
                        "~"
                        [.op
                           "Contains"
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "network", .name "n"],
                               .name "k"],
                            .str "ack"]],
                      .op
                        "\\notin"
                        [.name "n",
                         .op
                           "app"
                           [.name "ack", .name "k"]]]]))]]]]

#print "@@ 19960 claim_ClockInvariant_12_26_33_41_5"
/-- <5>. UNCHANGED <<network[p][q], ack, req[p][p], req[q][p], clock>> /\ beats(p, q)' /\ \A i \in 1 .. Len(network[q][p]') : i + 1 \in 1 .. Len(network[q][p]) /\ network[q][p]'[i] = network[q][p][i + 1] -/
def claim_ClockInvariant_12_26_33_41_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "n"],
                                .op
                                  "="
                                  [.name "q", .name "k"]],
                             .op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     "UNCHANGED"
                                     [.op
                                        "<<>>"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "p"],
                                            .name "q"],
                                         .name "ack",
                                         .op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "req",
                                               .name "p"],
                                            .name "p"],
                                         .op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "req",
                                               .name "q"],
                                            .name "p"],
                                         .name "clock"]],
                                   .op
                                     "'"
                                     [.op
                                        "beats"
                                        [.name "p",
                                         .name "q"]]],
                                .bind
                                  (.all)
                                  "i"
                                  (.op
                                    ".."
                                    [.int 1,
                                     .op
                                       "Len"
                                       [.op
                                          "'"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "q"],
                                              .name "p"]]]])
                                  (.op
                                    "/\\"
                                    [.op
                                       "\\in"
                                       [.op
                                          "+"
                                          [.name "i", .int 1],
                                        .op
                                          ".."
                                          [.int 1,
                                           .op
                                             "Len"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "p"]]]],
                                     .op
                                       "="
                                       [.op
                                          "app"
                                          [.op
                                             "'"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "q"],
                                                 .name "p"]],
                                           .name "i"],
                                        .op
                                          "app"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "q"],
                                              .name "p"],
                                           .op
                                             "+"
                                             [.name "i",
                                              .int 1]]]])]]]))]))]]]]

#print "@@ 20116 claim_ClockInvariant_12_26_33_41_5_u2"
/-- <5>. Contains(network[q][p]', "ack") <=> Contains(network[q][p], "ack") -/
def claim_ClockInvariant_12_26_33_41_5_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "n"],
                                .op
                                  "="
                                  [.name "q", .name "k"]],
                             .op
                               "<=>"
                               [.op
                                  "Contains"
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]],
                                   .str "ack"],
                                .op
                                  "Contains"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"],
                                   .str "ack"]]]]))]))]]]]

#print "@@ 20196 claim_ClockInvariant_12_26_33_41_5_u3"
/-- <5>. Precedes(network[q][p]', "ack", "req") => Precedes(network[q][p], "ack", "req") -/
def claim_ClockInvariant_12_26_33_41_5_u3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "n"],
                                .op
                                  "="
                                  [.name "q", .name "k"]],
                             .op
                               "=>"
                               [.op
                                  "Precedes"
                                  [.op
                                     "'"
                                     [.op
                                        "app"
                                        [.op
                                           "app"
                                           [.name "network",
                                            .name "q"],
                                         .name "p"]],
                                   .str "ack",
                                   .str "req"],
                                .op
                                  "Precedes"
                                  [.op
                                     "app"
                                     [.op
                                        "app"
                                        [.name "network",
                                         .name "q"],
                                      .name "p"],
                                   .str "ack",
                                   .str "req"]]]]))]))]]]]

#print "@@ 20278 claim_ClockInvariant_12_26_33_41_qed"
/-- <5> QED of <4>1. CASE p = n /\ q = k -/
def claim_ClockInvariant_12_26_33_41_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "n"],
                                .op
                                  "="
                                  [.name "q", .name "k"]],
                             .op
                               "'"
                               [.op
                                  "ClockInvInner"
                                  [.name "p",
                                   .name "q"]]]]))]))]]]]

#print "@@ 20340 claim_ClockInvariant_12_26_33_42_5"
/-- <5>. UNCHANGED <<network[q][p], ack, req[p][p], req[p][q], crit, clock>> /\ (~ Contains(network[q][p]', "ack") /\ q \notin ack'[p]) /\ \A i \in 1 .. Len(network[p][q]') : i + 1 \in 1 .. Len(network[p][q]) /\ network[p][q]'[i] = network[p][q][i + 1] -/
def claim_ClockInvariant_12_26_33_42_5 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "k"],
                                .op
                                  "="
                                  [.name "q", .name "n"]],
                             .op
                               "/\\"
                               [.op
                                  "/\\"
                                  [.op
                                     "UNCHANGED"
                                     [.op
                                        "<<>>"
                                        [.op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "network",
                                               .name "q"],
                                            .name "p"],
                                         .name "ack",
                                         .op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "req",
                                               .name "p"],
                                            .name "p"],
                                         .op
                                           "app"
                                           [.op
                                              "app"
                                              [.name "req",
                                               .name "p"],
                                            .name "q"],
                                         .name "crit",
                                         .name "clock"]],
                                   .op
                                     "/\\"
                                     [.op
                                        "~"
                                        [.op
                                           "Contains"
                                           [.op
                                              "'"
                                              [.op
                                                 "app"
                                                 [.op
                                                    "app"
                                                    [.name "network",
                                                     .name "q"],
                                                  .name "p"]],
                                            .str "ack"]],
                                      .op
                                        "\\notin"
                                        [.name "q",
                                         .op
                                           "app"
                                           [.op
                                              "'"
                                              [.name "ack"],
                                            .name "p"]]]],
                                .bind
                                  (.all)
                                  "i"
                                  (.op
                                    ".."
                                    [.int 1,
                                     .op
                                       "Len"
                                       [.op
                                          "'"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "p"],
                                              .name "q"]]]])
                                  (.op
                                    "/\\"
                                    [.op
                                       "\\in"
                                       [.op
                                          "+"
                                          [.name "i", .int 1],
                                        .op
                                          ".."
                                          [.int 1,
                                           .op
                                             "Len"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "p"],
                                                 .name "q"]]]],
                                     .op
                                       "="
                                       [.op
                                          "app"
                                          [.op
                                             "'"
                                             [.op
                                                "app"
                                                [.op
                                                   "app"
                                                   [.name "network",
                                                    .name "p"],
                                                 .name "q"]],
                                           .name "i"],
                                        .op
                                          "app"
                                          [.op
                                             "app"
                                             [.op
                                                "app"
                                                [.name "network",
                                                 .name "p"],
                                              .name "q"],
                                           .op
                                             "+"
                                             [.name "i",
                                              .int 1]]]])]]]))]))]]]]

#print "@@ 20516 claim_ClockInvariant_12_26_33_42_qed"
/-- <5> QED of <4>2. CASE p = k /\ q = n -/
def claim_ClockInvariant_12_26_33_42_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "/\\"
                               [.op
                                  "="
                                  [.name "p", .name "k"],
                                .op
                                  "="
                                  [.name "q", .name "n"]],
                             .op
                               "'"
                               [.op
                                  "ClockInvInner"
                                  [.name "p",
                                   .name "q"]]]]))]))]]]]

#print "@@ 20578 claim_ClockInvariant_12_26_33_43"
/-- <4>3. CASE {p, q} # {k, n} -/
def claim_ClockInvariant_12_26_33_43 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "=>"
                            [.op
                               "#"
                               [.op
                                  "{}"
                                  [.name "p", .name "q"],
                                .op
                                  "{}"
                                  [.name "k", .name "n"]],
                             .op
                               "'"
                               [.op
                                  "ClockInvInner"
                                  [.name "p",
                                   .name "q"]]]]))]))]]]]

#print "@@ 20640 claim_ClockInvariant_12_26_33_qed"
/-- <4> QED of <3>3. ASSUME ... PROVE ClockInvInner(p, q)' -/
def claim_ClockInvariant_12_26_33_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .bind
                     (.all)
                     "p"
                     (.name "Proc")
                     (.bind
                       (.all)
                       "q"
                       (.name "Proc")
                       (.op
                         "=>"
                         [.op
                            "ClockInvInner"
                            [.name "p", .name "q"],
                          .op
                            "'"
                            [.op
                               "ClockInvInner"
                               [.name "p", .name "q"]]]))]))]]]]

#print "@@ 20691 claim_ClockInvariant_12_26_qed"
/-- <3> QED of <2>6. ASSUME ... PROVE ClockInv' -/
def claim_ClockInvariant_12_26_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .bind
              (.all)
              "n"
              (.name "Proc")
              (.bind
                (.all)
                "k"
                (.op
                  "\\"
                  [.name "Proc",
                   .op "{}" [.name "n"]])
                (.op
                  "=>"
                  [.op
                     "ReceiveRelease"
                     [.name "n", .name "k"],
                   .op "'" [.name "ClockInv"]]))]]]]

#print "@@ 20725 claim_ClockInvariant_12_27"
/-- <2>7. CASE UNCHANGED vars -/
def claim_ClockInvariant_12_27 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .op
              "=>"
              [.op "UNCHANGED" [.name "vars"],
               .op "'" [.name "ClockInv"]]]]]]

#print "@@ 20746 claim_ClockInvariant_12_2_qed"
/-- <2>8 QED of <1>2. TypeOK /\ BasicInv /\ ClockInv /\ [Next]_vars => ClockInv' -/
def claim_ClockInvariant_12_2_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .op
           "=>"
           [.op
              "[A]_"
              [.name "Next", .name "vars"],
            .op "'" [.name "ClockInv"]]]]]

#print "@@ 20764 claim_ClockInvariant_12_qed"
/-- QED of <1>2. TypeOK /\ BasicInv /\ ClockInv /\ [Next]_vars => ClockInv' -/
def claim_ClockInvariant_12_qed : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "/\\"
        [.op
           "/\\"
           [.name "TypeOK", .name "BasicInv"],
         .name "ClockInv"],
      .op
        "[A]_"
        [.name "Next", .name "vars"]],
   .op "'" [.name "ClockInv"]]

#print "@@ 20781 claim_ClockInvariant_qed"
/-- <1> QED of THEOREM Spec => [] ClockInv -/
def claim_ClockInvariant_qed : Expr :=
  .op
  "=>"
  [.name "Spec", .op "[]" [.name "ClockInv"]]

#print "@@ 20787 claim_Safety_11_2"
/-- <2>. SUFFICES FALSE -/
def claim_Safety_11_2 : Expr :=
  .op
  "=>"
  [.op
     "=>"
     [.name "TypeOK",
      .op
        "=>"
        [.name "BasicInv",
         .op
           "=>"
           [.name "ClockInv",
            .bind
              (.all)
              "p"
              (.name "crit")
              (.bind
                (.all)
                "q"
                (.name "crit")
                (.op
                  "=>"
                  [.op
                     "#"
                     [.name "p", .name "q"],
                   .bool false]))]]],
   .op
     "=>"
     [.op
        "/\\"
        [.op
           "/\\"
           [.name "TypeOK", .name "BasicInv"],
         .name "ClockInv"],
      .name "Mutex"]]

#print "@@ 20824 claim_Safety_11_2_u2"
/-- <2>. req[p][p] > 0 /\ req[q][q] > 0 /\ (p \in ack[q] /\ q \in ack[p]) -/
def claim_Safety_11_2_u2 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .bind
           (.all)
           "p"
           (.name "crit")
           (.bind
             (.all)
             "q"
             (.name "crit")
             (.op
               "=>"
               [.op
                  "#"
                  [.name "p", .name "q"],
                .op
                  "/\\"
                  [.op
                     "/\\"
                     [.op
                        ">"
                        [.op
                           "app"
                           [.op
                              "app"
                              [.name "req", .name "p"],
                            .name "p"],
                         .int 0],
                      .op
                        ">"
                        [.op
                           "app"
                           [.op
                              "app"
                              [.name "req", .name "q"],
                            .name "q"],
                         .int 0]],
                   .op
                     "/\\"
                     [.op
                        "\\in"
                        [.name "p",
                         .op
                           "app"
                           [.name "ack", .name "q"]],
                      .op
                        "\\in"
                        [.name "q",
                         .op
                           "app"
                           [.name "ack", .name "p"]]]]]))]]]

#print "@@ 20885 claim_Safety_11_2_u3"
/-- <2>. req[q][p] = req[p][p] /\ req[p][q] = req[q][q] /\ beats(p, q) /\ beats(q, p) -/
def claim_Safety_11_2_u3 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .bind
           (.all)
           "p"
           (.name "crit")
           (.bind
             (.all)
             "q"
             (.name "crit")
             (.op
               "=>"
               [.op
                  "#"
                  [.name "p", .name "q"],
                .op
                  "/\\"
                  [.op
                     "/\\"
                     [.op
                        "/\\"
                        [.op
                           "="
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "req", .name "q"],
                               .name "p"],
                            .op
                              "app"
                              [.op
                                 "app"
                                 [.name "req", .name "p"],
                               .name "p"]],
                         .op
                           "="
                           [.op
                              "app"
                              [.op
                                 "app"
                                 [.name "req", .name "p"],
                               .name "q"],
                            .op
                              "app"
                              [.op
                                 "app"
                                 [.name "req", .name "q"],
                               .name "q"]]],
                      .op
                        "beats"
                        [.name "p", .name "q"]],
                   .op
                     "beats"
                     [.name "q", .name "p"]]]))]]]

#print "@@ 20950 claim_Safety_11_2_qed"
/-- <2> QED of <1>1. TypeOK /\ BasicInv /\ ClockInv => Mutex -/
def claim_Safety_11_2_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .op
        "=>"
        [.name "ClockInv",
         .bind
           (.all)
           "p"
           (.name "crit")
           (.bind
             (.all)
             "q"
             (.name "crit")
             (.op
               "=>"
               [.op
                  "#"
                  [.name "p", .name "q"],
                .bool false]))]]]

#print "@@ 20976 claim_Safety_11_qed"
/-- QED of <1>1. TypeOK /\ BasicInv /\ ClockInv => Mutex -/
def claim_Safety_11_qed : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.op
        "/\\"
        [.name "TypeOK", .name "BasicInv"],
      .name "ClockInv"],
   .name "Mutex"]

#print "@@ 20988 claim_Safety_qed"
/-- <1> QED of THEOREM Spec => [] Mutex -/
def claim_Safety_qed : Expr :=
  .op
  "=>"
  [.name "Spec", .op "[]" [.name "Mutex"]]

#print "@@ 20994 claim_MessageTypeInThree"
/-- THEOREM \A m \in Message : m["type"] \in {"req", "ack", "rel"} -/
def claim_MessageTypeInThree : Expr :=
  .bind
  (.all)
  "m"
  (.name "Message")
  (.op
    "\\in"
    [.op "app" [.name "m", .str "type"],
     .op
       "{}"
       [.str "req", .str "ack", .str "rel"]])

#print "@@ 21007 claim_BoundedFromAtMostOne_11"
/-- <1>1. \A i \in 1 .. Len(s) : s[i]["type"] \in {"req", "ack", "rel"} -/
def claim_BoundedFromAtMostOne_11 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .bind
             (.all)
             "i"
             (.op
               ".."
               [.int 1,
                .op "Len" [.name "s"]])
             (.op
               "\\in"
               [.op
                  "app"
                  [.op
                     "app"
                     [.name "s", .name "i"],
                   .str "type"],
                .op
                  "{}"
                  [.str "req",
                   .str "ack",
                   .str "rel"]])]]])

#print "@@ 21047 claim_BoundedFromAtMostOne_12"
/-- <1>2. SUFFICES FALSE -/
def claim_BoundedFromAtMostOne_12 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                "=>"
                [.op
                   ">"
                   [.op "Len" [.name "s"],
                    .int 3],
                 .bool false],
              .op
                "<="
                [.op "Len" [.name "s"],
                 .int 3]]]]])

#print "@@ 21080 claim_BoundedFromAtMostOne_1"
/-- <1>. {1, 2, 3, 4} \subseteq 1 .. Len(s) /\ Len(s) \in Nat -/
def claim_BoundedFromAtMostOne_1 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                ">"
                [.op "Len" [.name "s"],
                 .int 3],
              .op
                "/\\"
                [.op
                   "\\subseteq"
                   [.op
                      "{}"
                      [.int 1,
                       .int 2,
                       .int 3,
                       .int 4],
                    .op
                      ".."
                      [.int 1,
                       .op "Len" [.name "s"]]],
                 .op
                   "\\in"
                   [.op "Len" [.name "s"],
                    .name "Nat"]]]]]])

#print "@@ 21124 claim_BoundedFromAtMostOne_1_u2"
/-- <1>. s[1]["type"] \in {"req", "ack", "rel"} /\ s[2]["type"] \in {"req", "ack", "rel"} /\ s[3]["type"] \in {"req", "ack", "rel"} /\ s[4]["type"] \in {"req", "ack", "rel"} -/
def claim_BoundedFromAtMostOne_1_u2 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                ">"
                [.op "Len" [.name "s"],
                 .int 3],
              .op
                "/\\"
                [.op
                   "/\\"
                   [.op
                      "/\\"
                      [.op
                         "\\in"
                         [.op
                            "app"
                            [.op
                               "app"
                               [.name "s", .int 1],
                             .str "type"],
                          .op
                            "{}"
                            [.str "req",
                             .str "ack",
                             .str "rel"]],
                       .op
                         "\\in"
                         [.op
                            "app"
                            [.op
                               "app"
                               [.name "s", .int 2],
                             .str "type"],
                          .op
                            "{}"
                            [.str "req",
                             .str "ack",
                             .str "rel"]]],
                    .op
                      "\\in"
                      [.op
                         "app"
                         [.op
                            "app"
                            [.name "s", .int 3],
                          .str "type"],
                       .op
                         "{}"
                         [.str "req",
                          .str "ack",
                          .str "rel"]]],
                 .op
                   "\\in"
                   [.op
                      "app"
                      [.op
                         "app"
                         [.name "s", .int 4],
                       .str "type"],
                    .op
                      "{}"
                      [.str "req",
                       .str "ack",
                       .str "rel"]]]]]]])

#print "@@ 21208 claim_BoundedFromAtMostOne_13"
/-- <1>3. \E i \in {1, 2, 3, 4} : \E j \in {1, 2, 3, 4} : i # j /\ s[i]["type"] = s[j]["type"] -/
def claim_BoundedFromAtMostOne_13 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                ">"
                [.op "Len" [.name "s"],
                 .int 3],
              .bind
                (.ex)
                "i"
                (.op
                  "{}"
                  [.int 1,
                   .int 2,
                   .int 3,
                   .int 4])
                (.bind
                  (.ex)
                  "j"
                  (.op
                    "{}"
                    [.int 1,
                     .int 2,
                     .int 3,
                     .int 4])
                  (.op
                    "/\\"
                    [.op
                       "#"
                       [.name "i", .name "j"],
                     .op
                       "="
                       [.op
                          "app"
                          [.op
                             "app"
                             [.name "s", .name "i"],
                           .str "type"],
                        .op
                          "app"
                          [.op
                             "app"
                             [.name "s", .name "j"],
                           .str "type"]]]))]]]])

#print "@@ 21271 claim_BoundedFromAtMostOne_1_u3"
/-- <1>. PICK i, j -/
def claim_BoundedFromAtMostOne_1_u3 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                ">"
                [.op "Len" [.name "s"],
                 .int 3],
              .bind
                (.ex)
                "i"
                (.op
                  "{}"
                  [.int 1,
                   .int 2,
                   .int 3,
                   .int 4])
                (.bind
                  (.ex)
                  "j"
                  (.op
                    "{}"
                    [.int 1,
                     .int 2,
                     .int 3,
                     .int 4])
                  (.op
                    "/\\"
                    [.op
                       "#"
                       [.name "i", .name "j"],
                     .op
                       "="
                       [.op
                          "app"
                          [.op
                             "app"
                             [.name "s", .name "i"],
                           .str "type"],
                        .op
                          "app"
                          [.op
                             "app"
                             [.name "s", .name "j"],
                           .str "type"]]]))]]]])

#print "@@ 21334 claim_BoundedFromAtMostOne_1_u4"
/-- <1>. i \in 1 .. Len(s) /\ j \in 1 .. Len(s) /\ s[i]["type"] \in {"req", "ack", "rel"} -/
def claim_BoundedFromAtMostOne_1_u4 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                ">"
                [.op "Len" [.name "s"],
                 .int 3],
              .bind
                (.all)
                "i"
                (.op
                  "{}"
                  [.int 1,
                   .int 2,
                   .int 3,
                   .int 4])
                (.bind
                  (.all)
                  "j"
                  (.op
                    "{}"
                    [.int 1,
                     .int 2,
                     .int 3,
                     .int 4])
                  (.op
                    "=>"
                    [.op
                       "/\\"
                       [.op
                          "#"
                          [.name "i", .name "j"],
                        .op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "i"],
                              .str "type"],
                           .op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "j"],
                              .str "type"]]],
                     .op
                       "/\\"
                       [.op
                          "/\\"
                          [.op
                             "\\in"
                             [.name "i",
                              .op
                                ".."
                                [.int 1,
                                 .op "Len" [.name "s"]]],
                           .op
                             "\\in"
                             [.name "j",
                              .op
                                ".."
                                [.int 1,
                                 .op "Len" [.name "s"]]]],
                        .op
                          "\\in"
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "i"],
                              .str "type"],
                           .op
                             "{}"
                             [.str "req",
                              .str "ack",
                              .str "rel"]]]]))]]]])

#print "@@ 21430 claim_BoundedFromAtMostOne_1_u5"
/-- <1>. CASE s[i]["type"] = "req" -/
def claim_BoundedFromAtMostOne_1_u5 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                ">"
                [.op "Len" [.name "s"],
                 .int 3],
              .bind
                (.all)
                "i"
                (.op
                  "{}"
                  [.int 1,
                   .int 2,
                   .int 3,
                   .int 4])
                (.bind
                  (.all)
                  "j"
                  (.op
                    "{}"
                    [.int 1,
                     .int 2,
                     .int 3,
                     .int 4])
                  (.op
                    "=>"
                    [.op
                       "/\\"
                       [.op
                          "#"
                          [.name "i", .name "j"],
                        .op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "i"],
                              .str "type"],
                           .op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "j"],
                              .str "type"]]],
                     .op
                       "=>"
                       [.op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "i"],
                              .str "type"],
                           .str "req"],
                        .bool false]]))]]]])

#print "@@ 21507 claim_BoundedFromAtMostOne_1_u6"
/-- <1>. CASE s[i]["type"] = "ack" -/
def claim_BoundedFromAtMostOne_1_u6 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                ">"
                [.op "Len" [.name "s"],
                 .int 3],
              .bind
                (.all)
                "i"
                (.op
                  "{}"
                  [.int 1,
                   .int 2,
                   .int 3,
                   .int 4])
                (.bind
                  (.all)
                  "j"
                  (.op
                    "{}"
                    [.int 1,
                     .int 2,
                     .int 3,
                     .int 4])
                  (.op
                    "=>"
                    [.op
                       "/\\"
                       [.op
                          "#"
                          [.name "i", .name "j"],
                        .op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "i"],
                              .str "type"],
                           .op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "j"],
                              .str "type"]]],
                     .op
                       "=>"
                       [.op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "i"],
                              .str "type"],
                           .str "ack"],
                        .bool false]]))]]]])

#print "@@ 21584 claim_BoundedFromAtMostOne_1_u7"
/-- <1>. CASE s[i]["type"] = "rel" -/
def claim_BoundedFromAtMostOne_1_u7 : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                ">"
                [.op "Len" [.name "s"],
                 .int 3],
              .bind
                (.all)
                "i"
                (.op
                  "{}"
                  [.int 1,
                   .int 2,
                   .int 3,
                   .int 4])
                (.bind
                  (.all)
                  "j"
                  (.op
                    "{}"
                    [.int 1,
                     .int 2,
                     .int 3,
                     .int 4])
                  (.op
                    "=>"
                    [.op
                       "/\\"
                       [.op
                          "#"
                          [.name "i", .name "j"],
                        .op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "i"],
                              .str "type"],
                           .op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "j"],
                              .str "type"]]],
                     .op
                       "=>"
                       [.op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "i"],
                              .str "type"],
                           .str "rel"],
                        .bool false]]))]]]])

#print "@@ 21661 claim_BoundedFromAtMostOne_1_u3_qed"
/-- <1> QED of THEOREM \A s \in Seq(Message) : AtMostOne(s, "req") => (AtMostOne(s, "ack") => (AtMostOne(s, "rel") => Len(s) <= 3)) -/
def claim_BoundedFromAtMostOne_1_u3_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                ">"
                [.op "Len" [.name "s"],
                 .int 3],
              .bind
                (.all)
                "i"
                (.op
                  "{}"
                  [.int 1,
                   .int 2,
                   .int 3,
                   .int 4])
                (.bind
                  (.all)
                  "j"
                  (.op
                    "{}"
                    [.int 1,
                     .int 2,
                     .int 3,
                     .int 4])
                  (.op
                    "=>"
                    [.op
                       "/\\"
                       [.op
                          "#"
                          [.name "i", .name "j"],
                        .op
                          "="
                          [.op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "i"],
                              .str "type"],
                           .op
                             "app"
                             [.op
                                "app"
                                [.name "s", .name "j"],
                              .str "type"]]],
                     .bool false]))]]]])

#print "@@ 21727 claim_BoundedFromAtMostOne_12_qed"
/-- QED of THEOREM \A s \in Seq(Message) : AtMostOne(s, "req") => (AtMostOne(s, "ack") => (AtMostOne(s, "rel") => Len(s) <= 3)) -/
def claim_BoundedFromAtMostOne_12_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "=>"
             [.op
                ">"
                [.op "Len" [.name "s"],
                 .int 3],
              .bool false]]]])

#print "@@ 21754 claim_BoundedFromAtMostOne_qed"
/-- QED of THEOREM \A s \in Seq(Message) : AtMostOne(s, "req") => (AtMostOne(s, "ack") => (AtMostOne(s, "rel") => Len(s) <= 3)) -/
def claim_BoundedFromAtMostOne_qed : Expr :=
  .bind
  (.all)
  "s"
  (.op "Seq" [.name "Message"])
  (.op
    "=>"
    [.op "AtMostOne" [.name "s", .str "req"],
     .op
       "=>"
       [.op
          "AtMostOne"
          [.name "s", .str "ack"],
        .op
          "=>"
          [.op
             "AtMostOne"
             [.name "s", .str "rel"],
           .op
             "<="
             [.op "Len" [.name "s"],
              .int 3]]]])

#print "@@ 21778 claim_BoundedNetworkInv_11_2"
/-- <2>. SUFFICES Len(network[p][q]) <= 3 -/
def claim_BoundedNetworkInv_11_2 : Expr :=
  .op
  "=>"
  [.op
     "=>"
     [.name "TypeOK",
      .op
        "=>"
        [.name "BasicInv",
         .bind
           (.all)
           "p"
           (.name "Proc")
           (.bind
             (.all)
             "q"
             (.name "Proc")
             (.op
               "<="
               [.op
                  "Len"
                  [.op
                     "app"
                     [.op
                        "app"
                        [.name "network", .name "p"],
                      .name "q"]],
                .int 3]))]],
   .op
     "=>"
     [.op
        "/\\"
        [.name "TypeOK", .name "BasicInv"],
      .name "BoundedNetwork"]]

#print "@@ 21814 claim_BoundedNetworkInv_11_21"
/-- <2>1. network[p][q] \in Seq(Message) -/
def claim_BoundedNetworkInv_11_21 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.name "Proc")
          (.op
            "\\in"
            [.op
               "app"
               [.op
                  "app"
                  [.name "network", .name "p"],
                .name "q"],
             .op "Seq" [.name "Message"]]))]]

#print "@@ 21840 claim_BoundedNetworkInv_11_22"
/-- <2>2. AtMostOne(network[p][q], "req") /\ AtMostOne(network[p][q], "ack") /\ AtMostOne(network[p][q], "rel") -/
def claim_BoundedNetworkInv_11_22 : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.name "Proc")
          (.op
            "/\\"
            [.op
               "/\\"
               [.op
                  "AtMostOne"
                  [.op
                     "app"
                     [.op
                        "app"
                        [.name "network", .name "p"],
                      .name "q"],
                   .str "req"],
                .op
                  "AtMostOne"
                  [.op
                     "app"
                     [.op
                        "app"
                        [.name "network", .name "p"],
                      .name "q"],
                   .str "ack"]],
             .op
               "AtMostOne"
               [.op
                  "app"
                  [.op
                     "app"
                     [.name "network", .name "p"],
                   .name "q"],
                .str "rel"]]))]]

#print "@@ 21888 claim_BoundedNetworkInv_11_2_qed"
/-- <2> QED of <1>1. TypeOK /\ BasicInv => BoundedNetwork -/
def claim_BoundedNetworkInv_11_2_qed : Expr :=
  .op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.name "BasicInv",
      .bind
        (.all)
        "p"
        (.name "Proc")
        (.bind
          (.all)
          "q"
          (.name "Proc")
          (.op
            "<="
            [.op
               "Len"
               [.op
                  "app"
                  [.op
                     "app"
                     [.name "network", .name "p"],
                   .name "q"]],
             .int 3]))]]

#print "@@ 21916 claim_BoundedNetworkInv_11_qed"
/-- QED of <1>1. TypeOK /\ BasicInv => BoundedNetwork -/
def claim_BoundedNetworkInv_11_qed : Expr :=
  .op
  "=>"
  [.op
     "/\\"
     [.name "TypeOK", .name "BasicInv"],
   .name "BoundedNetwork"]

#print "@@ 21925 claim_BoundedNetworkInv_qed"
/-- <1> QED of THEOREM Spec => [] BoundedNetwork -/
def claim_BoundedNetworkInv_qed : Expr :=
  .op
  "=>"
  [.name "Spec",
   .op "[]" [.name "BoundedNetwork"]]

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax (name := unfoldDefs) "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as data: a quotation that lists them nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← #[`Valid, `Model.den, `Model.denList, `Model.denArgs, `List.lookup, `List.map, `String.reduceBEq, `ite_true, `ite_false, `prim_other, `actOps, `free_var, `free_Nat, `free_Int, `free_BOOLEAN, `free_STRING, `prim_prime, `prim_unchanged, `prim_box, `prim_angle, `prim_enabled, `prime_step, `Model.bindParams, `List.zip, `List.zipWith_cons_cons, `List.zipWith_nil_left, `List.zipWith_nil_right, `List.length_cons, `List.length_nil, `List.replicate_zero, `List.cons_append, `List.nil_append, `List.append_nil, `List.map_cons, `List.map_nil, `Nat.reduceAdd, `Nat.reduceSub, `Model.Arg.toExp, `Model.denUpdates, `List.foldl_cons, `List.foldl_nil, `claim_BroadcastType, `claim_TypeCorrect_11, `claim_TypeCorrect_12_2, `claim_TypeCorrect_12_21, `claim_TypeCorrect_12_22, `claim_TypeCorrect_12_23, `claim_TypeCorrect_12_24_31, `claim_TypeCorrect_12_24_32, `claim_TypeCorrect_12_24_33, `claim_TypeCorrect_12_24_34, `claim_TypeCorrect_12_24_35, `claim_TypeCorrect_12_24_36, `claim_TypeCorrect_12_24_qed, `claim_TypeCorrect_12_25_31, `claim_TypeCorrect_12_25_qed, `claim_TypeCorrect_12_26_31, `claim_TypeCorrect_12_26_qed, `claim_TypeCorrect_12_27, `claim_TypeCorrect_12_2_qed, `claim_TypeCorrect_12_qed, `claim_TypeCorrect_qed, `claim_NotContainsAtMostOne, `claim_NotContainsPrecedes, `claim_PrecedesHead_1, `claim_PrecedesHead_11, `claim_PrecedesHead_12, `claim_PrecedesHead_11_qed, `claim_PrecedesHead_1_qed, `claim_PrecedesHead_qed, `claim_AtMostOneTail, `claim_ContainsTail_11, `claim_ContainsTail_12, `claim_ContainsTail_qed, `claim_AtMostOneHead, `claim_ContainsSend, `claim_NotContainsSend, `claim_AtMostOneSend, `claim_PrecedesSend_11, `claim_PrecedesSend_12, `claim_PrecedesSend_qed, `claim_PrecedesTail_1, `claim_PrecedesTail_11, `claim_PrecedesTail_12, `claim_PrecedesTail_1_qed, `claim_PrecedesTail_qed, `claim_PrecedesInTail_1, `claim_PrecedesInTail_11, `claim_PrecedesInTail_12_21, `claim_PrecedesInTail_12_qed, `claim_PrecedesInTail_1_qed, `claim_PrecedesInTail_qed, `claim_BasicInvariant_11, `claim_BasicInvariant_12_2, `claim_BasicInvariant_12_21_31, `claim_BasicInvariant_12_21_3, `claim_BasicInvariant_12_21_3a, `claim_BasicInvariant_12_21_32, `claim_BasicInvariant_12_21_33, `claim_BasicInvariant_12_21_34_41_5, `claim_BasicInvariant_12_21_34_41_5_u2, `claim_BasicInvariant_12_21_34_41_5_u3, `claim_BasicInvariant_12_21_34_41_5_u4, `claim_BasicInvariant_12_21_34_41_5_u5, `claim_BasicInvariant_12_21_34_41_qed, `claim_BasicInvariant_12_21_34_42_5, `claim_BasicInvariant_12_21_34_42_5_u2, `claim_BasicInvariant_12_21_34_42_5_u3, `claim_BasicInvariant_12_21_34_42_5_u4, `claim_BasicInvariant_12_21_34_42_5_u5, `claim_BasicInvariant_12_21_34_42_5_u6, `claim_BasicInvariant_12_21_34_42_qed, `claim_BasicInvariant_12_21_34_qed, `claim_BasicInvariant_12_21_qed, `claim_BasicInvariant_12_22, `claim_BasicInvariant_12_23_31, `claim_BasicInvariant_12_23_3, `claim_BasicInvariant_12_23_32_41_5, `claim_BasicInvariant_12_23_32_41_5_u2, `claim_BasicInvariant_12_23_32_41_5_u3, `claim_BasicInvariant_12_23_32_41_5_u4, `claim_BasicInvariant_12_23_32_41_qed, `claim_BasicInvariant_12_23_32_42, `claim_BasicInvariant_12_23_32_qed, `claim_BasicInvariant_12_23_33_41, `claim_BasicInvariant_12_23_33_42_5, `claim_BasicInvariant_12_23_33_42_5_u2_61, `claim_BasicInvariant_12_23_33_42_5_u2_62, `claim_BasicInvariant_12_23_33_42_5_u2_qed, `claim_BasicInvariant_12_23_33_42_qed, `claim_BasicInvariant_12_23_33_qed, `claim_BasicInvariant_12_23_qed, `claim_BasicInvariant_12_24_31, `claim_BasicInvariant_12_24_32, `claim_BasicInvariant_12_24_33, `claim_BasicInvariant_12_24_3, `claim_BasicInvariant_12_24_34_41, `claim_BasicInvariant_12_24_34_42_51, `claim_BasicInvariant_12_24_34_42_52, `claim_BasicInvariant_12_24_34_42_53, `claim_BasicInvariant_12_24_34_42_55, `claim_BasicInvariant_12_24_34_42_qed, `claim_BasicInvariant_12_24_34_43, `claim_BasicInvariant_12_24_34_44, `claim_BasicInvariant_12_24_34_qed, `claim_BasicInvariant_12_24_35_41_5, `claim_BasicInvariant_12_24_35_41_51_6, `claim_BasicInvariant_12_24_35_41_51_6_u2, `claim_BasicInvariant_12_24_35_41_51_6_u3, `claim_BasicInvariant_12_24_35_41_51_qed, `claim_BasicInvariant_12_24_35_41_52_6, `claim_BasicInvariant_12_24_35_41_52_6_u2, `claim_BasicInvariant_12_24_35_41_52_qed, `claim_BasicInvariant_12_24_35_41_5_qed, `claim_BasicInvariant_12_24_35_41_qed, `claim_BasicInvariant_12_24_35_42_5, `claim_BasicInvariant_12_24_35_42_5_u2_61_7, `claim_BasicInvariant_12_24_35_42_5_u2_61_qed, `claim_BasicInvariant_12_24_35_42_5_u2_62, `claim_BasicInvariant_12_24_35_42_5_u2_qed, `claim_BasicInvariant_12_24_35_42_qed, `claim_BasicInvariant_12_24_35_43_5, `claim_BasicInvariant_12_24_35_43_qed, `claim_BasicInvariant_12_24_35_qed, `claim_BasicInvariant_12_24_qed, `claim_BasicInvariant_12_25_31, `claim_BasicInvariant_12_25_32, `claim_BasicInvariant_12_25_33, `claim_BasicInvariant_12_25_34, `claim_BasicInvariant_12_25_35_41_5, `claim_BasicInvariant_12_25_35_41_51_6, `claim_BasicInvariant_12_25_35_41_51_6_u2, `claim_BasicInvariant_12_25_35_41_51_qed, `claim_BasicInvariant_12_25_35_41_52, `claim_BasicInvariant_12_25_35_41_5_qed, `claim_BasicInvariant_12_25_35_41_qed, `claim_BasicInvariant_12_25_35_42_5, `claim_BasicInvariant_12_25_35_42_qed, `claim_BasicInvariant_12_25_35_43, `claim_BasicInvariant_12_25_35_qed, `claim_BasicInvariant_12_25_qed, `claim_BasicInvariant_12_26_31, `claim_BasicInvariant_12_26_32, `claim_BasicInvariant_12_26_33_4, `claim_BasicInvariant_12_26_33_4_u2, `claim_BasicInvariant_12_26_33_4_u3, `claim_BasicInvariant_12_26_33_qed, `claim_BasicInvariant_12_26_qed, `claim_BasicInvariant_12_27, `claim_BasicInvariant_12_2_qed, `claim_BasicInvariant_12_qed, `claim_BasicInvariant_qed, `claim_ClockInvariant_11, `claim_ClockInvariant_12_2, `claim_ClockInvariant_12_21_31, `claim_ClockInvariant_12_21_3, `claim_ClockInvariant_12_21_32_41_51_6, `claim_ClockInvariant_12_21_32_41_51_qed, `claim_ClockInvariant_12_21_32_41_52, `claim_ClockInvariant_12_21_32_41_53, `claim_ClockInvariant_12_21_32_41_qed, `claim_ClockInvariant_12_21_32_42_51, `claim_ClockInvariant_12_21_32_42_52, `claim_ClockInvariant_12_21_32_42_53_61, `claim_ClockInvariant_12_21_32_42_53_63, `claim_ClockInvariant_12_21_32_42_53_64, `claim_ClockInvariant_12_21_32_42_53_65, `claim_ClockInvariant_12_21_32_42_53_67, `claim_ClockInvariant_12_21_32_42_53_64_qed, `claim_ClockInvariant_12_21_32_42_53_qed, `claim_ClockInvariant_12_21_32_42_qed, `claim_ClockInvariant_12_21_32_43, `claim_ClockInvariant_12_21_32_qed, `claim_ClockInvariant_12_21_qed, `claim_ClockInvariant_12_22_3, `claim_ClockInvariant_12_22_31, `claim_ClockInvariant_12_22_32, `claim_ClockInvariant_12_22_3_qed, `claim_ClockInvariant_12_22_qed, `claim_ClockInvariant_12_23_31, `claim_ClockInvariant_12_23_3, `claim_ClockInvariant_12_23_32_41_51, `claim_ClockInvariant_12_23_32_41_52, `claim_ClockInvariant_12_23_32_41_53, `claim_ClockInvariant_12_23_32_41_qed, `claim_ClockInvariant_12_23_32_42_51, `claim_ClockInvariant_12_23_32_42_52, `claim_ClockInvariant_12_23_32_42_53, `claim_ClockInvariant_12_23_32_42_54, `claim_ClockInvariant_12_23_32_42_qed, `claim_ClockInvariant_12_23_32_qed, `claim_ClockInvariant_12_23_qed, `claim_ClockInvariant_12_24_31, `claim_ClockInvariant_12_24_3a, `claim_ClockInvariant_12_24_32, `claim_ClockInvariant_12_24_33, `claim_ClockInvariant_12_24_3, `claim_ClockInvariant_12_24_34_4, `claim_ClockInvariant_12_24_34_41_51, `claim_ClockInvariant_12_24_34_41_52, `claim_ClockInvariant_12_24_34_41_53, `claim_ClockInvariant_12_24_34_41_54, `claim_ClockInvariant_12_24_34_41_55_61, `claim_ClockInvariant_12_24_34_41_55_62, `claim_ClockInvariant_12_24_34_41_55_qed, `claim_ClockInvariant_12_24_34_41_qed, `claim_ClockInvariant_12_24_34_42, `claim_ClockInvariant_12_24_34_43_51, `claim_ClockInvariant_12_24_34_43_52, `claim_ClockInvariant_12_24_34_43_53, `claim_ClockInvariant_12_24_34_43_54, `claim_ClockInvariant_12_24_34_43_55, `claim_ClockInvariant_12_24_34_43_57_6, `claim_ClockInvariant_12_24_34_43_57_6_u2, `claim_ClockInvariant_12_24_34_43_57_6_u3, `claim_ClockInvariant_12_24_34_43_57_qed, `claim_ClockInvariant_12_24_34_43_qed, `claim_ClockInvariant_12_24_34_44, `claim_ClockInvariant_12_24_34_45_5, `claim_ClockInvariant_12_24_34_45_5_u2, `claim_ClockInvariant_12_24_34_45_qed, `claim_ClockInvariant_12_24_34_46, `claim_ClockInvariant_12_24_34_qed, `claim_ClockInvariant_12_24_qed, `claim_ClockInvariant_12_25_31, `claim_ClockInvariant_12_25_32_41_51, `claim_ClockInvariant_12_25_32_41_52, `claim_ClockInvariant_12_25_32_41_53, `claim_ClockInvariant_12_25_32_41_qed, `claim_ClockInvariant_12_25_32_42_51, `claim_ClockInvariant_12_25_32_42_52, `claim_ClockInvariant_12_25_32_42_qed, `claim_ClockInvariant_12_25_32_43, `claim_ClockInvariant_12_25_32_qed, `claim_ClockInvariant_12_25_qed, `claim_ClockInvariant_12_26_31, `claim_ClockInvariant_12_26_32, `claim_ClockInvariant_12_26_33_41_5, `claim_ClockInvariant_12_26_33_41_5_u2, `claim_ClockInvariant_12_26_33_41_5_u3, `claim_ClockInvariant_12_26_33_41_qed, `claim_ClockInvariant_12_26_33_42_5, `claim_ClockInvariant_12_26_33_42_qed, `claim_ClockInvariant_12_26_33_43, `claim_ClockInvariant_12_26_33_qed, `claim_ClockInvariant_12_26_qed, `claim_ClockInvariant_12_27, `claim_ClockInvariant_12_2_qed, `claim_ClockInvariant_12_qed, `claim_ClockInvariant_qed, `claim_Safety_11_2, `claim_Safety_11_2_u2, `claim_Safety_11_2_u3, `claim_Safety_11_2_qed, `claim_Safety_11_qed, `claim_Safety_qed, `claim_MessageTypeInThree, `claim_BoundedFromAtMostOne_11, `claim_BoundedFromAtMostOne_12, `claim_BoundedFromAtMostOne_1, `claim_BoundedFromAtMostOne_1_u2, `claim_BoundedFromAtMostOne_13, `claim_BoundedFromAtMostOne_1_u3, `claim_BoundedFromAtMostOne_1_u4, `claim_BoundedFromAtMostOne_1_u5, `claim_BoundedFromAtMostOne_1_u6, `claim_BoundedFromAtMostOne_1_u7, `claim_BoundedFromAtMostOne_1_u3_qed, `claim_BoundedFromAtMostOne_12_qed, `claim_BoundedFromAtMostOne_qed, `claim_BoundedNetworkInv_11_2, `claim_BoundedNetworkInv_11_21, `claim_BoundedNetworkInv_11_22, `claim_BoundedNetworkInv_11_2_qed, `claim_BoundedNetworkInv_11_qed, `claim_BoundedNetworkInv_qed, `const_N, `const_maxClock, `none_1, `none_2, `none_3, `none_4, `none_5, `none_6, `none_7, `none_8, `none_9, `none_10, `none_11, `none_12, `none_13, `none_14, `none_15, `none_16, `none_17, `none_18, `none_19, `none_20, `none_21, `none_22, `none_23, `none_24, `none_25, `none_26, `none_27, `none_28, `none_29, `none_30, `none_31, `none_32, `none_33, `none_34, `none_35, `none_36, `none_37, `none_38, `none_39, `none_40, `none_41, `none_42, `none_43, `pre_1, `pre_2, `pre_3, `pre_4, `preFun_head, `preFun_tail, `preFun_concat, `preFun_append, `preFun_subseq, `tla_enum, `tla_tuple, `tla_product, `tla_if, `tla_not, `tla_conj, `tla_disj, `tla_imp, `tla_iff, `tla_eq, `tla_neq, `tla_mem, `tla_notin, `tla_subseteq, `tla_subset, `tla_supseteq, `tla_supset, `tla_cup, `tla_cap, `tla_setminus, `tla_SUBSET, `tla_UNION, `tla_DOMAIN, `tla_app, `tla_funcSet, `tla_oneArg, `tla_extend, `tla_Seq, `tla_Len, `tla_add, `tla_sub, `tla_mul, `tla_div, `tla_mod, `tla_neg, `tla_le, `tla_ge, `tla_lt, `tla_gt, `tla_intvl].mapM fun n =>
      `(Lean.Parser.Tactic.simpLemma| $(Lean.mkIdent n):ident)
    `(tactic| simp (config := { decide := true }) only [↓ Model.den_record, ↓ Model.den_recordSet, $ds,*, $ls,*] $[$loc]?)
#require_macro unfoldDefs

/-- A step's goal, and the steps it cites, unfolded (of the definitions
given) and closed by `grind`. -/
syntax "tla" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla [$ls,*]) => `(tactic| (unfold_defs [$ls,*] at *; tla_close h))

#print "@@ 21951 BroadcastType"
set_option maxHeartbeats 9000000 in
theorem BroadcastType {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_BroadcastType { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Broadcast»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_Broadcast»] at *; tla_rigid; tla_close h) | sorry

#print "@@ 21957 BroadcastType_steps"
/-- BroadcastType, of its steps, in the module's definitions. -/
theorem BroadcastType_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_BroadcastType { cur := s, nxt := t }) :=
  (BroadcastType M c h hA)

#print "@@ 21963 BroadcastType_holds"
/-- BroadcastType, in the module as written. -/
theorem BroadcastType_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_BroadcastType { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_BroadcastType (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using BroadcastType_steps M c h hA

#print "@@ 21970 TypeCorrect_11"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK», «lookup_Init»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK», «lookup_Init»] at *; tla_rigid; tla_close h) | sorry

#print "@@ 21976 TypeCorrect_12_2"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_2 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_2 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock»]) | sorry

#print "@@ 21982 TypeCorrect_12_21"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_21 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_21 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_Request»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_Request»] at *; tla_rigid; tla_close h) | tla_capped (intro s t; have := (BroadcastType_steps M c h hA) s t; tla [«lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_Request», «lookup_Broadcast»]) | sorry

#print "@@ 21988 TypeCorrect_12_22"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_22 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_22 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK», «lookup_Enter»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK», «lookup_Enter»] at *; tla_rigid; tla_close h) | sorry

#print "@@ 21994 TypeCorrect_12_23"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_23 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_23 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_Exit»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_Exit»] at *; tla_rigid; tla_close h) | tla_capped (intro s t; have := (BroadcastType_steps M c h hA) s t; tla [«lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_Exit», «lookup_Broadcast»]) | sorry

#print "@@ 22000 TypeCorrect_12_24_31"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_24_31 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_31 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Proc», «lookup_Clock», «lookup_AckMessage», «lookup_Message», «lookup_TypeOK», «lookup_ReceiveRequest»]) | tla_bounded 4000000 (unfold_defs [«lookup_Proc», «lookup_Clock», «lookup_AckMessage», «lookup_Message», «lookup_TypeOK», «lookup_ReceiveRequest»] at *; tla_rigid; tla_close h) | sorry

#print "@@ 22006 TypeCorrect_12_24_32"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_24_32 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_24_31 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_31 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_32 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK»])) | sorry

#print "@@ 22013 TypeCorrect_12_24_33"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_24_33 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_24_31 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_31 { cur := s, nxt := t }))
    (h_TypeCorrect_12_24_32 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_32 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_33 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_AckMessage», «lookup_RelMessage», «lookup_Message», «lookup_TypeOK»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_AckMessage», «lookup_RelMessage», «lookup_Message», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_24_31 s t; have := h_TypeCorrect_12_24_32 s t; tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_AckMessage», «lookup_RelMessage», «lookup_Message», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_24_31 s t; have := h_TypeCorrect_12_24_32 s t; tla_bounded 4000000 (tla [«lookup_Clock», «lookup_AckMessage», «lookup_RelMessage», «lookup_Message», «lookup_TypeOK»])) | sorry

#print "@@ 22021 TypeCorrect_12_24_34"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_24_34 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_24_31 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_31 { cur := s, nxt := t }))
    (h_TypeCorrect_12_24_33 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_33 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_34 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_ReqMessage», «lookup_TypeOK»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_ReqMessage», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_24_31 s t; have := h_TypeCorrect_12_24_33 s t; tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_ReqMessage», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_24_31 s t; have := h_TypeCorrect_12_24_33 s t; tla_bounded 4000000 (tla [«lookup_Clock», «lookup_ReqMessage», «lookup_TypeOK»])) | sorry

#print "@@ 22029 TypeCorrect_12_24_35"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_24_35 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_24_31 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_31 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_35 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Message», «lookup_TypeOK»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_Message», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_Message», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Message», «lookup_TypeOK»])) | sorry

#print "@@ 22036 TypeCorrect_12_24_36"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_24_36 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_24_31 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_31 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_36 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_24_31 s t; tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK»])) | sorry

#print "@@ 22043 TypeCorrect_12_24_qed"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_24_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_24_34 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_34 { cur := s, nxt := t }))
    (h_TypeCorrect_12_24_35 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_35 { cur := s, nxt := t }))
    (h_TypeCorrect_12_24_36 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_36 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_24_34 s t; have := h_TypeCorrect_12_24_35 s t; have := h_TypeCorrect_12_24_36 s t; tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_24_34 s t; have := h_TypeCorrect_12_24_35 s t; have := h_TypeCorrect_12_24_36 s t; tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK»])) | sorry

#print "@@ 22052 TypeCorrect_12_25_31"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_25_31 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_25_31 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Proc», «lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_ReceiveAck»]) | tla_bounded 4000000 (unfold_defs [«lookup_Proc», «lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_ReceiveAck»] at *; tla_rigid; tla_close h) | sorry

#print "@@ 22058 TypeCorrect_12_25_qed"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_25_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_25_31 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_25_31 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_25_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_25_31 s t; tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_25_31 s t; tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK»])) | sorry

#print "@@ 22065 TypeCorrect_12_26_31"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_26_31 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_26_31 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Proc», «lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_ReceiveRelease»]) | tla_bounded 4000000 (unfold_defs [«lookup_Proc», «lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_ReceiveRelease»] at *; tla_rigid; tla_close h) | sorry

#print "@@ 22071 TypeCorrect_12_26_qed"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_26_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_26_31 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_26_31 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_26_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_26_31 s t; tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_26_31 s t; tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK»])) | sorry

#print "@@ 22078 TypeCorrect_12_27"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_27 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_27 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Proc», «lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_vars»]) | tla_bounded 4000000 (unfold_defs [«lookup_Proc», «lookup_Clock», «lookup_Message», «lookup_TypeOK», «lookup_vars»] at *; tla_rigid; tla_close h) | sorry

#print "@@ 22084 TypeCorrect_12_2_qed"
set_option maxHeartbeats 9000000 in
theorem TypeCorrect_12_2_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_21 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_21 { cur := s, nxt := t }))
    (h_TypeCorrect_12_22 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_22 { cur := s, nxt := t }))
    (h_TypeCorrect_12_23 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_23 { cur := s, nxt := t }))
    (h_TypeCorrect_12_24_qed : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_24_qed { cur := s, nxt := t }))
    (h_TypeCorrect_12_25_qed : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_25_qed { cur := s, nxt := t }))
    (h_TypeCorrect_12_26_qed : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_26_qed { cur := s, nxt := t }))
    (h_TypeCorrect_12_27 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_27 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_2_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK», «lookup_Next»]) | tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK», «lookup_Next»] at *; tla_rigid; tla_close h) | (intro s t; have := h_TypeCorrect_12_21 s t; have := h_TypeCorrect_12_22 s t; have := h_TypeCorrect_12_23 s t; have := h_TypeCorrect_12_24_qed s t; have := h_TypeCorrect_12_25_qed s t; have := h_TypeCorrect_12_26_qed s t; have := h_TypeCorrect_12_27 s t; tla_bounded 4000000 (unfold_defs [«lookup_Clock», «lookup_TypeOK», «lookup_Next»] at *; tla_rigid; tla_close h)) | (intro s t; have := h_TypeCorrect_12_21 s t; have := h_TypeCorrect_12_22 s t; have := h_TypeCorrect_12_23 s t; have := h_TypeCorrect_12_24_qed s t; have := h_TypeCorrect_12_25_qed s t; have := h_TypeCorrect_12_26_qed s t; have := h_TypeCorrect_12_27 s t; tla_bounded 4000000 (tla [«lookup_Clock», «lookup_TypeOK», «lookup_Next»])) | sorry

#print "@@ 22097 TypeCorrect_12_qed"
theorem TypeCorrect_12_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_12_2 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_2 { cur := s, nxt := t }))
    (h_TypeCorrect_12_2_qed : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_2_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_qed { cur := s, nxt := t }) :=
  mp M c [] (.op
  "=>"
  [.name "TypeOK",
   .op
     "=>"
     [.op "[A]_" [.name "Next", .name "vars"],
      .op "'" [.name "TypeOK"]]]) (.op
  "=>"
  [.op
     "/\\"
     [.name "TypeOK",
      .op
        "[A]_"
        [.name "Next", .name "vars"]],
   .op "'" [.name "TypeOK"]]) (by decide +kernel) h_TypeCorrect_12_2 h_TypeCorrect_12_2_qed

#print "@@ 22118 TypeCorrect_qed"
theorem TypeCorrect_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_TypeCorrect_11 : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_11 { cur := s, nxt := t }))
    (h_TypeCorrect_12_qed : ∀ s t, M.holds (M.den (S M c) claim_TypeCorrect_12_qed { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      ∀ k, M.holds (M.den (S M c) (.name "TypeOK") (stepAt b k)) :=
  inv1 M c (.name "TypeOK") (by decide +kernel) h_TypeCorrect_11 h_TypeCorrect_12_qed (fun _ _ => closeE_imp_self (hs := []) (S_none M c "=>" (by decide +kernel)) (by simp) _)

#print "@@ 22127 TypeCorrect_steps"
/-- TypeCorrect, of its steps, in the module's definitions. -/
theorem TypeCorrect_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, M.holds (M.den (S M c) (.name "Init") (stepAt b 0)) →
      (∀ k, M.holds (M.den (S M c) (.op "[A]_" [.name "Next", .name "vars"]) (stepAt b k))) →
      ∀ k, M.holds (M.den (S M c) (.name "TypeOK") (stepAt b k)) :=
  (TypeCorrect_qed M c h hA (TypeCorrect_11 M c h hA) (TypeCorrect_12_qed M c h hA (TypeCorrect_12_2 M c h hA) (TypeCorrect_12_2_qed M c h hA (TypeCorrect_12_21 M c h hA) (TypeCorrect_12_22 M c h hA) (TypeCorrect_12_23 M c h hA) (TypeCorrect_12_24_qed M c h hA (TypeCorrect_12_24_34 M c h hA (TypeCorrect_12_24_31 M c h hA) (TypeCorrect_12_24_33 M c h hA (TypeCorrect_12_24_31 M c h hA) (TypeCorrect_12_24_32 M c h hA (TypeCorrect_12_24_31 M c h hA)))) (TypeCorrect_12_24_35 M c h hA (TypeCorrect_12_24_31 M c h hA)) (TypeCorrect_12_24_36 M c h hA (TypeCorrect_12_24_31 M c h hA))) (TypeCorrect_12_25_qed M c h hA (TypeCorrect_12_25_31 M c h hA)) (TypeCorrect_12_26_qed M c h hA (TypeCorrect_12_26_31 M c h hA)) (TypeCorrect_12_27 M c h hA))))

#print "@@ 22135 TypeCorrect_holds"
/-- TypeCorrect, in the module as written. -/
theorem TypeCorrect_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ b, (Ltl.atom (sem M c (.name "Init")) true).Sat (stepI M) b →
      (ltlBox (sem M c (.op "[A]_" [.name "Next", .name "vars"]))).Sat (stepI M) b →
      (ltlBox (sem M c (.name "TypeOK"))).Sat (stepI M) b := by
  rw [sem_eq M c (.name "Init") (by decide +kernel), sem_eq M c (.op "[A]_" [.name "Next", .name "vars"]) (by decide +kernel), sem_eq M c (.name "TypeOK") (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using TypeCorrect_steps M c h hA

#print "@@ 22144 toLtlWorld"
/-- The checker's context of the module's definitions, its constants
given `Γ`'s values, evaluating `n` deep, `states` and `enabled` what it has
found. -/
def toLtlWorld (Γ : List (_root_.String × Val)) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) : Ctx :=
  tie Oracle.exec { modWorld Γ D ["clock", "req", "ack", "network", "crit"] with states, enabled } n

#print "@@ 22151 toLtlWorld_w"
theorem toLtlWorld_w (Γ n states enabled) :
    (toLtlWorld Γ n states enabled).w = { modWorld Γ D ["clock", "req", "ack", "network", "crit"] with states, enabled } := by
  cases n <;> rfl

#print "@@ 22155 temporals"
/-- Its temporal definitions. -/
def temporals : List _root_.String := ["Spec", "TypeCorrect", "BasicInvariant", "ClockInvariant", "Safety", "BoundedNetworkInv"]

#print "@@ 22158 calm_world"
theorem calm_world (Γ n states enabled) : CalmWorld (toLtlWorld Γ n states enabled) temporals :=
  calmWorld_of (D := D) (vars := ["clock", "req", "ack", "network", "crit"]) (by rw [toLtlWorld_w]) (by decide +kernel)

#print "@@ 22161 sem_D"
/-- The scope `atomIn` reads an expression in, of this module, is `S`. -/
theorem sem_D {U : Type} (M : Model U) (c : Consts U) (e : Expr) : M.sem (κ M c) D e = M.den (S M c) e := by
  rw [Model.sem, scopeRec_flat D_later]
  rfl

#print "@@ 22166 TypeCorrect_toLtl"
set_option maxRecDepth 8192 in
/-- TypeCorrect, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem TypeCorrect_toLtl {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (v0 v1 : Val) (n : _root_.Nat) (states : Option (List State))
    (hA : Assumed M ⟨cOf M ι [("N", v0), ("maxClock", v1)], fun _ _ => M.default⟩)
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) :
    ∃ f, toLtl (toLtlWorld [("N", v0), ("maxClock", v1)] n states enabled) [] true (.op
  "=>"
  [.name "Spec", .op "[]" [.name "TypeOK"]]) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι [("N", v0), ("maxClock", v1)]) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι [("N", v0), ("maxClock", v1)], fun _ _ => M.default⟩
  have hκ : M.constScope ι [("N", v0), ("maxClock", v1)] = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world [("N", v0), ("maxClock", v1)] n states enabled
  have hd : (toLtlWorld [("N", v0), ("maxClock", v1)] n states enabled).w.defs = (modWorld [("N", v0), ("maxClock", v1)] D ["clock", "req", "ack", "network", "crit"]).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld [("N", v0), ("maxClock", v1)] D ["clock", "req", "ack", "network", "crit"]).defs.lookup x = some v → (toLtlWorld [("N", v0), ("maxClock", v1)] n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld [("N", v0), ("maxClock", v1)] D ["clock", "req", "ack", "network", "crit"]).defs.lookup x = none → (toLtlWorld [("N", v0), ("maxClock", v1)] n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld [("N", v0), ("maxClock", v1)] 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld [("N", v0), ("maxClock", v1)] n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  have hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    (writes_imp (temporal_hot calm_world (.left (by decide) (.name (d := .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op
        "[A]_"
        [.name "Next", .name "vars"]]]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))))) (by decide)) (writes_name (temporal_hot calm_world (.name (d := .op
  "/\\"
  [.name "Init",
   .op
     "[]"
     [.op
        "[A]_"
        [.name "Next", .name "vars"]]]) (by decide +kernel) (by decide) (.inl (lk _ _ rfl)) (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide)))) (by decide)) (.inl (lk _ _ rfl)) (writes_and (temporal_hot calm_world (.right (by decide) (by decide +kernel) (.op (n := 0) (by decide))) (by decide)) (writes_atom (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))))) (writes_box (temporal_calm calm_world (by decide +kernel) 64) (reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr _ (fun _ h => by simp at h)))))
    (by decide) (fun b ⟨H0, Hb⟩ => box_sat.2 (TypeCorrect_steps M c h hA b (atom_sat.1 H0) (box_sat.1 Hb)))

#print "@@ 22210 TypeCorrect_spec"
set_option maxRecDepth 8192 in
/-- TypeCorrect: `TypeOK` holds at each state of each behavior of
`specSys` where the constants have `Γ`'s values and the model `md` has
`Init` as an atom of the first state and `[Next]_vars` as an action of each step. -/
theorem TypeCorrect_spec {U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (Γ : List (_root_.String × Val)) (hΓ : Γ.map (·.1) = cnames) (hA : Assumed M (⟨cOf M ι Γ, fun _ _ => M.default⟩)) (md : Manyanlib.Ref.Model)
    (hi : Ltl.atom ((.name "Init" : Expr), ([] : Env)) true ∈ md.init)
    (hb : ((.op "[A]_" [.name "Next", .name "vars"] : Expr), ([] : Env)) ∈ md.box) :
    ∀ b, (specSys M ι Γ D md).Behaves b →
      ∀ k, M.holds (M.sem (M.constScope ι Γ) D (.name "TypeOK") (M.moment ι (b k) (b k))) :=
  spec_of_steps (ρ := S M (⟨cOf M ι Γ, fun _ _ => M.default⟩))
    (by rw [constScope_eq (by rw [hΓ]; decide +kernel), hΓ]; rfl)
    D_later (S_none M _ _ (by kdecide))
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide))
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide))
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide))
    (TypeCorrect_steps M (⟨cOf M ι Γ, fun _ _ => M.default⟩) h hA) hi hb

#print "@@ 22228 NotContainsAtMostOne"
set_option maxHeartbeats 9000000 in
theorem NotContainsAtMostOne {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_NotContainsAtMostOne { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Contains», «lookup_AtMostOne»]) | sorry

#print "@@ 22234 NotContainsAtMostOne_steps"
/-- NotContainsAtMostOne, of its steps, in the module's definitions. -/
theorem NotContainsAtMostOne_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_NotContainsAtMostOne { cur := s, nxt := t }) :=
  (NotContainsAtMostOne M c h hA)

#print "@@ 22240 NotContainsAtMostOne_holds"
/-- NotContainsAtMostOne, in the module as written. -/
theorem NotContainsAtMostOne_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_NotContainsAtMostOne { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_NotContainsAtMostOne (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using NotContainsAtMostOne_steps M c h hA

#print "@@ 22247 NotContainsPrecedes"
set_option maxHeartbeats 9000000 in
theorem NotContainsPrecedes {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_NotContainsPrecedes { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Contains», «lookup_Precedes»]) | sorry

#print "@@ 22253 NotContainsPrecedes_steps"
/-- NotContainsPrecedes, of its steps, in the module's definitions. -/
theorem NotContainsPrecedes_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_NotContainsPrecedes { cur := s, nxt := t }) :=
  (NotContainsPrecedes M c h hA)

#print "@@ 22259 NotContainsPrecedes_holds"
/-- NotContainsPrecedes, in the module as written. -/
theorem NotContainsPrecedes_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_NotContainsPrecedes { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_NotContainsPrecedes (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using NotContainsPrecedes_steps M c h hA

#print "@@ 22266 PrecedesHead_1"
set_option maxHeartbeats 9000000 in
theorem PrecedesHead_1 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_1 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock»]) | sorry

#print "@@ 22272 PrecedesHead_11"
set_option maxHeartbeats 9000000 in
theorem PrecedesHead_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Contains»]) | sorry

#print "@@ 22278 PrecedesHead_12"
set_option maxHeartbeats 9000000 in
theorem PrecedesHead_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_PrecedesHead_11 : ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_11 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Precedes»]) | (intro s t; have := h_PrecedesHead_11 s t; tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Precedes»])) | sorry

#print "@@ 22285 PrecedesHead_11_qed"
set_option maxHeartbeats 9000000 in
theorem PrecedesHead_11_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_PrecedesHead_11 : ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_11 { cur := s, nxt := t }))
    (h_PrecedesHead_12 : ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_12 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_11_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock»]) | (intro s t; have := h_PrecedesHead_11 s t; have := h_PrecedesHead_12 s t; tla_bounded 4000000 (tla [«lookup_Clock»])) | sorry

#print "@@ 22293 PrecedesHead_1_qed"
theorem PrecedesHead_1_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_PrecedesHead_11 : ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_11 { cur := s, nxt := t }))
    (h_PrecedesHead_11_qed : ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_11_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_1_qed { cur := s, nxt := t }) :=
  pick M c [Hyp.new "s" (.op "Seq" [.name "Message"]),
 Hyp.new "mt1" (.name "$any"),
 Hyp.new "mt2" (.name "$any"),
 Hyp.fact (.op "#" [.name "s", .op "<<>>" []]),
 Hyp.fact
   (.op
     "Precedes"
     [.name "s", .name "mt1", .name "mt2"]),
 Hyp.fact
   (.op
     "="
     [.op
        "app"
        [.op "Head" [.name "s"], .str "type"],
      .name "mt2"]),
 Hyp.fact (.op "Contains" [.name "s", .name "mt1"])] [("i", .op
  ".."
  [.int 1, .op "Len" [.name "s"]])] (.op
  "="
  [.op
     "app"
     [.op "app" [.name "s", .name "i"],
      .str "type"],
   .name "mt1"]) (.bool false) (by decide +kernel) (by decide +kernel) h_PrecedesHead_11 h_PrecedesHead_11_qed

#print "@@ 22323 PrecedesHead_qed"
theorem PrecedesHead_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_PrecedesHead_1 : ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_1 { cur := s, nxt := t }))
    (h_PrecedesHead_1_qed : ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_1_qed { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_qed { cur := s, nxt := t }) :=
  mp M c [Hyp.new "s" (.op "Seq" [.name "Message"]),
 Hyp.new "mt1" (.name "$any"),
 Hyp.new "mt2" (.name "$any"),
 Hyp.fact (.op "#" [.name "s", .op "<<>>" []]),
 Hyp.fact
   (.op
     "Precedes"
     [.name "s", .name "mt1", .name "mt2"]),
 Hyp.fact
   (.op
     "="
     [.op
        "app"
        [.op "Head" [.name "s"], .str "type"],
      .name "mt2"])] (.op
  "=>"
  [.op "Contains" [.name "s", .name "mt1"],
   .bool false]) (.op
  "~"
  [.op "Contains" [.name "s", .name "mt1"]]) (by decide +kernel) h_PrecedesHead_1 h_PrecedesHead_1_qed

#print "@@ 22349 PrecedesHead_steps"
/-- PrecedesHead, of its steps, in the module's definitions. -/
theorem PrecedesHead_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_PrecedesHead_qed { cur := s, nxt := t }) :=
  (PrecedesHead_qed M c h hA (PrecedesHead_1 M c h hA) (PrecedesHead_1_qed M c h hA (PrecedesHead_11 M c h hA) (PrecedesHead_11_qed M c h hA (PrecedesHead_11 M c h hA) (PrecedesHead_12 M c h hA (PrecedesHead_11 M c h hA)))))

#print "@@ 22355 PrecedesHead_holds"
/-- PrecedesHead, in the module as written. -/
theorem PrecedesHead_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_PrecedesHead_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_PrecedesHead_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using PrecedesHead_steps M c h hA

#print "@@ 22362 AtMostOneTail"
set_option maxHeartbeats 9000000 in
theorem AtMostOneTail {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_AtMostOneTail { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_AtMostOne»]) | sorry

#print "@@ 22368 AtMostOneTail_steps"
/-- AtMostOneTail, of its steps, in the module's definitions. -/
theorem AtMostOneTail_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_AtMostOneTail { cur := s, nxt := t }) :=
  (AtMostOneTail M c h hA)

#print "@@ 22374 AtMostOneTail_holds"
/-- AtMostOneTail, in the module as written. -/
theorem AtMostOneTail_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_AtMostOneTail { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_AtMostOneTail (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using AtMostOneTail_steps M c h hA

#print "@@ 22381 ContainsTail_11"
set_option maxHeartbeats 9000000 in
theorem ContainsTail_11 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_ContainsTail_11 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Contains», «lookup_AtMostOne»]) | sorry

#print "@@ 22387 ContainsTail_12"
set_option maxHeartbeats 9000000 in
theorem ContainsTail_12 {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_ContainsTail_12 { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Contains», «lookup_AtMostOne»]) | sorry

#print "@@ 22393 ContainsTail_qed"
set_option maxHeartbeats 9000000 in
theorem ContainsTail_qed {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c)
    (h_ContainsTail_11 : ∀ s t, M.holds (M.den (S M c) claim_ContainsTail_11 { cur := s, nxt := t }))
    (h_ContainsTail_12 : ∀ s t, M.holds (M.den (S M c) claim_ContainsTail_12 { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den (S M c) claim_ContainsTail_qed { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock»]) | (intro s t; have := h_ContainsTail_11 s t; have := h_ContainsTail_12 s t; tla_bounded 4000000 (tla [«lookup_Clock»])) | sorry

#print "@@ 22401 ContainsTail_steps"
/-- ContainsTail, of its steps, in the module's definitions. -/
theorem ContainsTail_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_ContainsTail_qed { cur := s, nxt := t }) :=
  (ContainsTail_qed M c h hA (ContainsTail_11 M c h hA) (ContainsTail_12 M c h hA))

#print "@@ 22407 ContainsTail_holds"
/-- ContainsTail, in the module as written. -/
theorem ContainsTail_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_ContainsTail_qed { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_ContainsTail_qed (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using ContainsTail_steps M c h hA

#print "@@ 22414 AtMostOneHead"
set_option maxHeartbeats 9000000 in
theorem AtMostOneHead {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_AtMostOneHead { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Contains», «lookup_AtMostOne»]) | sorry

#print "@@ 22420 AtMostOneHead_steps"
/-- AtMostOneHead, of its steps, in the module's definitions. -/
theorem AtMostOneHead_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_AtMostOneHead { cur := s, nxt := t }) :=
  (AtMostOneHead M c h hA)

#print "@@ 22426 AtMostOneHead_holds"
/-- AtMostOneHead, in the module as written. -/
theorem AtMostOneHead_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_AtMostOneHead { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_AtMostOneHead (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using AtMostOneHead_steps M c h hA

#print "@@ 22433 ContainsSend"
set_option maxHeartbeats 9000000 in
theorem ContainsSend {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_ContainsSend { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Contains»]) | sorry

#print "@@ 22439 ContainsSend_steps"
/-- ContainsSend, of its steps, in the module's definitions. -/
theorem ContainsSend_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_ContainsSend { cur := s, nxt := t }) :=
  (ContainsSend M c h hA)

#print "@@ 22445 ContainsSend_holds"
/-- ContainsSend, in the module as written. -/
theorem ContainsSend_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_ContainsSend { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_ContainsSend (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using ContainsSend_steps M c h hA

#print "@@ 22452 NotContainsSend"
set_option maxHeartbeats 9000000 in
theorem NotContainsSend {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_NotContainsSend { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_Contains», «lookup_AtMostOne»]) | sorry

#print "@@ 22458 NotContainsSend_steps"
/-- NotContainsSend, of its steps, in the module's definitions. -/
theorem NotContainsSend_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_NotContainsSend { cur := s, nxt := t }) :=
  (NotContainsSend M c h hA)

#print "@@ 22464 NotContainsSend_holds"
/-- NotContainsSend, in the module as written. -/
theorem NotContainsSend_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_NotContainsSend { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_NotContainsSend (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using NotContainsSend_steps M c h hA

#print "@@ 22471 AtMostOneSend"
set_option maxHeartbeats 9000000 in
theorem AtMostOneSend {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_AtMostOneSend { cur := s, nxt := t }) := by
  first | tla_bounded 4000000 (tla [«lookup_Clock», «lookup_AtMostOne»]) | sorry

#print "@@ 22477 AtMostOneSend_steps"
/-- AtMostOneSend, of its steps, in the module's definitions. -/
theorem AtMostOneSend_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_AtMostOneSend { cur := s, nxt := t }) :=
  (AtMostOneSend M c h hA)

