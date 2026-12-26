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

def dropped : List _root_.String := ["SequenceTheorems"]

theorem mods_eq : mods0.map (Spec.Model.prune dropped) = mods := by rfl

theorem prunable : Spec.Model.prunes? mods0 dropped (mods.length + 1) m = true := by decide +kernel

/-- The constants, of the module and those it extends. -/
def cnames : List _root_.String := ["N", "maxClock"]

/-- The operator constants, of the module and those it extends. -/
def onames : List _root_.String := []

/-- The constants, each `c`'s value or operator of values. -/
noncomputable def κ {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.constsScope cnames onames c

/-- What `e` means in the module as written. -/
noncomputable def sem {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Exp U :=
  M.modSem mods0 (mods.length + 1) m (κ M c) e

/-- The definitions of the module and of those it extends, in order. -/
def D : List (_root_.String × List _root_.String × Expr) := flatPlain mods (mods.length + 1) m

/-- Each expression: a plain module means each as its definitions do. -/
def ok (e : Expr) : Bool := true

/-- The scope they make. -/
noncomputable def S {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.scopeOf (κ M c ++ M.preludeScope) D

/-- Each definition uses only what is defined before it, and no name twice:
checked once, as each lemma below needs both. -/
theorem D_later_129 : laterUses? (D.drop 129) = true := by decide +kernel
theorem D_later_128 : laterUses? (D.drop 128) = true := laterUses?_at (by decide +kernel) D_later_129
theorem D_later_127 : laterUses? (D.drop 127) = true := laterUses?_at (by decide +kernel) D_later_128
theorem D_later_126 : laterUses? (D.drop 126) = true := laterUses?_at (by decide +kernel) D_later_127
theorem D_later_125 : laterUses? (D.drop 125) = true := laterUses?_at (by decide +kernel) D_later_126
theorem D_later_124 : laterUses? (D.drop 124) = true := laterUses?_at (by decide +kernel) D_later_125
theorem D_later_123 : laterUses? (D.drop 123) = true := laterUses?_at (by decide +kernel) D_later_124
theorem D_later_122 : laterUses? (D.drop 122) = true := laterUses?_at (by decide +kernel) D_later_123
theorem D_later_121 : laterUses? (D.drop 121) = true := laterUses?_at (by decide +kernel) D_later_122
theorem D_later_120 : laterUses? (D.drop 120) = true := laterUses?_at (by decide +kernel) D_later_121
theorem D_later_119 : laterUses? (D.drop 119) = true := laterUses?_at (by decide +kernel) D_later_120
theorem D_later_118 : laterUses? (D.drop 118) = true := laterUses?_at (by decide +kernel) D_later_119
theorem D_later_117 : laterUses? (D.drop 117) = true := laterUses?_at (by decide +kernel) D_later_118
theorem D_later_116 : laterUses? (D.drop 116) = true := laterUses?_at (by decide +kernel) D_later_117
theorem D_later_115 : laterUses? (D.drop 115) = true := laterUses?_at (by decide +kernel) D_later_116
theorem D_later_114 : laterUses? (D.drop 114) = true := laterUses?_at (by decide +kernel) D_later_115
theorem D_later_113 : laterUses? (D.drop 113) = true := laterUses?_at (by decide +kernel) D_later_114
theorem D_later_112 : laterUses? (D.drop 112) = true := laterUses?_at (by decide +kernel) D_later_113
theorem D_later_111 : laterUses? (D.drop 111) = true := laterUses?_at (by decide +kernel) D_later_112
theorem D_later_110 : laterUses? (D.drop 110) = true := laterUses?_at (by decide +kernel) D_later_111
theorem D_later_109 : laterUses? (D.drop 109) = true := laterUses?_at (by decide +kernel) D_later_110
theorem D_later_108 : laterUses? (D.drop 108) = true := laterUses?_at (by decide +kernel) D_later_109
theorem D_later_107 : laterUses? (D.drop 107) = true := laterUses?_at (by decide +kernel) D_later_108
theorem D_later_106 : laterUses? (D.drop 106) = true := laterUses?_at (by decide +kernel) D_later_107
theorem D_later_105 : laterUses? (D.drop 105) = true := laterUses?_at (by decide +kernel) D_later_106
theorem D_later_104 : laterUses? (D.drop 104) = true := laterUses?_at (by decide +kernel) D_later_105
theorem D_later_103 : laterUses? (D.drop 103) = true := laterUses?_at (by decide +kernel) D_later_104
theorem D_later_102 : laterUses? (D.drop 102) = true := laterUses?_at (by decide +kernel) D_later_103
theorem D_later_101 : laterUses? (D.drop 101) = true := laterUses?_at (by decide +kernel) D_later_102
theorem D_later_100 : laterUses? (D.drop 100) = true := laterUses?_at (by decide +kernel) D_later_101
theorem D_later_99 : laterUses? (D.drop 99) = true := laterUses?_at (by decide +kernel) D_later_100
theorem D_later_98 : laterUses? (D.drop 98) = true := laterUses?_at (by decide +kernel) D_later_99
theorem D_later_97 : laterUses? (D.drop 97) = true := laterUses?_at (by decide +kernel) D_later_98
theorem D_later_96 : laterUses? (D.drop 96) = true := laterUses?_at (by decide +kernel) D_later_97
theorem D_later_95 : laterUses? (D.drop 95) = true := laterUses?_at (by decide +kernel) D_later_96
theorem D_later_94 : laterUses? (D.drop 94) = true := laterUses?_at (by decide +kernel) D_later_95
theorem D_later_93 : laterUses? (D.drop 93) = true := laterUses?_at (by decide +kernel) D_later_94
theorem D_later_92 : laterUses? (D.drop 92) = true := laterUses?_at (by decide +kernel) D_later_93
theorem D_later_91 : laterUses? (D.drop 91) = true := laterUses?_at (by decide +kernel) D_later_92
theorem D_later_90 : laterUses? (D.drop 90) = true := laterUses?_at (by decide +kernel) D_later_91
theorem D_later_89 : laterUses? (D.drop 89) = true := laterUses?_at (by decide +kernel) D_later_90
theorem D_later_88 : laterUses? (D.drop 88) = true := laterUses?_at (by decide +kernel) D_later_89
theorem D_later_87 : laterUses? (D.drop 87) = true := laterUses?_at (by decide +kernel) D_later_88
theorem D_later_86 : laterUses? (D.drop 86) = true := laterUses?_at (by decide +kernel) D_later_87
theorem D_later_85 : laterUses? (D.drop 85) = true := laterUses?_at (by decide +kernel) D_later_86
theorem D_later_84 : laterUses? (D.drop 84) = true := laterUses?_at (by decide +kernel) D_later_85
theorem D_later_83 : laterUses? (D.drop 83) = true := laterUses?_at (by decide +kernel) D_later_84
theorem D_later_82 : laterUses? (D.drop 82) = true := laterUses?_at (by decide +kernel) D_later_83
theorem D_later_81 : laterUses? (D.drop 81) = true := laterUses?_at (by decide +kernel) D_later_82
theorem D_later_80 : laterUses? (D.drop 80) = true := laterUses?_at (by decide +kernel) D_later_81
theorem D_later_79 : laterUses? (D.drop 79) = true := laterUses?_at (by decide +kernel) D_later_80
theorem D_later_78 : laterUses? (D.drop 78) = true := laterUses?_at (by decide +kernel) D_later_79
theorem D_later_77 : laterUses? (D.drop 77) = true := laterUses?_at (by decide +kernel) D_later_78
theorem D_later_76 : laterUses? (D.drop 76) = true := laterUses?_at (by decide +kernel) D_later_77
theorem D_later_75 : laterUses? (D.drop 75) = true := laterUses?_at (by decide +kernel) D_later_76
theorem D_later_74 : laterUses? (D.drop 74) = true := laterUses?_at (by decide +kernel) D_later_75
theorem D_later_73 : laterUses? (D.drop 73) = true := laterUses?_at (by decide +kernel) D_later_74
theorem D_later_72 : laterUses? (D.drop 72) = true := laterUses?_at (by decide +kernel) D_later_73
theorem D_later_71 : laterUses? (D.drop 71) = true := laterUses?_at (by decide +kernel) D_later_72
theorem D_later_70 : laterUses? (D.drop 70) = true := laterUses?_at (by decide +kernel) D_later_71
theorem D_later_69 : laterUses? (D.drop 69) = true := laterUses?_at (by decide +kernel) D_later_70
theorem D_later_68 : laterUses? (D.drop 68) = true := laterUses?_at (by decide +kernel) D_later_69
theorem D_later_67 : laterUses? (D.drop 67) = true := laterUses?_at (by decide +kernel) D_later_68
theorem D_later_66 : laterUses? (D.drop 66) = true := laterUses?_at (by decide +kernel) D_later_67
theorem D_later_65 : laterUses? (D.drop 65) = true := laterUses?_at (by decide +kernel) D_later_66
theorem D_later_64 : laterUses? (D.drop 64) = true := laterUses?_at (by decide +kernel) D_later_65
theorem D_later_63 : laterUses? (D.drop 63) = true := laterUses?_at (by decide +kernel) D_later_64
theorem D_later_62 : laterUses? (D.drop 62) = true := laterUses?_at (by decide +kernel) D_later_63
theorem D_later_61 : laterUses? (D.drop 61) = true := laterUses?_at (by decide +kernel) D_later_62
theorem D_later_60 : laterUses? (D.drop 60) = true := laterUses?_at (by decide +kernel) D_later_61
theorem D_later_59 : laterUses? (D.drop 59) = true := laterUses?_at (by decide +kernel) D_later_60
theorem D_later_58 : laterUses? (D.drop 58) = true := laterUses?_at (by decide +kernel) D_later_59
theorem D_later_57 : laterUses? (D.drop 57) = true := laterUses?_at (by decide +kernel) D_later_58
theorem D_later_56 : laterUses? (D.drop 56) = true := laterUses?_at (by decide +kernel) D_later_57
theorem D_later_55 : laterUses? (D.drop 55) = true := laterUses?_at (by decide +kernel) D_later_56
theorem D_later_54 : laterUses? (D.drop 54) = true := laterUses?_at (by decide +kernel) D_later_55
theorem D_later_53 : laterUses? (D.drop 53) = true := laterUses?_at (by decide +kernel) D_later_54
theorem D_later_52 : laterUses? (D.drop 52) = true := laterUses?_at (by decide +kernel) D_later_53
theorem D_later_51 : laterUses? (D.drop 51) = true := laterUses?_at (by decide +kernel) D_later_52
theorem D_later_50 : laterUses? (D.drop 50) = true := laterUses?_at (by decide +kernel) D_later_51
theorem D_later_49 : laterUses? (D.drop 49) = true := laterUses?_at (by decide +kernel) D_later_50
theorem D_later_48 : laterUses? (D.drop 48) = true := laterUses?_at (by decide +kernel) D_later_49
theorem D_later_47 : laterUses? (D.drop 47) = true := laterUses?_at (by decide +kernel) D_later_48
theorem D_later_46 : laterUses? (D.drop 46) = true := laterUses?_at (by decide +kernel) D_later_47
theorem D_later_45 : laterUses? (D.drop 45) = true := laterUses?_at (by decide +kernel) D_later_46
theorem D_later_44 : laterUses? (D.drop 44) = true := laterUses?_at (by decide +kernel) D_later_45
theorem D_later_43 : laterUses? (D.drop 43) = true := laterUses?_at (by decide +kernel) D_later_44
theorem D_later_42 : laterUses? (D.drop 42) = true := laterUses?_at (by decide +kernel) D_later_43
theorem D_later_41 : laterUses? (D.drop 41) = true := laterUses?_at (by decide +kernel) D_later_42
theorem D_later_40 : laterUses? (D.drop 40) = true := laterUses?_at (by decide +kernel) D_later_41
theorem D_later_39 : laterUses? (D.drop 39) = true := laterUses?_at (by decide +kernel) D_later_40
theorem D_later_38 : laterUses? (D.drop 38) = true := laterUses?_at (by decide +kernel) D_later_39
theorem D_later_37 : laterUses? (D.drop 37) = true := laterUses?_at (by decide +kernel) D_later_38
theorem D_later_36 : laterUses? (D.drop 36) = true := laterUses?_at (by decide +kernel) D_later_37
theorem D_later_35 : laterUses? (D.drop 35) = true := laterUses?_at (by decide +kernel) D_later_36
theorem D_later_34 : laterUses? (D.drop 34) = true := laterUses?_at (by decide +kernel) D_later_35
theorem D_later_33 : laterUses? (D.drop 33) = true := laterUses?_at (by decide +kernel) D_later_34
theorem D_later_32 : laterUses? (D.drop 32) = true := laterUses?_at (by decide +kernel) D_later_33
theorem D_later_31 : laterUses? (D.drop 31) = true := laterUses?_at (by decide +kernel) D_later_32
theorem D_later_30 : laterUses? (D.drop 30) = true := laterUses?_at (by decide +kernel) D_later_31
theorem D_later_29 : laterUses? (D.drop 29) = true := laterUses?_at (by decide +kernel) D_later_30
theorem D_later_28 : laterUses? (D.drop 28) = true := laterUses?_at (by decide +kernel) D_later_29
theorem D_later_27 : laterUses? (D.drop 27) = true := laterUses?_at (by decide +kernel) D_later_28
theorem D_later_26 : laterUses? (D.drop 26) = true := laterUses?_at (by decide +kernel) D_later_27
theorem D_later_25 : laterUses? (D.drop 25) = true := laterUses?_at (by decide +kernel) D_later_26
theorem D_later_24 : laterUses? (D.drop 24) = true := laterUses?_at (by decide +kernel) D_later_25
theorem D_later_23 : laterUses? (D.drop 23) = true := laterUses?_at (by decide +kernel) D_later_24
theorem D_later_22 : laterUses? (D.drop 22) = true := laterUses?_at (by decide +kernel) D_later_23
theorem D_later_21 : laterUses? (D.drop 21) = true := laterUses?_at (by decide +kernel) D_later_22
theorem D_later_20 : laterUses? (D.drop 20) = true := laterUses?_at (by decide +kernel) D_later_21
theorem D_later_19 : laterUses? (D.drop 19) = true := laterUses?_at (by decide +kernel) D_later_20
theorem D_later_18 : laterUses? (D.drop 18) = true := laterUses?_at (by decide +kernel) D_later_19
theorem D_later_17 : laterUses? (D.drop 17) = true := laterUses?_at (by decide +kernel) D_later_18
theorem D_later_16 : laterUses? (D.drop 16) = true := laterUses?_at (by decide +kernel) D_later_17
theorem D_later_15 : laterUses? (D.drop 15) = true := laterUses?_at (by decide +kernel) D_later_16
theorem D_later_14 : laterUses? (D.drop 14) = true := laterUses?_at (by decide +kernel) D_later_15
theorem D_later_13 : laterUses? (D.drop 13) = true := laterUses?_at (by decide +kernel) D_later_14
theorem D_later_12 : laterUses? (D.drop 12) = true := laterUses?_at (by decide +kernel) D_later_13
theorem D_later_11 : laterUses? (D.drop 11) = true := laterUses?_at (by decide +kernel) D_later_12
theorem D_later_10 : laterUses? (D.drop 10) = true := laterUses?_at (by decide +kernel) D_later_11
theorem D_later_9 : laterUses? (D.drop 9) = true := laterUses?_at (by decide +kernel) D_later_10
theorem D_later_8 : laterUses? (D.drop 8) = true := laterUses?_at (by decide +kernel) D_later_9
theorem D_later_7 : laterUses? (D.drop 7) = true := laterUses?_at (by decide +kernel) D_later_8
theorem D_later_6 : laterUses? (D.drop 6) = true := laterUses?_at (by decide +kernel) D_later_7
theorem D_later_5 : laterUses? (D.drop 5) = true := laterUses?_at (by decide +kernel) D_later_6
theorem D_later_4 : laterUses? (D.drop 4) = true := laterUses?_at (by decide +kernel) D_later_5
theorem D_later_3 : laterUses? (D.drop 3) = true := laterUses?_at (by decide +kernel) D_later_4
theorem D_later_2 : laterUses? (D.drop 2) = true := laterUses?_at (by decide +kernel) D_later_3
theorem D_later_1 : laterUses? (D.drop 1) = true := laterUses?_at (by decide +kernel) D_later_2
theorem D_later_0 : laterUses? (D.drop 0) = true := laterUses?_at (by decide +kernel) D_later_1

theorem D_later : Later D := laterUses?_sound D_later_0

theorem D_nodup : (D.map (·.1)).Nodup := nodup_of_keys (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- The module as written means what its definitions do. -/
theorem sem_eq {U : Type} (M : Model U) (c : Consts U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  rw [sem, ← M.modSem_prune dropped mods0 (mods.length + 1) m prunable (by rfl), mods_eq, M.modSem_flat (plain?_sound (by kdecide)) D_nodup (scoped?_sound (by rw [scoped?_fast]; kdecide))
    D_later, show flatPlain mods (mods.length + 1) m = D from rfl, Model.sem, scopeRec_flat D_later]
  rfl

/-- NType == N \in Nat -/
theorem «lookup_NType» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "NType" = some (.exp (M.den (S M c) (.op "\\in" [.name "N", .name "Nat"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 0) rfl)
    (by decide +kernel)

/-- maxClockType == maxClock \in Nat -/
theorem «lookup_maxClockType» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "maxClockType" = some (.exp (M.den (S M c) (.op "\\in" [.name "maxClock", .name "Nat"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 1) rfl)
    (by decide +kernel)

/-- Proc == 1 .. N -/
theorem «lookup_Proc» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Proc" = some (.exp (M.den (S M c) (.op ".." [.int 1, .name "N"]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 2) rfl)
    (by decide +kernel)

/-- Clock == Nat \ {0} -/
theorem «lookup_Clock» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Clock" = some (.exp (M.den (S M c) (.op
  "\\"
  [.name "Nat", .op "{}" [.int 0]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- ReqMessage(c) == [type |-> "req", clock |-> c] -/
theorem «lookup_ReqMessage» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ReqMessage" = some (.op fun as => M.den (M.bindParams ["c"] as ++ S M c) (.record
  [("type", .str "req"), ("clock", .name "c")])) :=
  lookup_flat (D := D) (ps := ["c"]) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

/-- AckMessage == [type |-> "ack", clock |-> 0] -/
theorem «lookup_AckMessage» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AckMessage" = some (.exp (M.den (S M c) (.record
  [("type", .str "ack"), ("clock", .int 0)]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

/-- RelMessage == [type |-> "rel", clock |-> 0] -/
theorem «lookup_RelMessage» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "RelMessage" = some (.exp (M.den (S M c) (.record
  [("type", .str "rel"), ("clock", .int 0)]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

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

/-- Restrict(f, S) == [x \in S |-> f[x]] -/
theorem «lookup_Restrict» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Restrict" = some (.op fun as => M.den (M.bindParams ["f", "S"] as ++ S M c) (.bind
  (.fcn)
  "x"
  (.name "S")
  (.op "app" [.name "f", .name "x"]))) :=
  lookup_flat (D := D) (ps := ["f", "S"]) D_later D_nodup (List.mem_of_getElem? (i := 25) rfl)
    (by decide +kernel)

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

/-- Range(f) == {f[x] : x \in (DOMAIN f)} -/
theorem «lookup_Range» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Range" = some (.op fun as => M.den (M.bindParams ["f"] as ++ S M c) (.bind
  (.map)
  "x"
  (.op "DOMAIN" [.name "f"])
  (.op "app" [.name "f", .name "x"]))) :=
  lookup_flat (D := D) (ps := ["f"]) D_later D_nodup (List.mem_of_getElem? (i := 29) rfl)
    (by decide +kernel)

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

/-- AntiFunction(f) == Inverse(f, DOMAIN f, Range(f)) -/
theorem «lookup_AntiFunction» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AntiFunction" = some (.op fun as => M.den (M.bindParams ["f"] as ++ S M c) (.op
  "Inverse"
  [.name "f",
   .op "DOMAIN" [.name "f"],
   .op "Range" [.name "f"]])) :=
  lookup_flat (D := D) (ps := ["f"]) D_later D_nodup (List.mem_of_getElem? (i := 32) rfl)
    (by decide +kernel)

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

/-- Injection(S, T) == {M \in [S -> T] : IsInjective(M)} -/
theorem «lookup_Injection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Injection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.bind
  (.filter)
  "M"
  (.op "->" [.name "S", .name "T"])
  (.op "IsInjective" [.name "M"]))) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 34) rfl)
    (by decide +kernel)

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

/-- Bijection(S, T) == Injection(S, T) \cap Surjection(S, T) -/
theorem «lookup_Bijection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Bijection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.op
  "\\cap"
  [.op "Injection" [.name "S", .name "T"],
   .op "Surjection" [.name "S", .name "T"]])) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 36) rfl)
    (by decide +kernel)

/-- ExistsInjection(S, T) == Injection(S, T) # {} -/
theorem «lookup_ExistsInjection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ExistsInjection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.op
  "#"
  [.op "Injection" [.name "S", .name "T"],
   .op "{}" []])) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 37) rfl)
    (by decide +kernel)

/-- ExistsSurjection(S, T) == Surjection(S, T) # {} -/
theorem «lookup_ExistsSurjection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ExistsSurjection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.op
  "#"
  [.op "Surjection" [.name "S", .name "T"],
   .op "{}" []])) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 38) rfl)
    (by decide +kernel)

/-- ExistsBijection(S, T) == Bijection(S, T) # {} -/
theorem «lookup_ExistsBijection» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ExistsBijection" = some (.op fun as => M.den (M.bindParams ["S", "T"] as ++ S M c) (.op
  "#"
  [.op "Bijection" [.name "S", .name "T"],
   .op "{}" []])) :=
  lookup_flat (D := D) (ps := ["S", "T"]) D_later D_nodup (List.mem_of_getElem? (i := 39) rfl)
    (by decide +kernel)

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

/-- SumFunction(fun) == SumFunctionOnSet(fun, DOMAIN fun) -/
theorem «lookup_SumFunction» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SumFunction" = some (.op fun as => M.den (M.bindParams ["fun"] as ++ S M c) (.op
  "SumFunctionOnSet"
  [.name "fun", .op "DOMAIN" [.name "fun"]])) :=
  lookup_flat (D := D) (ps := ["fun"]) D_later D_nodup (List.mem_of_getElem? (i := 43) rfl)
    (by decide +kernel)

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

/-- SimpleArithmetic == TRUE -/
theorem «lookup_SimpleArithmetic» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SimpleArithmetic" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 47) rfl)
    (by decide +kernel)

/-- SMT == TRUE -/
theorem «lookup_SMT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SMT" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 48) rfl)
    (by decide +kernel)

/-- SMTT(X) == TRUE -/
theorem «lookup_SMTT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SMTT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 49) rfl)
    (by decide +kernel)

/-- CVC3 == TRUE -/
theorem «lookup_CVC3» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CVC3" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 50) rfl)
    (by decide +kernel)

/-- CVC3T(X) == TRUE -/
theorem «lookup_CVC3T» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CVC3T" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 51) rfl)
    (by decide +kernel)

/-- CVC4 == TRUE -/
theorem «lookup_CVC4» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CVC4" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 52) rfl)
    (by decide +kernel)

/-- CVC4T(X) == TRUE -/
theorem «lookup_CVC4T» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CVC4T" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 53) rfl)
    (by decide +kernel)

/-- Yices == TRUE -/
theorem «lookup_Yices» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Yices" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 54) rfl)
    (by decide +kernel)

/-- YicesT(X) == TRUE -/
theorem «lookup_YicesT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "YicesT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 55) rfl)
    (by decide +kernel)

/-- veriT == TRUE -/
theorem «lookup_veriT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "veriT" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 56) rfl)
    (by decide +kernel)

/-- veriTT(X) == TRUE -/
theorem «lookup_veriTT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "veriTT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 57) rfl)
    (by decide +kernel)

/-- Zipper == TRUE -/
theorem «lookup_Zipper» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Zipper" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 58) rfl)
    (by decide +kernel)

/-- ZipperT(X) == TRUE -/
theorem «lookup_ZipperT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ZipperT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 59) rfl)
    (by decide +kernel)

/-- Z3 == TRUE -/
theorem «lookup_Z3» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Z3" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 60) rfl)
    (by decide +kernel)

/-- Z3T(X) == TRUE -/
theorem «lookup_Z3T» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Z3T" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 61) rfl)
    (by decide +kernel)

/-- Spass == TRUE -/
theorem «lookup_Spass» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Spass" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 62) rfl)
    (by decide +kernel)

/-- SpassT(X) == TRUE -/
theorem «lookup_SpassT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SpassT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 63) rfl)
    (by decide +kernel)

/-- LS4 == TRUE -/
theorem «lookup_LS4» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "LS4" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 64) rfl)
    (by decide +kernel)

/-- LS4T(X) == TRUE -/
theorem «lookup_LS4T» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "LS4T" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 65) rfl)
    (by decide +kernel)

/-- PTL == TRUE -/
theorem «lookup_PTL» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "PTL" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 66) rfl)
    (by decide +kernel)

/-- Zenon == TRUE -/
theorem «lookup_Zenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Zenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 67) rfl)
    (by decide +kernel)

/-- ZenonT(X) == TRUE -/
theorem «lookup_ZenonT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ZenonT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 68) rfl)
    (by decide +kernel)

/-- Isa == TRUE -/
theorem «lookup_Isa» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Isa" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 69) rfl)
    (by decide +kernel)

/-- IsaT(X) == TRUE -/
theorem «lookup_IsaT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IsaT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 70) rfl)
    (by decide +kernel)

/-- IsaM(X) == TRUE -/
theorem «lookup_IsaM» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IsaM" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 71) rfl)
    (by decide +kernel)

/-- IsaMT(X, Y) == TRUE -/
theorem «lookup_IsaMT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IsaMT" = some (.op fun as => M.den (M.bindParams ["X", "Y"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X", "Y"]) D_later D_nodup (List.mem_of_getElem? (i := 72) rfl)
    (by decide +kernel)

/-- IsaWithSetExtensionality == TRUE -/
theorem «lookup_IsaWithSetExtensionality» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IsaWithSetExtensionality" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 73) rfl)
    (by decide +kernel)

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

/-- SlowZenon == TRUE -/
theorem «lookup_SlowZenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowZenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 76) rfl)
    (by decide +kernel)

/-- SlowerZenon == TRUE -/
theorem «lookup_SlowerZenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerZenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 77) rfl)
    (by decide +kernel)

/-- VerySlowZenon == TRUE -/
theorem «lookup_VerySlowZenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "VerySlowZenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 78) rfl)
    (by decide +kernel)

/-- SlowestZenon == TRUE -/
theorem «lookup_SlowestZenon» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestZenon" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 79) rfl)
    (by decide +kernel)

/-- Auto == TRUE -/
theorem «lookup_Auto» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Auto" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 80) rfl)
    (by decide +kernel)

/-- SlowAuto == TRUE -/
theorem «lookup_SlowAuto» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowAuto" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 81) rfl)
    (by decide +kernel)

/-- SlowerAuto == TRUE -/
theorem «lookup_SlowerAuto» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerAuto" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 82) rfl)
    (by decide +kernel)

/-- SlowestAuto == TRUE -/
theorem «lookup_SlowestAuto» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestAuto" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 83) rfl)
    (by decide +kernel)

/-- Force == TRUE -/
theorem «lookup_Force» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Force" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 84) rfl)
    (by decide +kernel)

/-- SlowForce == TRUE -/
theorem «lookup_SlowForce» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowForce" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 85) rfl)
    (by decide +kernel)

/-- SlowerForce == TRUE -/
theorem «lookup_SlowerForce» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerForce" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 86) rfl)
    (by decide +kernel)

/-- SlowestForce == TRUE -/
theorem «lookup_SlowestForce» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestForce" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 87) rfl)
    (by decide +kernel)

/-- SimplifyAndSolve == TRUE -/
theorem «lookup_SimplifyAndSolve» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SimplifyAndSolve" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 88) rfl)
    (by decide +kernel)

/-- SlowSimplifyAndSolve == TRUE -/
theorem «lookup_SlowSimplifyAndSolve» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowSimplifyAndSolve" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 89) rfl)
    (by decide +kernel)

/-- SlowerSimplifyAndSolve == TRUE -/
theorem «lookup_SlowerSimplifyAndSolve» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerSimplifyAndSolve" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 90) rfl)
    (by decide +kernel)

/-- SlowestSimplifyAndSolve == TRUE -/
theorem «lookup_SlowestSimplifyAndSolve» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestSimplifyAndSolve" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 91) rfl)
    (by decide +kernel)

/-- Simplification == TRUE -/
theorem «lookup_Simplification» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Simplification" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 92) rfl)
    (by decide +kernel)

/-- SlowSimplification == TRUE -/
theorem «lookup_SlowSimplification» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowSimplification" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 93) rfl)
    (by decide +kernel)

/-- SlowerSimplification == TRUE -/
theorem «lookup_SlowerSimplification» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerSimplification" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 94) rfl)
    (by decide +kernel)

/-- SlowestSimplification == TRUE -/
theorem «lookup_SlowestSimplification» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestSimplification" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 95) rfl)
    (by decide +kernel)

/-- Blast == TRUE -/
theorem «lookup_Blast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Blast" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 96) rfl)
    (by decide +kernel)

/-- SlowBlast == TRUE -/
theorem «lookup_SlowBlast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowBlast" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 97) rfl)
    (by decide +kernel)

/-- SlowerBlast == TRUE -/
theorem «lookup_SlowerBlast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowerBlast" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 98) rfl)
    (by decide +kernel)

/-- SlowestBlast == TRUE -/
theorem «lookup_SlowestBlast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SlowestBlast" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 99) rfl)
    (by decide +kernel)

/-- AutoBlast == TRUE -/
theorem «lookup_AutoBlast» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AutoBlast" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 100) rfl)
    (by decide +kernel)

/-- AllProvers == TRUE -/
theorem «lookup_AllProvers» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllProvers" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 101) rfl)
    (by decide +kernel)

/-- AllProversT(X) == TRUE -/
theorem «lookup_AllProversT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllProversT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 102) rfl)
    (by decide +kernel)

/-- AllSMT == TRUE -/
theorem «lookup_AllSMT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllSMT" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 103) rfl)
    (by decide +kernel)

/-- AllSMTT(X) == TRUE -/
theorem «lookup_AllSMTT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllSMTT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 104) rfl)
    (by decide +kernel)

/-- AllIsa == TRUE -/
theorem «lookup_AllIsa» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllIsa" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 105) rfl)
    (by decide +kernel)

/-- AllIsaT(X) == TRUE -/
theorem «lookup_AllIsaT» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AllIsaT" = some (.op fun as => M.den (M.bindParams ["X"] as ++ S M c) (.bool true)) :=
  lookup_flat (D := D) (ps := ["X"]) D_later D_nodup (List.mem_of_getElem? (i := 106) rfl)
    (by decide +kernel)

/-- ExpandENABLED == TRUE -/
theorem «lookup_ExpandENABLED» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ExpandENABLED" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 107) rfl)
    (by decide +kernel)

/-- ExpandCdot == TRUE -/
theorem «lookup_ExpandCdot» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ExpandCdot" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 108) rfl)
    (by decide +kernel)

/-- AutoUSE == TRUE -/
theorem «lookup_AutoUSE» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "AutoUSE" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 109) rfl)
    (by decide +kernel)

/-- Lambdify == TRUE -/
theorem «lookup_Lambdify» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Lambdify" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 110) rfl)
    (by decide +kernel)

/-- ENABLEDaxioms == TRUE -/
theorem «lookup_ENABLEDaxioms» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ENABLEDaxioms" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 111) rfl)
    (by decide +kernel)

/-- LevelComparison == TRUE -/
theorem «lookup_LevelComparison» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "LevelComparison" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 112) rfl)
    (by decide +kernel)

/-- EnabledWrapper(Op) == FALSE -/
theorem «lookup_EnabledWrapper» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "EnabledWrapper" = some (.op fun as => M.den (M.bindParams ["Op"] as ++ S M c) (.bool false)) :=
  lookup_flat (D := D) (ps := ["Op"]) D_later D_nodup (List.mem_of_getElem? (i := 113) rfl)
    (by decide +kernel)

/-- CdotWrapper(Op) == FALSE -/
theorem «lookup_CdotWrapper» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CdotWrapper" = some (.op fun as => M.den (M.bindParams ["Op"] as ++ S M c) (.bool false)) :=
  lookup_flat (D := D) (ps := ["Op"]) D_later D_nodup (List.mem_of_getElem? (i := 114) rfl)
    (by decide +kernel)

/-- Trivial == TRUE -/
theorem «lookup_Trivial» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Trivial" = some (.exp (M.den (S M c) (.bool true))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 115) rfl)
    (by decide +kernel)

/-- TypeCorrect == Spec => [] TypeOK -/
theorem «lookup_TypeCorrect» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "TypeCorrect" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec", .op "[]" [.name "TypeOK"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 116) rfl)
    (by decide +kernel)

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

/-- BasicInvariant == Spec => [] BasicInv -/
theorem «lookup_BasicInvariant» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "BasicInvariant" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec", .op "[]" [.name "BasicInv"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 123) rfl)
    (by decide +kernel)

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

/-- ClockInvariant == Spec => [] ClockInv -/
theorem «lookup_ClockInvariant» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ClockInvariant" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec", .op "[]" [.name "ClockInv"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 126) rfl)
    (by decide +kernel)

/-- Safety == Spec => [] Mutex -/
theorem «lookup_Safety» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Safety" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec", .op "[]" [.name "Mutex"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 127) rfl)
    (by decide +kernel)

/-- BoundedNetworkInv == Spec => [] BoundedNetwork -/
theorem «lookup_BoundedNetworkInv» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "BoundedNetworkInv" = some (.exp (M.den (S M c) (.op
  "=>"
  [.name "Spec",
   .op "[]" [.name "BoundedNetwork"]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 128) rfl)
    (by decide +kernel)


/-- A name neither the module defines, nor a constant, nor the prelude:
a variable, or an operator TLAPS has. -/
theorem S_none {U : Type} (M : Model U) (c : Consts U) (x : _root_.String)
    (h : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains x = false) : (S M c).lookup x = none :=
  constsScope_none h

/-- `e` holds of every two states, in the module's definitions. -/
def Valid {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Prop :=
  ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t })

/-- The assumptions hold. -/
def Assumed {U : Type} (M : Model U) (c : Consts U) : Prop :=
  Valid M c (.name "NType") ∧ Valid M c (.name "maxClockType")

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

/-- `ENABLED <<A>>_v` of the module's definitions: the prelude's. -/
theorem den_enabled {U : Type} (M : Model U) (c : Consts U) (a v : Expr) :
    M.den (S M c) (.op "ENABLED" [.op "<<A>>_" [a, v]]) =
      M.prim "ENABLED" [M.prim "<<A>>_" [M.den (S M c) a, M.den (S M c) v]] := by
  rw [den_prim1 (S_none M c _ (by decide +kernel)), den_prim2 (S_none M c _ (by decide +kernel))]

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

/-- `a => a`, of a context `hs`. -/
theorem self_imp {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (a : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true) : Valid M c (closeE hs (.op "=>" [a, a])) :=
  fun _ _ => closeE_imp_self (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _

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

/-- Modus ponens, of a context `hs`. -/
theorem mp {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (a g : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true)
    (h1 : Valid M c (closeE hs (.op "=>" [a, g]))) (h2 : Valid M c (closeE hs a)) : Valid M c (closeE hs g) :=
  fun s t => closeE_mp (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _ (h1 s t) (h2 s t)

/-- `P => Q` gives `P ~> Q`. -/
theorem imp_lt {U : Type} (M : Model U) (c : Consts U) {p q : Expr}
    (h : Valid M c (.op "=>" [p, q])) (b : _root_.Nat → _root_.String → U) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  fun k hk => ⟨k, Nat.le_refl _, by
    have h := h (b k) (b (k + 1))
    rw [den_prim2 (S_none M c "=>" (by decide +kernel))] at h
    exact holds_imp.1 h hk⟩

/-- `P \\/ Q` of the module's definitions: the prelude's. -/
theorem or_lt {U : Type} (M : Model U) (c : Consts U) {p q : Expr}
    (hs : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains "\\/" = false) (b : _root_.Nat → _root_.String → U) (k : _root_.Nat)
    (h : M.holds (M.den (S M c) (.op "\\/" [p, q]) (stepAt b k))) :
    M.holds (M.den (S M c) p (stepAt b k)) ∨ M.holds (M.den (S M c) q (stepAt b k)) := by
  rw [den_prim2 (S_none M c _ hs)] at h
  exact holds_disj.1 h

theorem const_N {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "N" = some (.exp fun _ => c.val "N") :=
  constsScope_const (by decide +kernel) (by decide +kernel)

theorem const_maxClock {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "maxClock" = some (.exp fun _ => c.val "maxClock") :=
  constsScope_const (by decide +kernel) (by decide +kernel)

/-- \in -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\in" = none := S_none M c _ (by decide +kernel)

/-- Nat -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Nat" = none := S_none M c _ (by decide +kernel)

/-- .. -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup ".." = none := S_none M c _ (by decide +kernel)

/-- \ -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\" = none := S_none M c _ (by decide +kernel)

/-- {} -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "{}" = none := S_none M c _ (by decide +kernel)

/-- \cup -/
theorem none_6 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\cup" = none := S_none M c _ (by decide +kernel)

/-- /\ -/
theorem none_7 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "/\\" = none := S_none M c _ (by decide +kernel)

/-- clock -/
theorem none_8 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "clock" = none := S_none M c _ (by decide +kernel)

/-- -> -/
theorem none_9 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "->" = none := S_none M c _ (by decide +kernel)

/-- req -/
theorem none_10 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "req" = none := S_none M c _ (by decide +kernel)

/-- ack -/
theorem none_11 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "ack" = none := S_none M c _ (by decide +kernel)

/-- SUBSET -/
theorem none_12 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "SUBSET" = none := S_none M c _ (by decide +kernel)

/-- network -/
theorem none_13 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "network" = none := S_none M c _ (by decide +kernel)

/-- Seq -/
theorem none_14 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Seq" = none := S_none M c _ (by decide +kernel)

/-- crit -/
theorem none_15 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "crit" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_16 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- <<>> -/
theorem none_17 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<<>>" = none := S_none M c _ (by decide +kernel)

/-- \/ -/
theorem none_18 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\/" = none := S_none M c _ (by decide +kernel)

/-- app -/
theorem none_19 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "app" = none := S_none M c _ (by decide +kernel)

/-- < -/
theorem none_20 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<" = none := S_none M c _ (by decide +kernel)

/-- IF -/
theorem none_21 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "IF" = none := S_none M c _ (by decide +kernel)

/-- ' -/
theorem none_22 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "'" = none := S_none M c _ (by decide +kernel)

/-- UNCHANGED -/
theorem none_23 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "UNCHANGED" = none := S_none M c _ (by decide +kernel)

/-- # -/
theorem none_24 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "#" = none := S_none M c _ (by decide +kernel)

/-- > -/
theorem none_25 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup ">" = none := S_none M c _ (by decide +kernel)

/-- + -/
theorem none_26 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "+" = none := S_none M c _ (by decide +kernel)

/-- @ -/
theorem none_27 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "@" = none := S_none M c _ (by decide +kernel)

/-- [] -/
theorem none_28 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[]" = none := S_none M c _ (by decide +kernel)

/-- [A]_ -/
theorem none_29 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "[A]_" = none := S_none M c _ (by decide +kernel)

/-- <= -/
theorem none_30 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<=" = none := S_none M c _ (by decide +kernel)

/-- Len -/
theorem none_31 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Len" = none := S_none M c _ (by decide +kernel)

/-- $self -/
theorem none_32 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "$self" = none := S_none M c _ (by decide +kernel)

/-- DOMAIN -/
theorem none_33 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "DOMAIN" = none := S_none M c _ (by decide +kernel)

/-- \subseteq -/
theorem none_34 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\subseteq" = none := S_none M c _ (by decide +kernel)

/-- \cap -/
theorem none_35 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\cap" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_36 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- $any -/
theorem none_37 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "$any" = none := S_none M c _ (by decide +kernel)

/-- UNION -/
theorem none_38 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "UNION" = none := S_none M c _ (by decide +kernel)

/-- <=> -/
theorem none_39 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "<=>" = none := S_none M c _ (by decide +kernel)

/-- \notin -/
theorem none_40 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\notin" = none := S_none M c _ (by decide +kernel)

/-- ~ -/
theorem none_41 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "~" = none := S_none M c _ (by decide +kernel)

/-- - -/
theorem none_42 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "-" = none := S_none M c _ (by decide +kernel)

/-- CommInv!2!3!() -/
theorem none_43 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "CommInv!2!3!()" = none := S_none M c _ (by decide +kernel)

theorem pre_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Append" = some (.op (M.preFun "Append")) :=
  lookup_prelude_op (k := 2) (by decide) (by decide +kernel)
    (by simp [κ, Model.constsScope, cnames, onames, Function.comp_def])

theorem pre_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Head" = some (.op (M.preFun "Head")) :=
  lookup_prelude_op (k := 1) (by decide) (by decide +kernel)
    (by simp [κ, Model.constsScope, cnames, onames, Function.comp_def])

theorem pre_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Tail" = some (.op (M.preFun "Tail")) :=
  lookup_prelude_op (k := 1) (by decide) (by decide +kernel)
    (by simp [κ, Model.constsScope, cnames, onames, Function.comp_def])

theorem pre_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "\\o" = some (.op (M.preFun "\\o")) :=
  lookup_prelude_op (k := 2) (by decide) (by decide +kernel)
    (by simp [κ, Model.constsScope, cnames, onames, Function.comp_def])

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

/-- <1>1. Init => TypeOK -/
def claim_TypeCorrect_11 : Expr :=
  .op "=>" [.name "Init", .name "TypeOK"]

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
