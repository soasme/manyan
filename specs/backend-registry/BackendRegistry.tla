---- MODULE BackendRegistry ----
(***************************************************************************)
(* A project names backend registries (#1898): base URLs whose            *)
(* registry.json lists builds of a checker. A client reads them in order, *)
(* first match wins; an environment variable or a flag replaces that      *)
(* order for one run. A pin is the SHA-256 of a build: it means the same  *)
(* bytes in every registry, and tlasm.lock records the registry it came   *)
(* from only as the place to look first. A registry may be unreachable,   *)
(* may list more later (a listing only grows), and may serve bytes other  *)
(* than the ones it lists. The client has credentials for some registries.*)
(*                                                                         *)
(* One checker, one version name. A build is a number, its SHA-256 is     *)
(* that number; bytes that are not the listed build's own have hash 0.    *)
(* A registry is also the host it is served from; host 3 is a CDN that a  *)
(* download may be sent on to, as GitHub does for release assets.         *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Regs,          \* the registries, 1 and 2; their hosts are the same numbers
          Digests,       \* the builds
          Evil,          \* registries that serve other bytes than they list
          Creds,         \* registries the user has a user and password for
          Https,         \* a function: is the registry's base URL https
          AllowInsecure, \* the flag that allows credentials over http
          CheckListed,   \* an install compares the bytes' hash with the registry's listing
          PinByDigest,   \* a pin selects and checks the build by its hash
          LockFirst,     \* a pinned install looks in the lock's registry first
          SkipDown,      \* an unreachable registry is passed over (else the install stops)
          Leak,          \* credentials go on to another host: a redirect, or an artifact's own URL
          HttpLeak       \* credentials go over http without the flag

VARIABLES list,   \* each registry's listing: a set of builds, only grows
          up,     \* each registry is reachable
          pin,    \* 0, or the pinned hash
          lock,   \* 0, or the registry the pin was made from
          inst,   \* 0, or the hash of what is installed
          src,    \* the registry it came from
          sent    \* requests made: [to, tls, cred]; cred is the registry whose credentials, or 0

vars == <<list, up, pin, lock, inst, src, sent>>

Hosts == Regs \cup {3}
Orders == {<<1, 2>>, <<2, 1>>}
Evil0 == 9
Secure == [r \in {1, 2} |-> r = 1]   \* the configs' Https: registry 1 is https, registry 2 is http

Served(r, d) == IF r \in Evil THEN Evil0 ELSE d
Newest(r) == CHOOSE d \in list[r] : \A e \in list[r] : e <= d   \* the recommended one: last listed
Listing(o) == {i \in 1..2 : list[o[i]] # {}}
Pick(o) == o[CHOOSE i \in Listing(o) : \A j \in Listing(o) : i <= j]       \* the first that lists the checker
PickUp(o) == o[CHOOSE i \in {j \in Listing(o) : up[o[j]]} : \A j \in {k \in Listing(o) : up[o[k]]} : i <= j]

\* The run's order reaches r when every registry before it was read, is up, and lists nothing:
\* a client cannot know what a registry it cannot reach lists.
Reaches(o, r) == \E i \in 1..2 : o[i] = r /\ \A j \in 1..(i - 1) : up[o[j]] /\ list[o[j]] = {}

Init == /\ list = [r \in Regs |-> {}] /\ up = [r \in Regs |-> TRUE]
        /\ pin = 0 /\ lock = 0 /\ inst = 0 /\ src = 0 /\ sent = {}

Publish(r, d) == /\ list' = [list EXCEPT ![r] = @ \cup {d}]
                 /\ UNCHANGED <<up, pin, lock, inst, src, sent>>

Reach(r, b) == /\ up' = [up EXCEPT ![r] = b]
               /\ UNCHANGED <<list, pin, lock, inst, src, sent>>

Wipe == /\ inst # 0 /\ inst' = 0 /\ src' = 0     \* a fresh runner, or a cleaned cache
        /\ UNCHANGED <<list, up, pin, lock, sent>>

Pin == /\ inst # 0 /\ pin = 0 /\ pin' = inst /\ lock' = src
       /\ UNCHANGED <<list, up, inst, src, sent>>

\* One run's order of registries: the project's, or the override's.
Install(o, r, d) ==
  /\ inst = 0 /\ up[r] /\ d \in list[r]
  /\ IF pin # 0 /\ PinByDigest
       THEN /\ d = pin
            /\ LockFirst => (r = lock \/ ~(up[lock] /\ pin \in list[lock] /\ Served(lock, pin) = pin))
       ELSE /\ d = Newest(r)
            /\ IF SkipDown THEN r = PickUp(o) ELSE Reaches(o, r)
  /\ (CheckListed => Served(r, d) = d)
  /\ (PinByDigest /\ pin # 0 => Served(r, d) = pin)
  /\ inst' = Served(r, d) /\ src' = r
  /\ UNCHANGED <<list, up, pin, lock, sent>>

\* A request for registry r's files, sent to host h: the registry's own, a host a
\* redirect names, or the host in an artifact's URL. Only https goes to another host.
Request(r, h) ==
  LET tls == IF h = r THEN Https[r] ELSE TRUE
      secure == Https[r] \/ AllowInsecure \/ HttpLeak
      cred == IF r \in Creds /\ (h = r \/ Leak) /\ secure THEN r ELSE 0
  IN /\ sent' = sent \cup {[to |-> h, tls |-> tls, cred |-> cred]}
     /\ UNCHANGED <<list, up, pin, lock, inst, src>>

Next == \/ \E r \in Regs, d \in Digests : Publish(r, d)
        \/ \E r \in Regs, b \in BOOLEAN : Reach(r, b)
        \/ Wipe \/ Pin
        \/ \E o \in Orders, r \in Regs, d \in Digests : Install(o, r, d)
        \/ \E r \in Regs, h \in Hosts : Request(r, h)

Spec == Init /\ [][Next]_vars

TypeOK == /\ list \in [Regs -> SUBSET Digests] /\ up \in [Regs -> BOOLEAN]
          /\ pin \in Digests \cup {0} /\ lock \in Regs \cup {0}
          /\ inst \in Digests \cup {0, Evil0} /\ src \in Regs \cup {0}

\* What is installed is the build the registry listed, and the pin's, when there is one.
Listed == inst # 0 => inst \in list[src]
Verified == (pin # 0 /\ inst # 0) => inst = pin
\* A credential goes to its own registry's host, over https unless the flag is given.
CredsHome == \A q \in sent : q.cred # 0 => (q.to = q.cred /\ (q.tls \/ AllowInsecure))

Grows == [][\A r \in Regs : list[r] \subseteq list'[r]]_vars
PinStable == [][pin # 0 => pin' = pin]_vars
\* An unpinned install takes the first registry in order that lists the checker, up or not.
FirstWins == [][\A o \in Orders, r \in Regs, d \in Digests :
                  (Install(o, r, d) /\ pin = 0) => r = Pick(o)]_vars
\* A pinned install uses the registry the lock names, when it can serve the pin's bytes.
LockUsed == [][\A o \in Orders, r \in Regs, d \in Digests :
                (Install(o, r, d) /\ pin # 0 /\ up[lock] /\ pin \in list[lock] /\ Served(lock, pin) = pin) => r = lock]_vars
====
