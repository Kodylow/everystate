---- MODULE Issue15 ----
EXTENDS Naturals, Sequences
VARIABLES ok, st, cp, queue, seq, busy, mark, note, hist, pick, bad

Mode == "m"
Phase == "live"
Slots == 1..2
vars == <<st, cp, queue, seq, busy, mark, note, hist, pick, bad>>

Init ==
    /\ ok = TRUE
    /\ st = <<"none", "none">>
    /\ cp = <<"none", "none">>
    /\ note = "none"
    /\ pick = <<"no", "no">>
    /\ busy = FALSE
    /\ queue = <<>>
    /\ hist = {}
    /\ bad = {}
    /\ seq = 0
    /\ mark = 0

Say(l) ==
    /\ Mode = "m" /\ Phase = "live"
    /\ st[l] = "none"
    /\ st' = [st EXCEPT ![l] = "done"]
    /\ hist' = hist \cup {l}
    /\ seq' = seq + 1
    /\ queue' = Append(queue, [l |-> l, s |-> seq + 1])
    /\ UNCHANGED <<cp, busy, mark, note, pick, bad>>

Repeat ==
    /\ note' = "kept"
    /\ UNCHANGED <<st, cp, queue, seq, busy, mark, hist, pick, bad>>

Deliver ==
    /\ queue # <<>> /\ ~busy
    /\ cp' = [cp EXCEPT ![Head(queue).l] = IF Head(queue).s > mark THEN "shown" ELSE cp[Head(queue).l]]
    /\ mark' = IF Head(queue).s > mark THEN Head(queue).s ELSE mark
    /\ bad' = IF Head(queue).s > mark /\ cp[Head(queue).l] = "gone" THEN bad \cup {"f1"} ELSE bad
    /\ busy' = TRUE
    /\ UNCHANGED <<st, queue, seq, note, hist, pick>>

Forget ==
    /\ \E l \in Slots : cp' = [cp EXCEPT ![l] = "gone"]
    /\ UNCHANGED <<st, queue, seq, busy, mark, note, hist, pick, bad>>

\* The picks allowed now: anything for a slot in hist, only "no" for the others.
Options == {o \in [Slots -> {"no", "q", "p"}] : \A l \in Slots : o[l] = "no" \/ l \in hist}

\* ok' repeats the filter of Options on the element just chosen from Options, so it can never be FALSE.
Start ==
    /\ \E o \in Options :
        /\ pick' = o
        /\ ok' = (\A l \in Slots : o[l] = "no" \/ l \in hist)
    /\ UNCHANGED <<st, cp, queue, seq, busy, mark, note, hist, bad>>

Next ==
    /\ TRUE
    /\ \/ (\E l \in Slots : Say(l)) /\ UNCHANGED ok
       \/ Repeat /\ UNCHANGED ok
       \/ Deliver /\ UNCHANGED ok
       \/ Forget /\ UNCHANGED ok
       \/ Start

Spec == Init /\ [][Next]_<<vars, ok>>
Sound == ok
====
