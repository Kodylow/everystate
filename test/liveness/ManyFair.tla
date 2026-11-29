---- MODULE ManyFair ----
EXTENDS Naturals
CONSTANT K
VARIABLE x
vars == <<x>>
Init == x = 0
Step(i) == x = 0 /\ x' = 1
Next == \E i \in 1..K : Step(i)
Spec == Init /\ [][Next]_vars
Fairness == \A i \in 1..K : ([]<>~(x = 0) \/ []<><<Step(i)>>_vars)
Done == Fairness => <>(x = 1)
====
