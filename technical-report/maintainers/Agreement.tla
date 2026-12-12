---- MODULE Agreement ----
CONSTANT Relapse
VARIABLE s
Init == s = 0
Repair == s = 0 /\ s' = 1
Next == Repair \/ (s = 1 /\ (s' = 2 \/ (Relapse /\ s' = 0)))
\* Match the Rust forced repair at 0 up to finite repetitions of 0.
\* At 1 and 2 TLA+ stuttering matches the explicit Rust self-loops.
Spec == Init /\ [][Next]_s /\ WF_s(Repair)
Recur == []<>(s # 0)
Stable == <>[](s # 0)
====
