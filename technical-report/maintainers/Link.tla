---- MODULE Link ----
VARIABLE phase
Init == phase = "up"
Toggle == \/ /\ phase = "up"   /\ phase' = "down"
          \/ /\ phase = "down" /\ phase' = "up"
Deliver == phase = "up" /\ phase' = "done"
Submit == phase = "done" /\ phase' = "up"
Next == Toggle \/ Deliver \/ Submit
Base == Init /\ [][Next]_phase /\ WF_phase(Toggle)
Weak == Base /\ WF_phase(Deliver)
Strong == Base /\ SF_phase(Deliver)
Recurring == Strong /\ WF_phase(Submit)
Response == (phase # "done") ~> (phase = "done")
Repeat == []<><<Deliver>>_phase
====
