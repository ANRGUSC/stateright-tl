-------------------------- MODULE Heartbeat --------------------------
EXTENDS Naturals
CONSTANTS Partitions, Timeout
VARIABLES up, missed, phase
vars == <<up, missed, phase>>
Init == up = TRUE /\ missed = 0 /\ phase = FALSE
Empty == missed' = IF missed < 2 THEN missed + 1 ELSE 2
Tick == /\ phase' = ~phase
        /\ \/ up' = TRUE /\ missed' = 0
           \/ up' = TRUE /\ (~up \/ missed = 0) /\ Empty
           \/ Partitions /\ up' = FALSE /\ Empty
Spec == Init /\ [][Tick]_vars /\ WF_vars(Tick)
Agree == missed < Timeout
Recovery == (Partitions => <>[]up) => []<>Agree
Lasting == (Partitions => <>[]up) => <>[]Agree
=====================================================================
