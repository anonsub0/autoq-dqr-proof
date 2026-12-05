---- MODULE PlainFailoverInterleavings ----
EXTENDS LeanChecks
VARIABLE started
InitCheck == Init /\ started=FALSE
NextCheck ==
  \/ /\ ~started /\ Propose("write",InitialRead) /\ started'=TRUE
  \/ /\ started /\ UNCHANGED started
     /\ \/ \E n \in Nodes : Accept(n) \/ Crash(n) \/ Restart(n)
        \/ \E i \in 1..MaxSlots : Learn(i)
        \/ /\ s.commit>=1
           /\ \E n \in Nodes \ {s.leader}, c \in {s.chosen} \cup {s.logs[p] : p \in Nodes} :
                   Recover(n,c)
        \/ /\ s.round>1
           /\ \E n \in Nodes : Begin(n) \/ Reply(n) \/ LeaderRead(n)
        \/ Freeze \/ Rinse \/ Abort
SpecCheck == InitCheck /\ [][NextCheck]_<<s,started>>
====
