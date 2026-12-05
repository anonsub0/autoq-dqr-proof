---- MODULE CrossConfigInterleavings ----
EXTENDS LeanChecks
VARIABLE stage
InitCheck == Init /\ stage=0
NextCheck ==
  \/ /\ stage=0 /\ Propose("config",2) /\ stage'=1
  \/ /\ stage=1 /\ Propose("write",3) /\ stage'=2
  \/ /\ stage>=1 /\ UNCHANGED stage
     /\ \/ \E n \in Nodes : Accept(n) \/ Crash(n) \/ Restart(n)
        \/ /\ stage=2
           /\ \/ \E i \in 1..MaxSlots : Learn(i)
              \/ \E n \in Nodes : Begin(n) \/ Reply(n) \/ LeaderRead(n)
              \/ /\ Pending
                 /\ \E n \in Nodes \ {s.leader}, c \in {s.chosen} \cup {s.logs[p] : p \in Nodes} :
                        Recover(n,c)
              \/ Freeze \/ Rinse \/ Abort
TransitionWidthOK == Len(s.log)=2 => s.log[2].width=2
NoPrematureReturn ==
  (s.phase="wait" /\ ~Matches(s.cfg)) =>
    ~(ENABLED Rinse) /\ \A n \in Nodes : ~(ENABLED LeaderRead(n))
SpecCheck == InitCheck /\ [][NextCheck]_<<s,stage>>
====
