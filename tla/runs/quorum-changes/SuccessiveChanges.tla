---- MODULE SuccessiveChanges ----
EXTENDS LeanChecks
VARIABLE started
OtherRead == InitialRead-1
NextRead == IF Active=InitialRead THEN OtherRead ELSE InitialRead
InitCheck == Init /\ started=FALSE
NextCheck ==
  \/ /\ ~started
     /\ Propose("config", NextRead)
     /\ UNCHANGED started
  \/ /\ ~started /\ s.commit=MaxSlots
     /\ \E n \in Nodes : Len(s.logs[n])=0 /\ Begin(n)
     /\ started'=TRUE
  \/ /\ UNCHANGED started
     /\ \/ \E n \in Nodes : Accept(n) \/ Crash(n) \/ Restart(n)
        \/ \E i \in 1..MaxSlots : Learn(i)
        \/ /\ started
           /\ \/ /\ Cardinality(s.seen)<s.cfg.r
                 /\ \E n \in Nodes : Reply(n)
              \/ Freeze \/ Rinse
              \/ \E n \in Nodes : LeaderRead(n)
OriginalAtStart == (started /\ s.seen={}) => s.cfg.pos=0 /\ s.cfg.r=InitialRead
CorrectConfig == s.phase \in {"wait","done"} =>
  s.cfg.pos=MaxSlots /\ s.cfg.r=(IF MaxSlots % 2=0 THEN InitialRead ELSE OtherRead)
CorrectReturn == s.phase="done" => s.returned=MaxSlots
SpecCheck == InitCheck /\ [][NextCheck]_<<s,started>>
====
