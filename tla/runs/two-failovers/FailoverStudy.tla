---- MODULE FailoverStudy ----
EXTENDS LeanChecks
VARIABLES started, path
InitStudy == Init /\ started=FALSE /\ path="none"
OtherSteps ==
  \/ \E n \in Nodes : Accept(n) \/ Crash(n) \/ Restart(n)
  \/ Learn(1)
  \/ /\ s.phase \in {"query","wait"}
     /\ \E n \in Nodes \ {s.leader} :
          Recover(n,s.chosen)
  \/ /\ s.commit>=1 /\ s.round=1
     /\ \E n \in Nodes : Begin(n)
  \/ /\ s.phase="query" /\ Cardinality(s.seen)<s.cfg.r
     /\ \E n \in Nodes : Reply(n)
  \/ Freeze
RinseStep == /\ s.round=3 /\ Rinse /\ path'="rinse"
FastStep == /\ s.round=3 /\ (\E n \in Nodes : LeaderRead(n)) /\ path'="fast"
NextStudy ==
  \/ /\ ~started
     /\ Propose("write",InitialRead)
     /\ started'=TRUE /\ UNCHANGED path
  \/ /\ started /\ UNCHANGED started
     /\ \/ OtherSteps /\ UNCHANGED path
        \/ RinseStep
        \/ FastStep
SpecStudy == InitStudy /\ [][NextStudy]_<<s,started,path>>
ReturnedWrite == s.phase="done" => s.returned=1 /\ path \in {"rinse","fast"}
NeverRinse == path # "rinse"
NeverFast == path # "fast"
====
