------------------------- MODULE HandoffChecks -------------------------
EXTENDS LeanChecks
VARIABLE step
A == CHOOSE n \in Nodes : TRUE
B == CHOOSE n \in Nodes \ {A} : TRUE
C == CHOOSE n \in Nodes \ {A,B} : TRUE
At(i,action) == step=i /\ action /\ step'=step+1
ScenarioInit == Init /\ step=0
ScenarioNext ==
  \/ At(0,Propose("write",1))
  \/ At(1,Accept(A))
  \/ At(2,Accept(B))
  \/ At(3,Accept(C))
  \/ At(4,Learn(1))
  \/ At(5,Propose("write",1))
  \/ At(6,Accept(A))
  \/ At(7,Accept(B))             \* caught up, but tail still lacks 3 votes
  \/ At(8,Begin(A))
  \/ At(9,Reply(A))              \* authorized owner snapshot BEFORE handoff
  \/ At(10,Handoff(B))
  \/ At(11,Freeze)
  \/ At(12,LeaderRead(A))        \* old snapshot remains usable
  \/ At(13,Begin(A))
  \/ At(14,Reply(A))             \* former owner cannot generate owner reply
  \/ At(15,Freeze)
  \/ At(16,Abort)
  \/ At(17,Begin(B))
  \/ At(18,Reply(B))             \* new owner inherited commit knowledge
  \/ At(19,Freeze)
  \/ At(20,LeaderRead(B))
HandoffAgreement ==
  /\ (step=11 => /\ s.leader=B /\ s.replies[A].isLeader
                  /\ s.known=1 /\ s.commitRound=1)
  /\ (step=13 => /\ s.phase="done" /\ s.returned=1
                  /\ RinseTarget.pos=2 /\ ~Matches(RinseTarget))
  /\ (step=16 => /\ ~s.replies[A].isLeader /\ ~ENABLED LeaderRead(A))
  /\ (step=21 => /\ s.phase="done" /\ s.returned=1
                  /\ RinseTarget.pos=2 /\ ~Matches(RinseTarget)
                  /\ Len(s.chosen)=1 /\ s.round=1)
ProgressPossible == step<21 => ENABLED ScenarioNext
ScenarioSpec == ScenarioInit /\ [][ScenarioNext]_<<s,step>>
=============================================================================
