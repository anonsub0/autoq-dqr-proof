------------------------ MODULE RoundFirstChecks ------------------------
EXTENDS AutoQ
VARIABLE step
A == CHOOSE n \in Nodes : TRUE
B == CHOOSE n \in Nodes \ {A} : TRUE
C == CHOOSE n \in Nodes \ {A,B} : TRUE
At(i,action) == step=i /\ action /\ step'=step+1
ScenarioInit == Init /\ step=0

ScenarioNext ==
  \/ At(0,Propose("config",2))
  \/ At(1,Accept(A))
  \/ At(2,Learn(1))
  \/ At(3,Propose("write",2))
  \/ At(4,Accept(A))
  \/ At(5,Accept(B))
  \/ At(6,Learn(2))
  \/ At(7,Recover(C,s.chosen))
  \/ At(8,Accept(A))
  \/ At(9,Accept(C))
  \/ At(10,Learn(2))
  \/ At(11,Begin(A))
  \/ At(12,Reply(A))
  \/ At(13,Reply(B))
  \/ At(14,Freeze)
  \/ At(15,Rinse)
  \/ At(16,Propose("write",2))
  \/ At(17,Propose("write",2))
  \/ At(18,Accept(A))             \* only one vote for the longer tail
  \/ At(19,Recover(B,s.chosen))
  \/ At(20,Propose("write",2))    \* replace slot 3 in ballot 3
  \/ At(21,Accept(B))
  \/ At(22,Accept(C))
  \/ At(23,Learn(3))
  \/ At(24,Begin(A))
  \/ At(25,Reply(A))              \* old, longer tail
  \/ At(26,Reply(C))              \* newer, shorter committed prefix
  \/ At(27,Freeze)
  \/ At(28,Rinse)

RoundFirstAgreement ==
  /\ (step=15 => /\ s.cfg.bal=1 /\ s.commitRound=2
                 /\ RinseTarget=[pos |-> 2, bal |-> 1]
                 /\ s.replies[A].tag=[pos |-> 2, bal |-> 1]
                 /\ s.replies[A].round=2 /\ ~s.replies[A].isLeader
                 /\ ~s.replies[B].isLeader /\ s.start=2)
  /\ (step=16 => s.phase="done" /\ s.returned=2)
  /\ (step=28 => /\ s.replies[A].tag=[pos |-> 4, bal |-> 2]
                 /\ s.replies[C].tag=[pos |-> 3, bal |-> 3]
                 /\ ~s.replies[A].isLeader /\ ~s.replies[C].isLeader
                 /\ RinseTarget=[pos |-> 3, bal |-> 3]
                 /\ s.start=3 /\ s.commit=3)
  /\ (step=29 => s.phase="done" /\ s.returned=3)
ProgressPossible == step<29 => ENABLED ScenarioNext
ScenarioSpec == ScenarioInit /\ [][ScenarioNext]_<<s,step>>
=============================================================================
