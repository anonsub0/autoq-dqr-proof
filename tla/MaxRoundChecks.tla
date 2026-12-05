------------------------- MODULE MaxRoundChecks -------------------------
EXTENDS LeanChecks
CONSTANT CheckHighestRound
VARIABLE step
A == CHOOSE n \in Nodes : TRUE
B == CHOOSE n \in Nodes \ {A} : TRUE
C == CHOOSE n \in Nodes \ {A,B} : TRUE
At(i,action) == step=i /\ action /\ step'=step+1
\* Mutation: preserve ownership, current-frontier and configuration checks,
\* removing only the requirement to use the highest observed promised round.
LeaderWithoutMax(n) ==
  /\ s.phase="wait" /\ n \in s.seen /\ Matches(s.cfg)
  /\ LET snap == s.replies[n]
     IN /\ snap.isLeader /\ snap.cb=snap.round
        /\ snap.ci>=s.cfg.pos
        /\ s'=[s EXCEPT !.phase="done", !.returned=snap.ci]
ScenarioInit == Init /\ step=0
ScenarioNext ==
  \/ At(0,Propose("write",2))
  \/ At(1,Accept(A))
  \/ At(2,Accept(B))
  \/ At(3,Learn(1))
  \/ At(4,Recover(C,s.chosen))
  \/ At(5,Propose("write",2))
  \/ At(6,Accept(B))
  \/ At(7,Accept(C))
  \/ At(8,Learn(2))
  \/ At(9,Begin(A))
  \/ At(10,Reply(A))          \* old owner has not observed ballot 2
  \/ At(11,Reply(C))          \* query also observes the new owner
  \/ At(12,Freeze)
  \/ At(13,IF CheckHighestRound THEN LeaderRead(C) ELSE LeaderWithoutMax(A))
MaxRoundAgreement ==
  /\ (step=13 => /\ s.start=2 /\ s.replies[A].isLeader
                  /\ s.replies[A].round=1 /\ s.replies[A].cb=1
                  /\ s.replies[A].ci=1 /\ s.replies[C].round=2
                  /\ ~ENABLED LeaderRead(A) /\ ENABLED LeaderRead(C)
                  /\ ENABLED LeaderWithoutMax(A))
  /\ (step=14 => s.phase="done" /\ s.returned=2)
ProgressPossible == step<14 => ENABLED ScenarioNext
ScenarioSpec == ScenarioInit /\ [][ScenarioNext]_<<s,step>>
=============================================================================
