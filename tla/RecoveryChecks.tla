--------------------------- MODULE RecoveryChecks ---------------------------
EXTENDS AutoQ
CONSTANT WasCommitted
VARIABLE step
A == CHOOSE n \in Nodes : TRUE
B == CHOOSE n \in Nodes \ {A} : TRUE
C == CHOOSE n \in Nodes \ {A,B} : TRUE
At(i,action) == step=i /\ action /\ step'=step+1
T(b) == [pos |-> 1, bal |-> b]
ScenarioInit == Init /\ step=0
ScenarioNext ==
  \/ At(0,Propose("config",1))
  \/ At(1,Accept(A))
  \/ At(2,Accept(B))                 \* value chosen in ballot 1
  \/ At(3,IF WasCommitted THEN Learn(1) ELSE UNCHANGED s)
  \/ At(4,Begin(A))
  \/ At(5,Reply(A))                  \* read first observes tag (1,1)
  \/ At(6,Recover(B,s.chosen))
  \/ At(7,Accept(B))                 \* ballot 2 accepts the ballot 1 entry
  \/ At(8,Reply(B))
  \/ At(9,Freeze)
  \/ At(10,Accept(C))
  \/ At(11,Accept(A))
  \/ At(12,Learn(1))                \* the original tag is now committed
  \/ At(13,Rinse)
  \/ At(14,Propose("config",2))
  \/ At(15,Accept(B))               \* failed successor: only one of 3 votes
  \/ At(16,Recover(C,s.chosen))     \* drop the successor, preserve the tag
  \/ At(17,Accept(C))
  \/ At(18,Accept(A))
  \/ At(19,Accept(B))
  \/ At(20,Learn(1))                \* same value, third ballot
  \/ At(21,Propose("write",1))
  \/ At(22,Accept(C))               \* ordinary tail still unchosen
  \/ At(23,Begin(C))
  \/ At(24,Reply(C))
  \/ At(25,Freeze)
  \/ At(26,LeaderRead(C))           \* current-round prefix skips the tail
RecoveryAgreement ==
  /\ (step=8 => /\ s.round=2 /\ s.accRound[B]=2
                 /\ Tag(s.logs[B],1)=T(1)
                 /\ Matches(T(1))=WasCommitted /\ ~Matches(T(2)))
  /\ (step=10 => /\ s.cfg.bal=1 /\ RinseTarget=T(1)
                  /\ (ENABLED Rinse)=WasCommitted)
  /\ (step=14 => /\ s.phase="done" /\ s.returned=1
                  /\ s.commitRound=2 /\ Matches(T(1)) /\ ~Matches(T(2)))
  /\ (step=18 => /\ s.round=3 /\ Tag(s.logs[C],1)=T(1)
                  /\ Matches(T(1)) /\ ~Matches(T(3))
                  /\ s.abandoned /\ Len(s.log)=1)
  /\ (step=27 => /\ s.phase="done" /\ s.returned=1 /\ RinseTarget.pos=2
                  /\ s.commitRound=3 /\ Matches(T(1)) /\ ~Matches(RinseTarget)
                  /\ Len(s.chosen)=1)
\* Harness check only: prevent a positive regression from passing merely
\* because its schedule gets stuck before the assertions at later steps.
ProgressPossible == step<27 => ENABLED ScenarioNext
ScenarioSpec == ScenarioInit /\ [][ScenarioNext]_<<s,step>>
=============================================================================
