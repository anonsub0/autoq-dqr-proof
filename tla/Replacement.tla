--------------------------- MODULE Replacement ---------------------------
EXTENDS AutoQ
\* A focused regression schedule. The general AutoQ model is not constrained
\* by this schedule. With exact guards the final rinse must remain disabled.
VARIABLE step
A == CHOOSE n \in Nodes : TRUE
B == CHOOSE n \in Nodes \ {A} : TRUE
C == CHOOSE n \in Nodes \ {A,B} : TRUE
At(i,action) == step=i /\ action /\ step'=step+1
ScenarioInit == Init /\ step=0
ScenarioNext ==
  \/ At(0,Propose("config",1))
  \/ At(1,Accept(A))                 \* not chosen: only one of two votes
  \/ At(2,Recover(B,<<>>))           \* abandon that configuration
  \/ At(3,Propose("config",3))       \* reuse its position in ballot 2
  \/ At(4,Accept(B))
  \/ At(5,Accept(C))
  \/ At(6,Learn(1))
  \/ At(7,Propose("write",3))
  \/ At(8,Accept(C))
  \/ At(9,Learn(2))
  \/ At(10,Begin(A))                 \* A still caches failed r=1
  \/ At(11,Reply(A))
  \/ At(12,Freeze)
  \/ At(13,Rinse)                    \* forbidden by the exact-entry guard
ReplacementAgreement ==
  /\ (step<13 => ENABLED ScenarioNext)
  /\ (step=13 => ~Matches(s.cfg) /\ ~ENABLED Rinse)
ScenarioSpec == ScenarioInit /\ [][ScenarioNext]_<<s,step>>
=============================================================================
