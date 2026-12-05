--------------------------- MODULE PaperChecks ---------------------------
EXTENDS AutoQ
\* Regression against Algorithm DQR and the predecessor installation width.
\* At step 2 the paper permits commitment with one old-configuration vote.
\* At step 6 only the configuration tag, not a local ordinary tail, is kept.
VARIABLE step
A == CHOOSE n \in Nodes : TRUE
B == CHOOSE n \in Nodes \ {A} : TRUE
At(i,action) == step=i /\ action /\ step'=step+1
ScenarioInit == Init /\ step=0
ScenarioNext ==
  \/ At(0,Propose("config",1))
  \/ At(1,Accept(A))
  \/ At(2,Learn(1))
  \/ At(3,Propose("write",1))
  \/ At(4,Accept(A))
  \/ At(5,Begin(A))
  \/ At(6,Reply(B))
  \/ At(7,Freeze)
  \/ At(8,Rinse)
PaperAgreement ==
  /\ (step=2 => ENABLED Learn(1))
  /\ (step=6 => RinseCandidates={ConfigTag(s.cfg)})
  /\ (step=8 => /\ s.replies[B].cfg.pos=0
                /\ RinseCandidates={ConfigTag(s.cfg)})
  /\ (step=9 => s.returned=1 /\ s.phase="done")
ProgressPossible == step<9 => ENABLED ScenarioNext
ScenarioSpec == ScenarioInit /\ [][ScenarioNext]_<<s,step>>
=============================================================================
