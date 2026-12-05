--------------------------- MODULE LeanChecks ---------------------------
EXTENDS AutoQ
\* Check intermediate DQR bounds separately from completed-read safety.
ConfigPosition(l) == Max({0} \cup {j \in 1..Len(l) : l[j].kind="config"})
Frozen == s.phase \in {"wait","done"}
Guarded == Frozen /\ Matches(s.cfg)
ConfigNotOld == Guarded => s.cfg.pos >= ConfigPosition(s.startPrefix)
RinseConfirmsConfiguration == Frozen /\ Matches(RinseTarget) =>
  /\ Matches(s.cfg) /\ s.cfg.pos <= RinseTarget.pos
RinseBound == Frozen /\ Matches(RinseTarget) => RinseTarget.pos >= s.start
TagsOrdered(l) == \A i \in 2..Len(l) : l[i-1].bal <= l[i].bal
Qualifies(n) ==
  LET b == Max({s.replies[p].round : p \in s.seen})
      snap == s.replies[n]
  IN /\ snap.isLeader /\ snap.round=b /\ snap.cb=b
     /\ snap.ci>=s.cfg.pos
LeaderBound == Guarded => \A n \in s.seen : Qualifies(n) => s.replies[n].ci>=s.start
\* The matching configuration tag identifies the chosen payload.
ConfigGuardSound == Matches(s.cfg) =>
  IF s.cfg.pos=0 THEN s.cfg.r=InitialRead
  ELSE /\ s.chosen[s.cfg.pos].kind="config"
       /\ s.chosen[s.cfg.pos].r=s.cfg.r
CurrentFrontier == s.commitRound=s.round => s.known=s.commit
LeanAgreement == /\ ConfigNotOld /\ RinseConfirmsConfiguration /\ RinseBound /\ LeaderBound
                 /\ ConfigGuardSound /\ CurrentFrontier
                 /\ TagsOrdered(s.log) /\ \A n \in Nodes : TagsOrdered(s.logs[n])
=============================================================================
