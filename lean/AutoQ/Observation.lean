import AutoQ.Safety

/-! Unobserved reply slots are arbitrary placeholders. Replacing them preserves
    all proof interfaces; no metadata is required from a replica that did not
    contribute a response. This regression check guards the audit's weakening. -/
namespace AutoQ
open Classical

noncomputable def Query.replaceUnobserved (q : Query) (other : Nat → Reply) : Query :=
  { q with reply := fun a => if q.responders a then q.reply a else other a }

theorem observed_reply_unchanged (q : Query) (other : Nat → Reply) {a : Nat}
    (ha : q.responders a) : (q.replaceUnobserved other).reply a = q.reply a := by
  simp only [Query.replaceUnobserved, if_pos ha]

theorem target_ignores_unobserved (q : Query) (other : Nat → Reply) (N : Nat) :
    collectTarget (q.replaceUnobserved other) N = collectTarget q N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [collectTarget, ih]
    by_cases hn : q.responders n
    · have hsame : (q.replaceUnobserved other).rinseReply n = q.rinseReply n := by
        simp [Query.rinseReply, Query.replaceUnobserved, hn]
      rw [hsame, observed_reply_unchanged q other hn]
    · simp [Query.rinseReply, Query.replaceUnobserved, hn]

def WriteEvidence.replaceUnobserved {N : Nat} {c : Config} {q : Query} {entry : Tag} {d : Nat}
    (w : WriteEvidence N c q entry d) (other : Nat → Reply) :
    WriteEvidence N c (q.replaceUnobserved other) entry d where
  voters := w.voters
  width := w.width
  rule := w.rule
  size := w.size
  represented := by
    intro a ha hv hq
    rw [observed_reply_unchanged q other hq]
    exact w.represented a ha hv hq
  configuration := by
    intro a ha hv hq
    rw [observed_reply_unchanged q other hq]
    exact w.configuration a ha hv hq
  promise := by
    intro a ha hv hq
    rw [observed_reply_unchanged q other hq]
    exact w.promise a ha hv hq

def PaxosRecovery.replaceUnobserved {q : Query} (p : PaxosRecovery q)
    (other : Nat → Reply) : PaxosRecovery (q.replaceUnobserved other) where
  committedBefore := p.committedBefore
  recoveredEnd := p.recoveredEnd
  recovered := p.recovered
  committedInRound := p.committedInRound
  acknowledgedPrefix := p.acknowledgedPrefix
  frontier_sound := by
    intro a hq
    rw [observed_reply_unchanged q other hq]
    exact p.frontier_sound a hq
  learned_from_ack := p.learned_from_ack
  prefix_ack := p.prefix_ack

def Paxos.replaceUnobserved {q : Query} (p : Paxos q) (other : Nat → Reply) :
    Paxos (q.replaceUnobserved other) where
  toPaxosRecovery := p.toPaxosRecovery.replaceUnobserved other
  same_round_knowledge := by
    intro a b i hq ho hp hc
    have ho' : (q.reply a).ownerBallot = some b := by
      simpa only [observed_reply_unchanged q other hq] using ho
    have hp' : (q.reply a).promised = b := by
      simpa only [observed_reply_unchanged q other hq] using hp
    rw [observed_reply_unchanged q other hq]
    exact p.same_round_knowledge a b i hq ho' hp' hc

def ReadEvidence.replaceUnobserved {N : Nat} {h : ConfigHistory N} {q : Query}
    {p : Paxos q} (e : ReadEvidence h q p) (other : Nat → Reply) :
    ReadEvidence h (q.replaceUnobserved other) (p.replaceUnobserved other) where
  startIndex := e.startIndex
  startConfig := e.startConfig
  startProposalRound := e.startProposalRound
  startCommitRound := e.startCommitRound
  start_valid := e.start_valid
  start_tag := e.start_tag
  start_committed := e.start_committed
  latest_at_start := e.latest_at_start
  installVoters := e.installVoters
  install_size := e.install_size
  discovery := by
    intro k hk a ha hv hq
    rw [observed_reply_unchanged q other hq]
    exact e.discovery k hk a ha hv hq
  write := fun hx => (e.write hx).replaceUnobserved other

end AutoQ
