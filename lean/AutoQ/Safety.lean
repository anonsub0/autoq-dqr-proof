import AutoQ.Model

/-! The DQR argument. All Paxos and fresh-reply assumptions are explicit parameters. -/
namespace AutoQ

variable {N : Nat} {h : ConfigHistory N} {q : Query} {paxos : Paxos q}

theorem terminal_not_old (e : ReadEvidence h q paxos)
    (enough : q.enough N) (terminal : q.terminal N) (guard : h.matches q.descriptor) :
    e.startConfig ≤ q.descriptor.version := by
  obtain ⟨k, hk, hc⟩ := (h.match_iff q.descriptor).mp guard
  have hrank : q.descriptor.version = k := by rw [hc]; exact h.versions k hk
  apply Nat.le_of_not_gt
  intro hold
  have hkn : k < e.startConfig := by omega
  have hq : (h.config k).read ≤ card N q.responders := by
    simpa only [Query.enough, hc] using enough
  obtain ⟨a, ha, hqa, hva⟩ := quorum_intersection hq (e.install_size k hkn)
    (h.valid k hk).overlap
  have hd := e.discovery k hkn a ha hva hqa
  have ht := terminal a ha hqa
  omega

theorem current_commit_witness (e : ReadEvidence h q paxos) (enough : q.enough N)
    (terminal : q.terminal N)
    (hc : q.descriptor = h.config e.startConfig)
    (hx : (h.config e.startConfig).install.index < e.startIndex) :
    ∃ a, a < N ∧ q.rinseReply a ∧ e.startTag ≤ (q.reply a).accepted ∧
      e.startCommitRound ≤ (q.reply a).promised := by
  let w := e.write hx
  have hq : (h.config e.startConfig).read ≤ card N q.responders := by
    simpa only [Query.enough, hc] using enough
  obtain ⟨a, ha, hqa, hva⟩ := quorum_intersection hq w.size
    (w.rule.overlap (h.valid e.startConfig e.start_valid))
  obtain ⟨log, hentry, htip, hidx⟩ := w.represented a ha hva hqa
  obtain ⟨hversion, htag⟩ := w.configuration a ha hva hqa
  rw [← hc] at hversion htag
  have hrinse : q.rinseReply a := ⟨hqa, htag (Nat.le_antisymm (terminal a ha hqa) hversion)⟩
  exact ⟨a, ha, hrinse, log.tag_le hentry htip hidx, w.promise a ha hva hqa⟩

theorem rinse_confirms_config (e : RinseEvidence N h q)
    (matched : Matches h.log.ballotAt (collectTarget q N)) : h.matches q.descriptor := by
  unfold ConfigHistory.matches
  rcases target_origin q N with own | ⟨a, ha, eligible, reply⟩
  · rw [own] at matched
    exact (h.preserves_config_prefix matched (Nat.le_refl _)).trans e.descriptor
  · rw [reply] at matched
    obtain ⟨covers, config⟩ := e.reply_prefix a ha eligible
    exact (h.preserves_config_prefix matched covers).trans config

theorem query_bound (e : ReadEvidence h q paxos)
    (enough : q.enough N) (terminal : q.terminal N) (rinse : RinseEvidence N h q)
    (matched : Matches h.log.ballotAt (collectTarget q N)) :
    e.startIndex ≤ (collectTarget q N).index := by
  have guard := rinse_confirms_config rinse matched
  obtain ⟨k, hk, hc⟩ := (h.match_iff q.descriptor).mp guard
  have hrank : q.descriptor.version = k := by rw [hc]; exact h.versions k hk
  have hnk := terminal_not_old e enough terminal guard
  apply h.log.index_le e.start_tag matched
  by_cases hp : e.startIndex ≤ q.descriptor.install.index
  · have hinstall : Matches h.log.ballotAt q.descriptor.install := by
      rw [hc]
      exact h.install_matches k hk
    exact Tag.le_trans (h.log.tag_le e.start_tag hinstall hp) (target_install_le q N)
  · have hx : (h.config k).install.index < e.startIndex := by
      rw [hc] at hp
      omega
    have hkn := (e.latest_at_start k hk).mp (Nat.le_of_lt hx)
    have heq : k = e.startConfig := by omega
    rw [heq] at hc hx
    obtain ⟨a, ha, hqa, hxacc, _⟩ := current_commit_witness e enough terminal hc hx
    exact Tag.le_trans hxacc (target_reply_le q ha hqa)

theorem current_round_covers_recovery {a b : Nat} (qual : Qualifying N q a b) :
    paxos.recoveredEnd b ≤ (q.reply a).frontier.index := by
  have hc : paxos.committedInRound b (q.reply a).frontier.index := by
    simpa only [qual.current_commit] using paxos.frontier_sound a qual.responds
  obtain ⟨j, hj, hjc⟩ := paxos.learned_from_ack b _ hc
  exact Nat.le_trans (paxos.prefix_ack b j hj) hjc

theorem leader_fast_path (e : ReadEvidence h q paxos)
    (enough : q.enough N) (terminal : q.terminal N) (guard : h.matches q.descriptor)
    {a b : Nat} (qual : Qualifying N q a b) :
    e.startIndex ≤ (q.reply a).frontier.index := by
  obtain ⟨k, hk, hc⟩ := (h.match_iff q.descriptor).mp guard
  have hrank : q.descriptor.version = k := by rw [hc]; exact h.versions k hk
  have hnk := terminal_not_old e enough terminal guard
  have hcover := qual.covers_config
  by_cases heq : k = e.startConfig
  · have hp : (h.config e.startConfig).install.index ≤ e.startIndex :=
      (e.latest_at_start e.startConfig e.start_valid).mpr (Nat.le_refl _)
    by_cases hi : e.startIndex = (h.config e.startConfig).install.index
    · rw [hc, heq] at hcover
      omega
    · have hx : (h.config e.startConfig).install.index < e.startIndex := by omega
      have hcfg : q.descriptor = h.config e.startConfig := by simpa [heq] using hc
      obtain ⟨v, hv, hqv, _, hround⟩ := current_commit_witness e enough terminal hcfg hx
      have hdb : e.startCommitRound ≤ b := Nat.le_trans hround (qual.maximal v hv hqv.1)
      by_cases hsame : e.startCommitRound = b
      · exact paxos.same_round_knowledge a b e.startIndex qual.responds qual.owner qual.promised
          (by simpa only [hsame] using e.start_committed)
      · have hbefore : e.startCommitRound < b := by omega
        exact Nat.le_trans
          (paxos.recovered e.startCommitRound b e.startIndex e.start_committed hbefore)
          (current_round_covers_recovery qual)
  · have hp : ¬ (h.config k).install.index ≤ e.startIndex := by
      intro hp
      have := (e.latest_at_start k hk).mp hp
      omega
    rw [hc] at hcover
    omega

structure TerminalQuery (N : Nat) (q : Query) : Prop where
  enough : q.enough N
  terminal : q.terminal N

/- The leader checks the configuration directly. The rinse confirms it through
   the original proposal prefix of its matched target. -/
inductive ReturnPath (N : Nat) (h : ConfigHistory N) (q : Query)
    (applied : Nat) : Prop where
  | rinse (evidence : RinseEvidence N h q) (matched : Matches h.log.ballotAt (collectTarget q N))
      (covers : (collectTarget q N).index ≤ applied) :
      ReturnPath N h q applied
  | leader (a b : Nat) (qualifies : Qualifying N q a b) (config_matches : h.matches q.descriptor)
      (covers : (q.reply a).frontier.index ≤ applied) :
      ReturnPath N h q applied

structure CompletedRead (N : Nat) (h : ConfigHistory N) (q : Query)
    (committedPrefix : Nat → Prop) (applied : Nat) : Prop where
  query : TerminalQuery N q
  path : ReturnPath N h q applied
  applied_committed : committedPrefix applied

theorem completed_read_fresh (e : ReadEvidence h q paxos)
    {committed : Nat → Prop} {applied : Nat}
    (done : CompletedRead N h q committed applied) : e.startIndex ≤ applied := by
  cases done.path with
  | rinse evidence matched covers =>
    exact Nat.le_trans
      (query_bound e done.query.enough done.query.terminal evidence matched) covers
  | leader a b qual config_matches covers =>
    exact Nat.le_trans
      (leader_fast_path e done.query.enough done.query.terminal config_matches qual)
      covers

theorem completed_read_safety (e : ReadEvidence h q paxos)
    {committed : Nat → Prop} {applied : Nat}
    (done : CompletedRead N h q committed applied) :
    e.startIndex ≤ applied ∧ committed applied :=
  ⟨completed_read_fresh e done, done.applied_committed⟩

theorem failed_config_cannot_complete
    {committed : Nat → Prop} {applied : Nat} (failed : ¬ h.matches q.descriptor) :
    ¬ CompletedRead N h q committed applied := by
  intro done
  cases done.path with
  | rinse evidence matched _ => exact failed (rinse_confirms_config evidence matched)
  | leader _ _ _ config_matches _ => exact failed config_matches

theorem replaced_config_does_not_match {old replacement : Config}
    (replaced : h.chosenAt old.install.index = some replacement)
    (different : old.install.ballot ≠ replacement.install.ballot) : ¬ h.matches old := by
  intro hm
  unfold ConfigHistory.matches at hm
  rw [replaced] at hm
  have heq : replacement = old := Option.some.inj hm
  exact different (congrArg (fun c : Config => c.install.ballot) heq.symm)

end AutoQ
