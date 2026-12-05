import AutoQ.Linearization

/-! Nonvacuity and regression examples for both same- and later-ballot leaders. -/
namespace AutoQ.Examples

def initial : Config := ⟨0, ⟨0, 0⟩, 2, 4⟩

def proposalRound (tailRound i : Nat) : Nat :=
  if i = 0 then 0 else if i ≤ 10 then 1 else tailRound

def proposalLog (cut tailRound : Nat) (positive : 1 ≤ tailRound) : ProposalLog where
  ballotAt := fun i => if i ≤ cut then some (proposalRound tailRound i) else none
  ordered := by
    intro i j b c hij hb hc
    by_cases hj : j ≤ cut
    · have hi := Nat.le_trans hij hj
      simp only [if_pos hi, if_pos hj, Option.some.injEq] at hb hc
      rw [← hb, ← hc]
      by_cases hi0 : i = 0
      · simp [proposalRound, hi0]
      · have hj0 : j ≠ 0 := by omega
        by_cases hi10 : i ≤ 10
        · by_cases hj10 : j ≤ 10 <;> simp [proposalRound, hi0, hi10, hj0, hj10, positive]
        · have hj10 : ¬ j ≤ 10 := by omega
          simp [proposalRound, hi0, hi10, hj0, hj10]
    · simp [hj] at hc

def history : ConfigHistory 5 where
  config := fun _ => initial
  last := 0
  chosenAt := fun i => if i = 0 then some initial else none
  exact_entries := by
    intro c
    by_cases hz : c.install.index = 0
    · simp only [if_pos hz, Option.some.injEq]
      constructor
      · intro hc; exact ⟨0, by omega, hc.symm⟩
      · rintro ⟨k, hk, hc⟩; exact hc.symm
    · simp only [if_neg hz, reduceCtorEq, false_iff]
      rintro ⟨k, _, hc⟩
      exact hz (by simp [hc, initial])
  valid := by intro k _; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  versions := by
    intro k hk
    have heq : k = 0 := by omega
    simp [heq, initial]
  log := proposalLog 10 1 (by decide)
  install_matches := by intro _ _; rfl
  proposalConfigAt := fun _ i => if i = 0 then some initial else none
  preserves_config_prefix := by intro _ _ _ _; rfl

def reply (round a : Nat) : Reply where
  accepted := ⟨11, round⟩
  promised := round
  configVersion := 0
  configTag := initial.install
  ownerBallot := if a = 0 then some round else none
  frontier := ⟨10, round⟩

def query (round : Nat) : Query where
  descriptor := initial
  responders := fun a => a < 2
  reply := reply round

def paxos (round : Nat) : Paxos (query round) where
  committedBefore := fun d i => d = 1 ∧ i ≤ 10
  recoveredEnd := fun b => if 1 < b then 10 else 0
  recovered := by
    intro d b i hc hdb
    rcases hc with ⟨hd, hi⟩
    subst d
    simp only [if_pos hdb]
    exact hi
  committedInRound := fun b c => b = round ∧ c = 10
  acknowledgedPrefix := fun b j => b = round ∧ j = 10
  frontier_sound := by intro a _; exact ⟨rfl, rfl⟩
  learned_from_ack := by
    intro b c hc
    rcases hc with ⟨hb, hcut⟩
    exact ⟨10, ⟨hb, rfl⟩, by omega⟩
  prefix_ack := by
    intro b j hc
    rcases hc with ⟨_, hj⟩
    subst j
    split <;> omega
  same_round_knowledge := by
    intro a b i _ _ _ hc
    exact hc.2

def evidence (round : Nat) (positive : 1 ≤ round) :
    ReadEvidence history (query round) (paxos round) where
  startIndex := 10
  startConfig := 0
  startProposalRound := 1
  startCommitRound := 1
  start_valid := Nat.le_refl _
  start_tag := rfl
  start_committed := ⟨rfl, by omega⟩
  latest_at_start := by
    intro k hk
    have : k = 0 := by simpa [history] using hk
    subst k
    simp [history, initial]
  installVoters := fun _ _ => False
  install_size := by intro k hk; omega
  discovery := by intro k hk; omega
  write := by
    intro _
    exact {
      voters := fun a => a < 4
      width := 4
      rule := .steady
      size := by simp [card]
      represented := by
        intro a _ _ _
        exact ⟨proposalLog 11 round positive, rfl, rfl, by change 10 ≤ 11; decide⟩
      configuration := by intro _ _ _ _; exact ⟨Nat.le_refl _, fun _ => rfl⟩
      promise := by intro a _ _ _; exact positive }

theorem terminal (round : Nat) : TerminalQuery 5 (query round) where
  enough := by simp [Query.enough, query, initial, card]
  terminal := by intro a _ _; exact Nat.le_refl _

theorem qualifies (round : Nat) : Qualifying 5 (query round) 0 round where
  valid := by omega
  responds := by change 0 < 2; omega
  owner := by simp [query, reply]
  promised := rfl
  maximal := by intro v _ _; exact Nat.le_refl _
  current_commit := rfl
  covers_config := by change 0 ≤ 10; omega

theorem target_is_pending (round : Nat) :
    (collectTarget (query round) 5).index = 11 := by
  simp [collectTarget, Query.rinseReply, query, reply, initial, Tag.max]

/- A shorter committed prefix from a later round can bypass an abandoned tail. -/
def mixedBallots : Query := {
  query 2 with
  reply := fun a => if a = 0 then { reply 2 a with accepted := ⟨10, 2⟩ } else reply 1 a }

theorem mixed_target : collectTarget mixedBallots 5 = ⟨10, 2⟩ := by
  simp [collectTarget, Query.rinseReply, mixedBallots, query, reply, initial, Tag.max]

-- Confirm a later committed entry and derive the configuration match from its prefix.
def committedTip : Query :=
  { query 1 with reply := fun a => { reply 1 a with accepted := ⟨10, 1⟩ } }

theorem rinse_later_entry : ReturnPath 5 history committedTip 10 := by
  have target : collectTarget committedTip 5 = ⟨10, 1⟩ := by
    simp [collectTarget, Query.rinseReply, committedTip, query, reply, initial, Tag.max]
  apply ReturnPath.rinse
  · refine ⟨rfl, ?_⟩
    intro a _ _
    exact ⟨Nat.zero_le _, rfl⟩
  · rw [target]
    rfl
  · rw [target]
    decide

example : (Tag.mk 9 2).max ⟨10, 2⟩ = ⟨10, 2⟩ := rfl

theorem fast_read_with_pending_write (round : Nat) (positive : 1 ≤ round) :
    ¬ Matches history.log.ballotAt (collectTarget (query round) 5) ∧
    CompletedRead 5 history (query round) (fun i => i ≤ 10) 10 ∧
    (evidence round positive).startIndex ≤ 10 := by
  have pending : ¬ Matches history.log.ballotAt (collectTarget (query round) 5) := by
    unfold Matches
    rw [target_is_pending]
    simp [history, proposalLog]
  have done : CompletedRead 5 history (query round) (fun i => i ≤ 10) 10 := {
    query := terminal round
    path := .leader 0 round (qualifies round) rfl (Nat.le_refl _)
    applied_committed := Nat.le_refl _ }
  exact ⟨pending, done, completed_read_fresh (evidence round positive) done⟩

example := fast_read_with_pending_write 1 (by omega)
example := fast_read_with_pending_write 2 (by omega)

/- Reusing an index in a new ballot cannot release the old rinse. -/
example : ¬ Matches (fun _ => some 2) ⟨10, 1⟩ :=
  different_ballot_not_match rfl (by decide)

/- A leader's new promise cannot qualify an old-round frontier. -/
def stale : Query := { query 2 with reply := fun a => { reply 2 a with frontier := ⟨9, 1⟩ } }

theorem old_frontier_cannot_qualify : ¬ Qualifying 5 stale 0 2 := by
  intro qual
  have := qual.current_commit
  change 1 = 2 at this
  omega

/- A pending descriptor absent from the chosen history cannot complete a read. -/
def pending : Query := { query 2 with descriptor := ⟨1, ⟨12, 2⟩, 4, 2⟩ }

theorem pending_config_cannot_return (applied : Nat) :
    ¬ CompletedRead 5 history pending (fun i => i ≤ 10) applied := by
  apply failed_config_cannot_complete
  simp [ConfigHistory.matches, history, pending]

/- Adjacent overlaps alone do not imply intersection of endpoints. -/
example : ¬ ∃ a, a < 5 ∧ (a = 0 ∨ a = 1) ∧ (a = 2 ∨ a = 3) := by omega

/- A nonempty SMR history: the first read overlaps the second write and returns
   the first prefix; the next read returns the second prefix. Both precede a
   third write. This checks that the linearization interface is inhabited. -/
def prefixAt (t : Nat) : Nat :=
  (if 2 ≤ t then 1 else 0) + (if 6 ≤ t then 1 else 0) + (if 10 ≤ t then 1 else 0)

theorem indicator_mono (k s t : Nat) (hst : s ≤ t) :
    (if k ≤ s then 1 else 0) ≤ (if k ≤ t then 1 else 0) := by
  by_cases hs : k ≤ s <;> by_cases ht : k ≤ t <;> simp [hs, ht] <;> omega

theorem indicator_le (k t : Nat) : (if k ≤ t then 1 else 0) ≤ 1 := by
  split <;> omega

def machine : Machine Nat Nat Unit Nat where
  initial := 0
  apply := fun _ cmd => cmd
  query := fun state _ => state

def readRecord (r : Fin 2) : ReadRecord Unit Nat :=
  if r.val = 0 then ⟨4, 7, 1, (), 1⟩ else ⟨8, 9, 2, (), 2⟩

def world : World Nat Nat Unit Nat where
  machine := machine
  log := [1, 2, 3]
  prefixAt := prefixAt
  prefix_mono := by
    intro s t hst
    have h2 := indicator_mono 2 s t hst
    have h6 := indicator_mono 6 s t hst
    have h10 := indicator_mono 10 s t hst
    unfold prefixAt
    omega
  prefix_bounded := by
    intro t
    have h2 := indicator_le 2 t
    have h6 := indicator_le 6 t
    have h10 := indicator_le 10 t
    change prefixAt t ≤ 3
    unfold prefixAt
    omega
  writeInvoked := fun i => 1 + 4 * i.val
  writeResponded := fun i => some (3 + 4 * i.val)
  writeCommitted := fun i => 2 + 4 * i.val
  write_invoked_before_commit := by intro i; omega
  write_commit_before_response := by
    intro i t ht
    have heq : 3 + 4 * i.val = t := Option.some.inj ht
    omega
  commit_prefix := by
    intro i t
    have hi : i.val < 3 := i.isLt
    change i.val + 1 ≤ prefixAt t ↔ 2 + 4 * i.val ≤ t
    by_cases h2 : 2 ≤ t <;> by_cases h6 : 6 ≤ t <;> by_cases h10 : 10 ≤ t <;>
      simp only [prefixAt, h2, h6, h10, if_true, if_false] <;> omega
  readCount := 2
  read := readRecord
  read_interval := by
    intro r
    by_cases hr : r.val = 0 <;> simp [readRecord, hr]
  applied_answer := by
    intro r
    by_cases hr : r.val = 0 <;> simp [readRecord, hr, machine, runPrefix]

theorem world_fresh : world.Fresh := by
  intro r
  by_cases hr : r.val = 0 <;> simp [world, readRecord, hr, prefixAt]

theorem world_committed : world.ReturnedCommitted := by
  intro r
  by_cases hr : r.val = 0 <;> simp [world, readRecord, hr, prefixAt]

theorem smr_history_linearizable : Nonempty world.Linearization :=
  world.linearizable_of_prefix_reads world_fresh world_committed

end AutoQ.Examples
