import AutoQ.Examples

/-!
# Assumption audit countermodels

These are checked negative examples, not counterexamples to the DQR theorem.
They establish which conclusions are NOT already supplied by the model inputs.
The authoritative protocol is the paper plus the author's clarified rules;
older local Rust checkouts are not treated as the current implementation.
-/
namespace AutoQ.AssumptionChecks

/- Applied-answer correctness and a coherent Paxos write history do not already
   imply read freshness or linearizability. This read starts after write 0
   completes, but returns the initial state from cut zero. -/
def staleRead (r : Fin 2) : ReadRecord Unit Nat :=
  if r.val = 0 then ⟨4, 7, 0, (), 0⟩ else Examples.readRecord r

def staleWorld : World Nat Nat Unit Nat := {
  Examples.world with
  read := staleRead
  read_interval := by
    intro r
    by_cases hr : r.val = 0 <;> simp [staleRead, Examples.readRecord, hr]
  applied_answer := by
    intro r
    by_cases hr : r.val = 0 <;>
      simp [staleRead, Examples.readRecord, hr, Examples.world, Examples.machine, runPrefix] }

theorem stale_world_returns_committed : staleWorld.ReturnedCommitted := by
  intro r
  by_cases hr : r.val = 0 <;>
    simp [staleWorld, staleRead, Examples.world, Examples.readRecord, hr, Examples.prefixAt]

theorem world_does_not_assume_freshness : ¬ staleWorld.Fresh := by
  intro hf
  have h := hf ⟨0, by decide⟩
  change 1 ≤ 0 at h
  omega

theorem world_does_not_assume_linearizability : ¬ Nonempty staleWorld.Linearization := by
  rintro ⟨lin⟩
  let i : Fin staleWorld.log.length := ⟨0, by decide⟩
  let r : Fin staleWorld.readCount := ⟨0, by decide⟩
  have hrt : staleWorld.RealTime (.write i) (.read r) := ⟨3, rfl, by decide⟩
  have hbefore := lin.real_time (.write i) (.read r) hrt
  have hcut := (lin.preceding_writes i r).mp hbefore
  change 0 < 0 at hcut
  omega

/- Recovery preservation plus the current-round check alone does not imply
   SAME-ballot owner knowledge. An owner reporting frontier (9,2) may have lost
   knowledge of a prior owner's commitment at (10,2). Prefix preservation can
   still hold; correct transfer of commitment knowledge rules this state out. -/
def unaware : Query := {
  Examples.query 2 with
  reply := fun a => { Examples.reply 2 a with frontier := ⟨9, 2⟩ } }

def unawareRecovery : PaxosRecovery unaware where
  committedBefore := fun d i => d = 2 ∧ i ≤ 10
  recoveredEnd := fun b => if 2 < b then 10 else 0
  recovered := by
    intro d b i hc hdb
    rcases hc with ⟨hd, hi⟩
    subst d
    simp only [if_pos hdb]
    exact hi
  committedInRound := fun b c => b = 2 ∧ c = 9
  acknowledgedPrefix := fun b j => b = 2 ∧ j = 9
  frontier_sound := by intro a _; exact ⟨rfl, rfl⟩
  learned_from_ack := by
    intro b c hc
    rcases hc with ⟨hb, hcut⟩
    exact ⟨9, ⟨hb, rfl⟩, by omega⟩
  prefix_ack := by
    intro b j hc
    rcases hc with ⟨hb, hj⟩
    subst b
    subst j
    decide

theorem unaware_passes_current_round_check : Qualifying 5 unaware 0 2 where
  valid := by decide
  responds := by change 0 < 2; decide
  owner := by simp [unaware, Examples.query, Examples.reply]
  promised := rfl
  maximal := by intro v _ _; exact Nat.le_refl _
  current_commit := rfl
  covers_config := by change 0 ≤ 9; decide

theorem stale_same_round_frontier :
    unawareRecovery.committedBefore 2 10 ∧
    ¬ 10 ≤ (unaware.reply 0).frontier.index := by
  exact ⟨⟨rfl, by decide⟩, by decide⟩

theorem ownership_contract_is_essential :
    ¬ ∃ p : Paxos unaware, p.toPaxosRecovery = unawareRecovery := by
  rintro ⟨p, hp⟩
  have hc : p.committedBefore 2 10 := by
    change p.toPaxosRecovery.committedBefore 2 10
    rw [hp]
    exact ⟨rfl, by decide⟩
  have h := p.same_round_knowledge 0 2 10
    unaware_passes_current_round_check.responds
    unaware_passes_current_round_check.owner
    unaware_passes_current_round_check.promised hc
  change 10 ≤ 9 at h
  omega

/- The committed-state half of completed_read_safety is the explicit
   ReadAppliedPrefix contract; the freshness half is the derived theorem.
   Config guard failure and exact tag matching are protocol guards, not
   independently proved runtime enforcement properties. -/
theorem committed_output_is_an_execution_contract {N : Nat} {h : ConfigHistory N}
    {q : Query} {committed : Nat → Prop} {cut : Nat}
    (done : CompletedRead N h q committed cut) : committed cut :=
  done.applied_committed

end AutoQ.AssumptionChecks
