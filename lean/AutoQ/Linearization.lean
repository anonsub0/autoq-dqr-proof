import AutoQ.History

/-!
# A finite-history SMR linearization witness

The order places a read with cut `c` after writes 0..c-1 and before write c.
Reads at the same cut are ordered by invocation, then ID. We prove a strict total
order, all four real-time cases, and legal deterministic state-machine answers.

The world records the abstract committed log and the contract of executing reads
on applied prefixes. It is not a trace extractor for AutoQ's implementation.
The final theorem obtains read freshness and response-time commitment from the
checked DQR completion theorem, not a linearizability assumption.
-/
namespace AutoQ

structure Machine (Cmd State Request Answer : Type) where
  initial : State
  apply : State → Cmd → State
  query : State → Request → Answer

def runPrefix {Cmd State Request Answer : Type} (m : Machine Cmd State Request Answer)
    (log : List Cmd) (cut : Nat) : State := (log.take cut).foldl m.apply m.initial

structure ReadRecord (Request Answer : Type) where
  invoked : Nat
  responded : Nat
  cut : Nat
  request : Request
  answer : Answer

structure World (Cmd State Request Answer : Type) where
  machine : Machine Cmd State Request Answer
  log : List Cmd
  prefixAt : Nat → Nat
  prefix_mono : ∀ s t, s ≤ t → prefixAt s ≤ prefixAt t
  prefix_bounded : ∀ t, prefixAt t ≤ log.length
  writeInvoked : Fin log.length → Nat
  writeResponded : Fin log.length → Option Nat
  writeCommitted : Fin log.length → Nat
  write_invoked_before_commit : ∀ i, writeInvoked i ≤ writeCommitted i
  write_commit_before_response : ∀ i t, writeResponded i = some t → writeCommitted i ≤ t
  commit_prefix : ∀ i t, i.val + 1 ≤ prefixAt t ↔ writeCommitted i ≤ t
  readCount : Nat
  read : Fin readCount → ReadRecord Request Answer
  read_interval : ∀ r, (read r).invoked ≤ (read r).responded
  applied_answer : ∀ r, (read r).answer =
    machine.query (runPrefix machine log (read r).cut) (read r).request

inductive Operation (writes reads : Nat) where
  | write (i : Fin writes)
  | read (r : Fin reads)
  deriving DecidableEq

structure Key where
  position : Nat
  time : Nat
  id : Nat
  deriving DecidableEq

def Key.before (a b : Key) : Prop :=
  a.position < b.position ∨ a.position = b.position ∧
    (a.time < b.time ∨ a.time = b.time ∧ a.id < b.id)

theorem Key.irrefl (a : Key) : ¬ a.before a := by unfold Key.before; omega

theorem Key.trans {a b c : Key} (hab : a.before b) (hbc : b.before c) : a.before c := by
  unfold Key.before at *
  omega

theorem Key.trichotomy (a b : Key) : a.before b ∨ a = b ∨ b.before a := by
  by_cases hp : a.position = b.position
  · by_cases ht : a.time = b.time
    · by_cases hi : a.id = b.id
      · right; left; cases a; cases b; simp_all
      · unfold Key.before; omega
    · unfold Key.before; omega
  · unfold Key.before; omega

namespace World
variable {Cmd State Request Answer : Type} (w : World Cmd State Request Answer)

def key : Operation w.log.length w.readCount → Key
  | .write i => ⟨2 * (i.val + 1), 0, i.val⟩
  | .read r => ⟨2 * (w.read r).cut + 1, (w.read r).invoked, r.val⟩

def invoked : Operation w.log.length w.readCount → Nat
  | .write i => w.writeInvoked i
  | .read r => (w.read r).invoked

def responded : Operation w.log.length w.readCount → Option Nat
  | .write i => w.writeResponded i
  | .read r => some (w.read r).responded

def RealTime (a b : Operation w.log.length w.readCount) : Prop :=
  ∃ t, w.responded a = some t ∧ t < w.invoked b

def Before (a b : Operation w.log.length w.readCount) : Prop :=
  (w.key a).before (w.key b)

theorem key_injective {a b : Operation w.log.length w.readCount} (h : w.key a = w.key b) :
    a = b := by
  have hp := congrArg Key.position h
  have hi := congrArg Key.id h
  cases a with
  | write i =>
    cases b with
    | write j =>
      have : i = j := Fin.ext (by simpa only [key] using hi)
      subst j; rfl
    | read r => simp only [key] at hp; omega
  | read r =>
    cases b with
    | write j => simp only [key] at hp; omega
    | read s =>
      have : r = s := Fin.ext (by simpa only [key] using hi)
      subst s; rfl

theorem before_write_read (i : Fin w.log.length) (r : Fin w.readCount) :
    w.Before (.write i) (.read r) ↔ i.val < (w.read r).cut := by
  unfold Before Key.before
  simp only [key]
  omega

theorem before_read_write (r : Fin w.readCount) (i : Fin w.log.length) :
    w.Before (.read r) (.write i) ↔ (w.read r).cut ≤ i.val := by
  unfold Before Key.before
  simp only [key]
  omega

theorem before_writes (i j : Fin w.log.length) :
    w.Before (.write i) (.write j) ↔ i.val < j.val := by
  unfold Before Key.before
  simp only [key]
  omega

def Fresh : Prop := ∀ r, w.prefixAt (w.read r).invoked ≤ (w.read r).cut
def ReturnedCommitted : Prop := ∀ r, (w.read r).cut ≤ w.prefixAt (w.read r).responded

theorem before_respects_real_time (fresh : w.Fresh) (returned : w.ReturnedCommitted)
    {a b : Operation w.log.length w.readCount} (hrt : w.RealTime a b) : w.Before a b := by
  obtain ⟨t, ht, htime⟩ := hrt
  cases a with
  | write i =>
    have hci : w.writeCommitted i ≤ t := w.write_commit_before_response i t ht
    cases b with
    | write j =>
      have hcj := w.write_invoked_before_commit j
      have hi := (w.commit_prefix i (w.writeCommitted i)).mpr (Nat.le_refl _)
      have hij : i.val < j.val := by
        apply Nat.lt_of_not_ge
        intro hji
        have hj : j.val + 1 ≤ w.prefixAt (w.writeCommitted i) := by omega
        have hcomm := (w.commit_prefix j (w.writeCommitted i)).mp hj
        simp only [invoked] at htime
        omega
      exact (w.before_writes i j).mpr hij
    | read r =>
      have hi : i.val + 1 ≤ w.prefixAt (w.read r).invoked :=
        (w.commit_prefix i _).mpr (by simp only [invoked] at htime; omega)
      have hf := fresh r
      exact (w.before_write_read i r).mpr (by omega)
  | read r =>
    have ht' : (w.read r).responded = t := Option.some.inj ht
    have hr := returned r
    cases b with
    | write i =>
      have hv := w.write_invoked_before_commit i
      have hcut : (w.read r).cut ≤ i.val := by
        apply Nat.le_of_not_gt
        intro hbad
        have hi : i.val + 1 ≤ w.prefixAt (w.read r).responded := by omega
        have hc := (w.commit_prefix i _).mp hi
        simp only [invoked] at htime
        omega
      exact (w.before_read_write r i).mpr hcut
    | read s =>
      have hmono := w.prefix_mono (w.read r).responded (w.read s).invoked
        (by simp only [invoked] at htime; omega)
      have hs := fresh s
      have hrtime := w.read_interval r
      simp only [invoked] at htime
      unfold Before Key.before
      simp only [key]
      omega

/- A finite strict total order with legal SMR answers is our explicit witness. -/
structure Linearization where
  before : Operation w.log.length w.readCount → Operation w.log.length w.readCount → Prop
  irrefl : ∀ a, ¬ before a a
  trans : ∀ a b c, before a b → before b c → before a c
  total : ∀ a b, a ≠ b → before a b ∨ before b a
  real_time : ∀ a b, w.RealTime a b → before a b
  writes : ∀ i j, before (.write i) (.write j) ↔ i.val < j.val
  preceding_writes : ∀ i r, before (.write i) (.read r) ↔ i.val < (w.read r).cut
  cut_bounded : ∀ r, (w.read r).cut ≤ w.log.length
  answers : ∀ r, (w.read r).answer =
    w.machine.query (runPrefix w.machine w.log (w.read r).cut) (w.read r).request

theorem linearizable_of_prefix_reads (fresh : w.Fresh) (returned : w.ReturnedCommitted) :
    Nonempty w.Linearization := by
  refine ⟨{
    before := w.Before
    irrefl := fun a => Key.irrefl (w.key a)
    trans := fun _ _ _ hab hbc => Key.trans hab hbc
    total := ?_
    real_time := fun _ _ hrt => w.before_respects_real_time fresh returned hrt
    writes := w.before_writes
    preceding_writes := w.before_write_read
    cut_bounded := fun r => Nat.le_trans (returned r) (w.prefix_bounded _)
    answers := w.applied_answer }⟩
  intro a b hne
  rcases Key.trichotomy (w.key a) (w.key b) with hab | heq | hba
  · exact Or.inl hab
  · exact False.elim (hne (w.key_injective heq))
  · exact Or.inr hba

/- The read-layer theorem is now connected to the SMR witness above.
   Prefix freshness is DERIVED for every read using DQR's case analysis. -/
theorem dqr_linearizable {N : Nat}
    (hist : Fin w.readCount → ConfigHistory N)
    (query : Fin w.readCount → Query)
    (paxos : (r : Fin w.readCount) → Paxos (query r))
    (evidence : (r : Fin w.readCount) → ReadEvidence (hist r) (query r) (paxos r))
    (completed : ∀ r, CompletedRead N (hist r) (query r)
      (fun i => i ≤ w.prefixAt (w.read r).responded) (w.read r).cut)
    (invocation_frontier : ∀ r, (evidence r).startIndex = w.prefixAt (w.read r).invoked) :
    Nonempty w.Linearization := by
  apply w.linearizable_of_prefix_reads
  · intro r
    rw [← invocation_frontier r]
    exact completed_read_fresh (evidence r) (completed r)
  · intro r
    exact (completed r).applied_committed

end World
end AutoQ
