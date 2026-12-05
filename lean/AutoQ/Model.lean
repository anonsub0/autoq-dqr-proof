import AutoQ.Quorums

/-!
# The paper's abstract read model

This is a modular formalization, not an operational verification of the Rust
implementation or Paxos itself. `Paxos` lists the inherited consensus guarantees.
`ReadEvidence` lists installation, vote, and fresh-response evidence used by DQR.
Neither interface assumes the query bound or completed-read freshness conclusion.

`Config.version` is the configuration's logical position in the committed chain,
not an additional wire field. Failed/pending descriptors can occur in `Query`;
only an exact `ConfigHistory.matches` witness puts a terminal descriptor on the
committed chain. Recovery preserves the proposal ballot of every retained entry.
-/
namespace AutoQ
open Classical

structure Tag where
  index : Nat
  ballot : Nat
  deriving DecidableEq, Repr

/- Proposal ballots identify entries. The ballot on a committed frontier
   records when commitment was established. -/
instance : LE Tag where
  le a b := a.ballot < b.ballot ∨ (a.ballot = b.ballot ∧ a.index ≤ b.index)

theorem Tag.le_refl (a : Tag) : a ≤ a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

theorem Tag.le_trans {a b c : Tag} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change _ ∨ (_ ∧ _) at hab hbc ⊢
  omega

def Tag.max (a b : Tag) : Tag :=
  if a.ballot < b.ballot then b
  else if b.ballot < a.ballot then a
  else if a.index ≤ b.index then b else a

theorem Tag.le_max_left (a b : Tag) : a ≤ a.max b := by
  unfold Tag.max
  split
  · exact Or.inl (by assumption)
  · split
    · exact a.le_refl
    · split
      · exact Or.inr ⟨by omega, by assumption⟩
      · exact a.le_refl

theorem Tag.le_max_right (a b : Tag) : b ≤ a.max b := by
  unfold Tag.max
  split
  · exact b.le_refl
  · split
    · exact Or.inl (by assumption)
    · split
      · exact b.le_refl
      · exact Or.inr ⟨by omega, by omega⟩

/- The slot and immutable proposal ballot identify the entry that committed. -/
def Matches (decidedBallot : Nat → Option Nat) (t : Tag) : Prop :=
  decidedBallot t.index = some t.ballot

/- Ballots of fresh appends are nondecreasing. Copying a prefix preserves both
   its entries and their original ballots. -/
structure ProposalLog where
  ballotAt : Nat → Option Nat
  ordered : ∀ {i j b c}, i ≤ j → ballotAt i = some b → ballotAt j = some c → b ≤ c

theorem ProposalLog.tag_le (log : ProposalLog) {a b : Tag}
    (ha : Matches log.ballotAt a) (hb : Matches log.ballotAt b)
    (hi : a.index ≤ b.index) : a ≤ b := by
  have hr := log.ordered hi ha hb
  change _ ∨ (_ ∧ _)
  omega

theorem ProposalLog.index_le (log : ProposalLog) {a b : Tag}
    (ha : Matches log.ballotAt a) (hb : Matches log.ballotAt b)
    (ht : a ≤ b) : a.index ≤ b.index := by
  by_cases hi : a.index ≤ b.index
  · exact hi
  · have hr := log.ordered (Nat.le_of_lt (Nat.lt_of_not_ge hi)) hb ha
    change _ ∨ (_ ∧ _) at ht
    omega

structure Config where
  version : Nat
  install : Tag
  read : Nat
  write : Nat
  deriving DecidableEq, Repr

structure Admissible (N : Nat) (c : Config) : Prop where
  read_pos : 0 < c.read
  write_pos : 0 < c.write
  read_le : c.read ≤ N
  write_le : c.write ≤ N
  overlap : N < c.read + c.write

structure ConfigHistory (N : Nat) where
  config : Nat → Config
  last : Nat
  chosenAt : Nat → Option Config
  exact_entries : ∀ c, chosenAt c.install.index = some c ↔
    ∃ k, k ≤ last ∧ c = config k
  valid : ∀ k, k ≤ last → Admissible N (config k)
  versions : ∀ k, k ≤ last → (config k).version = k
  log : ProposalLog
  install_matches : ∀ k, k ≤ last → Matches log.ballotAt (config k).install
  -- The original proposal names its prefix even when accepted again in a later ballot.
  proposalConfigAt : Tag → Nat → Option Config
  preserves_config_prefix : ∀ {t i}, Matches log.ballotAt t → i ≤ t.index →
    chosenAt i = proposalConfigAt t i

def ConfigHistory.matches {N : Nat} (h : ConfigHistory N) (c : Config) : Prop :=
  h.chosenAt c.install.index = some c

theorem ConfigHistory.match_iff {N : Nat} (h : ConfigHistory N) (c : Config) :
    h.matches c ↔ ∃ k, k ≤ h.last ∧ c = h.config k := h.exact_entries c

structure Reply where
  accepted : Tag
  promised : Nat
  configVersion : Nat
  configTag : Tag
  ownerBallot : Option Nat
  frontier : Tag
  deriving Repr

structure Query where
  descriptor : Config
  responders : Nat → Prop
  reply : Nat → Reply

def Query.rinseReply (q : Query) (a : Nat) : Prop :=
  q.responders a ∧ (q.reply a).configTag = q.descriptor.install

noncomputable def collectTarget (q : Query) : Nat → Tag
  | 0 => q.descriptor.install
  | n + 1 => if q.rinseReply n then (collectTarget q n).max (q.reply n).accepted
    else collectTarget q n

theorem target_install_le (q : Query) (N : Nat) :
    q.descriptor.install ≤ collectTarget q N := by
  induction N with
  | zero => exact Tag.le_refl _
  | succ n ih =>
    simp only [collectTarget]
    split
    · exact Tag.le_trans ih (Tag.le_max_left _ _)
    · exact ih

theorem target_reply_le (q : Query) {N a : Nat} (ha : a < N)
    (hq : q.rinseReply a) : (q.reply a).accepted ≤ collectTarget q N := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases heq : a = n
    · subst a
      simp only [collectTarget, if_pos hq]
      exact Tag.le_max_right _ _
    · have hi := ih (by omega)
      simp only [collectTarget]
      split
      · exact Tag.le_trans hi (Tag.le_max_left _ _)
      · exact hi

theorem target_origin (q : Query) (N : Nat) :
    collectTarget q N = q.descriptor.install ∨
      ∃ a, a < N ∧ q.rinseReply a ∧ collectTarget q N = (q.reply a).accepted := by
  induction N with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have previous : collectTarget q n = q.descriptor.install ∨
        ∃ a, a < n + 1 ∧ q.rinseReply a ∧ collectTarget q n = (q.reply a).accepted := by
      rcases ih with hit | ⟨a, ha, eligible, hit⟩
      · exact Or.inl hit
      · exact Or.inr ⟨a, by omega, eligible, hit⟩
    rw [collectTarget]
    split
    · rename_i eligible
      unfold Tag.max
      split
      · exact Or.inr ⟨n, by omega, eligible, rfl⟩
      · split
        · exact previous
        · split
          · exact Or.inr ⟨n, by omega, eligible, rfl⟩
          · exact previous
    · exact previous

/- Configuration payloads come from the reader's and responders' accepted prefixes. -/
structure RinseEvidence (N : Nat) (h : ConfigHistory N) (q : Query) : Prop where
  descriptor : h.proposalConfigAt q.descriptor.install q.descriptor.install.index =
    some q.descriptor
  reply_prefix : ∀ a, a < N → q.rinseReply a →
    q.descriptor.install.index ≤ (q.reply a).accepted.index ∧
      h.proposalConfigAt (q.reply a).accepted q.descriptor.install.index = some q.descriptor

def Query.enough (N : Nat) (q : Query) : Prop :=
  q.descriptor.read ≤ card N q.responders

def Query.terminal (N : Nat) (q : Query) : Prop :=
  ∀ a, a < N → q.responders a → (q.reply a).configVersion ≤ q.descriptor.version

/- A commitment witness uses the steady-state width or DQI's transition width. -/
inductive WriteRule (N : Nat) (c : Config) : Nat → Prop where
  | steady : WriteRule N c c.write
  | transition (newRead : Nat) (bounded : newRead ≤ N) :
      WriteRule N c (transitionWidth N c.read newRead)

theorem WriteRule.overlap {N : Nat} {c : Config} {w : Nat}
    (hc : Admissible N c) (hr : WriteRule N c w) : N < c.read + w := by
  cases hr with
  | steady => exact hc.overlap
  | transition _ _ => exact dqi_backward

structure WriteEvidence (N : Nat) (c : Config) (q : Query) (entry : Tag) (commitRound : Nat) where
  voters : Nat → Prop
  width : Nat
  rule : WriteRule N c width
  size : width ≤ card N voters
  -- The snapshot's accepted prefix contains the same entry and ends at the reported tag.
  represented : ∀ a, a < N → voters a → q.responders a →
    ∃ log : ProposalLog, Matches log.ballotAt entry ∧ Matches log.ballotAt (q.reply a).accepted ∧
      entry.index ≤ (q.reply a).accepted.index
  -- The prefix contains the installation of c. Its last configuration is c or a successor.
  configuration : ∀ a, a < N → voters a → q.responders a →
    c.version ≤ (q.reply a).configVersion ∧
      ((q.reply a).configVersion = c.version → (q.reply a).configTag = c.install)
  promise : ∀ a, a < N → voters a → q.responders a → commitRound ≤ (q.reply a).promised

/-!
Inherited Paxos interface, evaluated at the read's fresh reply snapshots.

`committedBefore d i` records commitments established before the invocation.
Normal phase-2 evidence, not merely promising a ballot, justifies a current-round
frontier. Same-ballot knowledge includes ownership transfer. These are parameters
of the read theorem, not new project axioms or a recovery implementation.
-/
structure PaxosRecovery (q : Query) where
  committedBefore : Nat → Nat → Prop
  recoveredEnd : Nat → Nat
  recovered : ∀ d b i, committedBefore d i → d < b → i ≤ recoveredEnd b
  committedInRound : Nat → Nat → Prop
  acknowledgedPrefix : Nat → Nat → Prop
  frontier_sound : ∀ a, q.responders a → committedInRound (q.reply a).frontier.ballot (q.reply a).frontier.index
  learned_from_ack : ∀ b c, committedInRound b c →
    ∃ h, acknowledgedPrefix b h ∧ h ≤ c
  prefix_ack : ∀ b h, acknowledgedPrefix b h → recoveredEnd b ≤ h
/- Exclusive ownership and commitment knowledge are a separate inherited
   bookkeeping/transfer contract, not a consequence of value preservation alone. -/
structure Paxos (q : Query) extends PaxosRecovery q where
  same_round_knowledge : ∀ a b i, q.responders a → (q.reply a).ownerBallot = some b →
    (q.reply a).promised = b → committedBefore b i → i ≤ (q.reply a).frontier.index

structure ReadEvidence {N : Nat} (h : ConfigHistory N) (q : Query)
    (paxos : Paxos q) where
  startIndex : Nat
  startConfig : Nat
  startProposalRound : Nat
  startCommitRound : Nat
  start_valid : startConfig ≤ h.last
  start_tag : Matches h.log.ballotAt ⟨startIndex, startProposalRound⟩
  start_committed : paxos.committedBefore startCommitRound startIndex
  latest_at_start : ∀ k, k ≤ h.last →
    ((h.config k).install.index ≤ startIndex ↔ k ≤ startConfig)
  installVoters : Nat → Nat → Prop
  install_size : ∀ k, k < startConfig →
    (h.config k).write ≤ card N (installVoters k)
  discovery : ∀ k, k < startConfig → ∀ a, a < N → installVoters k a → q.responders a →
    k + 1 ≤ (q.reply a).configVersion
  write : (h.config startConfig).install.index < startIndex →
    WriteEvidence N (h.config startConfig) q ⟨startIndex, startProposalRound⟩ startCommitRound

def ReadEvidence.startTag {N : Nat} {h : ConfigHistory N} {q : Query} {paxos : Paxos q}
    (e : ReadEvidence h q paxos) : Tag := ⟨e.startIndex, e.startProposalRound⟩

structure Qualifying (N : Nat) (q : Query) (a b : Nat) : Prop where
  valid : a < N
  responds : q.responders a
  owner : (q.reply a).ownerBallot = some b
  promised : (q.reply a).promised = b
  maximal : ∀ v, v < N → q.responders v → (q.reply v).promised ≤ b
  current_commit : (q.reply a).frontier.ballot = b
  covers_config : q.descriptor.install.index ≤ (q.reply a).frontier.index

theorem different_ballot_not_match {log : Nat → Option Nat} {i old new : Nat}
    (hlog : log i = some new) (hne : old ≠ new) : ¬ Matches log ⟨i, old⟩ := by
  intro hm
  unfold Matches at hm
  rw [hlog] at hm
  have heq : new = old := Option.some.inj hm
  exact hne heq.symm

end AutoQ
