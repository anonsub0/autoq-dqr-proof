import Std

/-!
# Quorum arithmetic

Replicas are natural numbers below `N`. Predicates represent sets, so duplicate
messages cannot increase a quorum. Everything here is proved from finite counting;
intersection is not assumed. No Mathlib dependency.

The elementary recursive counting representation also appears in the author's
`consensus-bench/sim/verification/ProtocolSwitching/Counting.lean`.
-/
namespace AutoQ
open Classical

noncomputable def card : Nat → (Nat → Prop) → Nat
  | 0, _ => 0
  | n + 1, p => card n p + if p n then 1 else 0

@[simp] theorem card_zero (p : Nat → Prop) : card 0 p = 0 := rfl

theorem card_le (n : Nat) (p : Nat → Prop) : card n p ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [card]; split <;> omega

theorem card_disjoint {n : Nat} {p q : Nat → Prop}
    (h : ∀ a, a < n → p a → q a → False) : card n p + card n q ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun a ha => h a (by omega))
    have hn := h n (by omega)
    simp only [card]
    by_cases hp : p n <;> by_cases hq : q n <;> simp_all <;> omega

theorem quorum_intersection {N r w : Nat} {q v : Nat → Prop}
    (hq : r ≤ card N q) (hv : w ≤ card N v) (hoverlap : N < r + w) :
    ∃ a, a < N ∧ q a ∧ v a := by
  apply Classical.byContradiction
  intro h
  have hd : ∀ a, a < N → q a → v a → False := by
    intro a ha hqa hva
    exact h ⟨a, ha, hqa, hva⟩
  have := card_disjoint hd
  omega

def transitionWidth (N oldRead newRead : Nat) : Nat :=
  N - min oldRead newRead + 1

theorem dqi_backward {N oldRead newRead : Nat} :
    N < oldRead + transitionWidth N oldRead newRead := by
  have := Nat.min_le_left oldRead newRead
  unfold transitionWidth
  omega

theorem dqi_forward {N oldRead newRead : Nat} :
    N < newRead + transitionWidth N oldRead newRead := by
  have := Nat.min_le_right oldRead newRead
  unfold transitionWidth
  omega

end AutoQ
