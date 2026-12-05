import AutoQ.Safety

/-!
Transitive closure of the inherited per-step prefix invariant. This is not an
operational failure/recovery model: `step` is supplied by the Paxos backend.
-/
namespace AutoQ

def Prefix {α : Type} (xs ys : List α) : Prop := ∃ tail, ys = xs ++ tail

theorem prefix_refl {α : Type} (xs : List α) : Prefix xs xs := ⟨[], by simp⟩

theorem prefix_trans {α : Type} {xs ys zs : List α}
    (hxy : Prefix xs ys) (hyz : Prefix ys zs) : Prefix xs zs := by
  obtain ⟨a, rfl⟩ := hxy
  obtain ⟨b, rfl⟩ := hyz
  exact ⟨a ++ b, by simp [List.append_assoc]⟩

theorem prefix_length {α : Type} {xs ys : List α} (h : Prefix xs ys) :
    xs.length ≤ ys.length := by
  obtain ⟨tail, rfl⟩ := h
  simp

structure PrefixHistory (α : Type) where
  prefixAt : Nat → List α
  step : ∀ t, Prefix (prefixAt t) (prefixAt (t + 1))

theorem history_preserves_prefix {α : Type} (h : PrefixHistory α)
    {s t : Nat} (hst : s ≤ t) : Prefix (h.prefixAt s) (h.prefixAt t) := by
  induction t with
  | zero =>
    have heq : s = 0 := by omega
    subst s
    exact prefix_refl _
  | succ t ih =>
    by_cases heq : s = t + 1
    · subst s; exact prefix_refl _
    · exact prefix_trans (ih (by omega)) (h.step t)

theorem restart_does_not_weaken_freshness {α : Type} (h : PrefixHistory α)
    {external attempt returned : Nat} (later : external ≤ attempt)
    (fresh : (h.prefixAt attempt).length ≤ returned) :
    (h.prefixAt external).length ≤ returned :=
  Nat.le_trans (prefix_length (history_preserves_prefix h later)) fresh

end AutoQ
