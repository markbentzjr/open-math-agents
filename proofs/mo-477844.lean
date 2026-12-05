import OMAStatements.S_mo_477844
import Mathlib

namespace OMA.P_mo_477844

open OMA.S_mo_477844

private def two : PrimeIndex := ⟨2, Nat.prime_two⟩

private def twoAt (n : ℕ) : Cut n := ⟨two, by change 2 ≤ n + 2; omega⟩

private theorem nonzeroIsOne (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  have all : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  exact all x h

private theorem oddPrimeIsOne (q : PrimeIndex) (h : q.val ≠ 2) :
    (q.val : ZMod 2) = 1 := by
  apply nonzeroIsOne
  intro hz
  have hmod := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff q.val 2).mp hz)
  rw [q.property.eq_two_or_odd.resolve_left h] at hmod
  contradiction

private theorem atTwo {x : AllResidues} (hx : x ∈ allowed) : x two = 1 := by
  change (∀ p, x p ≠ 0) ∨ _ at hx
  rcases hx with h | ⟨q, hq, heq⟩
  · exact nonzeroIsOne (x two) (h two)
  · exact (heq two).trans (oddPrimeIsOne q hq)

private theorem atTwoStage {n : ℕ} {x : Stage n} (hx : x ∈ allowedAt n) : x (twoAt n) = 1 := by
  change (∀ p, x p ≠ 0) ∨ _ at hx
  rcases hx with h | ⟨q, hq, heq⟩
  · exact nonzeroIsOne (x (twoAt n)) (h (twoAt n))
  · exact (heq (twoAt n)).trans (oddPrimeIsOne q.val hq)

private theorem nonzeroDiff (p : ℕ) (hp : p.Prime) (z : ZMod p)
    (hz : p = 2 → z = 0) : ∃ u v : ZMod p, u ≠ 0 ∧ v ≠ 0 ∧ u - v = z := by
  by_cases heq : p = 2
  · subst p
    exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp [hz rfl]⟩
  · have : NeZero p := ⟨hp.ne_zero⟩
    have : Fact p.Prime := ⟨hp⟩
    by_cases h : z + 1 = 0
    · have htwo : (2 : ZMod p) ≠ 0 := by
        intro hz'
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz'
        exact heq (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le)
      have hz' : z = -1 := eq_neg_iff_add_eq_zero.mpr h
      exact ⟨1, 2, one_ne_zero, htwo, by rw [hz']; ring⟩
    · exact ⟨z + 1, 1, h, one_ne_zero, by ring⟩

private theorem diffs (x : AllResidues) : x ∈ Differences allowed ↔ x two = 0 := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    change u two - v two = 0
    rw [atTwo hu, atTwo hv, sub_self]
  · intro hx
    have hh (p : PrimeIndex) : ∃ u v : ZMod p.val, u ≠ 0 ∧ v ≠ 0 ∧ u - v = x p := by
      apply nonzeroDiff p.val p.property
      intro hp
      have hp' : p = two := Subtype.ext hp
      subst p
      exact hx
    choose u v hu hv huv using hh
    exact ⟨u, Or.inl hu, v, Or.inl hv, funext huv⟩

private theorem diffsAt (n : ℕ) (x : Stage n) :
    x ∈ Differences (allowedAt n) ↔ x (twoAt n) = 0 := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    change u (twoAt n) - v (twoAt n) = 0
    rw [atTwoStage hu, atTwoStage hv, sub_self]
  · intro hx
    have hh (p : Cut n) : ∃ u v : ZMod p.val.val, u ≠ 0 ∧ v ≠ 0 ∧ u - v = x p := by
      apply nonzeroDiff p.val.val p.val.property
      intro hp
      have hp' : p = twoAt n := Subtype.ext (Subtype.ext hp)
      subst p
      exact hx
    choose u v hu hv huv using hh
    exact ⟨u, Or.inl hu, v, Or.inl hv, funext huv⟩

theorem main : ∀ x : AllResidues,
    x ∈ Differences allowed ↔ ∀ n, restrict n x ∈ Differences (allowedAt n) := by
  intro x
  simp only [diffs, diffsAt, restrict, twoAt]
  exact ⟨fun h _ => h, fun h => h 0⟩

end OMA.P_mo_477844

theorem OMA.solution : type_of% @OMA.S_mo_477844.main := OMA.P_mo_477844.main
