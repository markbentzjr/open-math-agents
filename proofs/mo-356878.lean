import OMAStatements.S_mo_356878
import Mathlib

namespace OMA.P356878

open OMA.S_mo_356878

/-- The number of inversions of a permutation of five points. -/
def inv (σ : Equiv.Perm (Fin 5)) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

set_option maxRecDepth 100000 in
theorem inv_step : ∀ σ : Equiv.Perm (Fin 5), ∀ a : Fin 4, inv (gen 4 a * σ) ≤ inv σ + 1 := by
  decide +kernel

theorem inv_one : inv 1 = 0 := by decide

theorem inv_le_length : ∀ l : List (Fin 4), inv (wordProd 4 l) ≤ l.length := by
  intro l
  induction l with
  | nil => simp [wordProd, inv_one]
  | cons a l ih =>
    have : wordProd 4 (a :: l) = gen 4 a * wordProd 4 l := by
      simp [wordProd, List.map_cons, List.prod_cons]
    rw [this, List.length_cons]
    exact (inv_step _ a).trans (Nat.add_le_add_right ih 1)

theorem reduced_of_inv (l : List (Fin 4)) (h : inv (wordProd 4 l) = l.length) :
    IsReducedWord 4 l := by
  unfold IsReducedWord coxLength
  apply le_antisymm
  · exact Nat.sInf_le ⟨l, rfl, rfl⟩
  · apply le_csInf (⟨l.length, l, rfl, rfl⟩ : Set.Nonempty {m | ∃ l2 : List (Fin 4), l2.length = m ∧ wordProd 4 l2 = wordProd 4 l})
    rintro m ⟨l', hl', hw⟩
    rw [← h, ← hw, ← hl']
    exact inv_le_length l'

/-- The reduced word `s1 s2 s3 s1 s4 s2 s1` from the comment, with generators indexed from 0. -/
def y : List (Fin 4) := [0, 1, 2, 0, 3, 1, 0]

theorem y_reduced : IsReducedWord 4 y := reduced_of_inv y (by decide)

theorem w_reduced : IsReducedWord 4 (y.eraseIdx 3) := reduced_of_inv _ (by decide)

end OMA.P356878

open OMA.P356878 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356878.main) := by
  intro h
  rcases (h 4 y y_reduced 3 (by decide)).mp w_reduced with h1 | h1
  · exact h1 0 (by decide) (by decide) (by decide)
  · exact h1 6 (by decide) (by decide) (by decide)
