import OMAStatements.S_mo_286132
import Mathlib

namespace OMA.P286132

open OMA.S_mo_286132

/-- Position of `(i, a)` in the row order `3 i + a`. -/
def idx (r : Fin 3 × Fin 3) : ℕ := 3 * r.1.val + r.2.val

/-- Upper-triangle positions of the ones of the 0/1 matrix `A`. -/
def ones : List (ℕ × ℕ) :=
  [(0,0),(0,5),(0,7),(1,1),(1,3),(1,5),(2,2),(2,6),(2,7),(3,3),(3,8),(4,4),(4,6),(4,8),
   (5,5),(6,6),(7,7),(8,8)]

/-- The symmetric 0/1 matrix `A`. -/
def A (r s : Fin 3 × Fin 3) : ℕ :=
  if (idx r, idx s) ∈ ones ∨ (idx s, idx r) ∈ ones then 1 else 0

/-- The counterexample `X = A / 3`. -/
noncomputable def X : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun r s => (A r s : ℝ) / 3

lemma X_apply (r s : Fin 3 × Fin 3) : X r s = (A r s : ℝ) / 3 := rfl

lemma A1 : ∀ i : Fin 3, ∑ k, A (i, k) (i, k) = 3 := by decide
lemma A2 : ∀ i a b : Fin 3, a ≠ b → A (i, a) (i, b) = 0 := by decide
lemma A3 : ∀ i j : Fin 3, i ≠ j → ∀ k, A (i, k) (j, k) = 0 := by decide
lemma A4 : ∀ i j : Fin 3, i ≠ j → ∑ k, ∑ m, A (i, k) (j, m) = 3 := by decide
lemma A5 : ∀ i j p : Fin 3, ∑ k, A (i, j) (k, j) = ∑ k, A (i, j) (k, p) := by decide
lemma A6 : ∀ r s : Fin 3 × Fin 3, A r s = A s r := by decide

lemma X_eqs : ListedEquations 3 X := by
  refine ⟨fun i => ?_, fun i a b h => ?_, fun i j h k => ?_, fun i j h => ?_,
    fun i j _ p => ?_, ?_⟩
  · simp only [X_apply, ← Finset.sum_div, ← Nat.cast_sum, A1 i]; norm_num
  · simp [X_apply, A2 i a b h]
  · simp [X_apply, A3 i j h k]
  · simp only [X_apply, ← Finset.sum_div, ← Nat.cast_sum, A4 i j h]; norm_num
  · simp only [X_apply, ← Finset.sum_div, ← Nat.cast_sum, A5 i j p]
  · ext r s
    simp [Matrix.transpose_apply, X_apply, A6 r s]

/-- The separating functional. -/
def f (Y : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) : ℝ := Y (0, 0) (1, 2) - Y (1, 2) (2, 1)

lemma f_lin : IsLinearMap ℝ f :=
  ⟨fun x y => by simp only [f, Matrix.add_apply]; ring,
   fun c x => by simp only [f, Matrix.smul_apply, smul_eq_mul]; ring⟩

lemma key : ∀ x : Fin 3, x ≠ 0 → x ≠ 2 → x = 1 := by decide

lemma range_sub : Set.range (permPoint 3) ⊆ {Y | f Y ≤ 0} := by
  rintro _ ⟨σ, rfl⟩
  simp only [Set.mem_setOf_eq, f, permPoint, Matrix.of_apply]
  by_cases h : σ 0 = 0 ∧ σ 1 = 2
  · have h2 : σ 2 = 1 := key _
      (fun he => absurd (σ.injective (he.trans h.1.symm)) (by decide))
      (fun he => absurd (σ.injective (he.trans h.2.symm)) (by decide))
    simp [h.1, h.2, h2]
  · rw [if_neg h]
    split_ifs <;> norm_num

lemma X_not_mem : X ∉ convexHull ℝ (Set.range (permPoint 3)) := by
  intro hX
  have := convexHull_min range_sub (convex_halfSpace_le f_lin 0) hX
  simp only [Set.mem_setOf_eq, f, X_apply] at this
  have e1 : A (0, 0) (1, 2) = 1 := by decide
  have e2 : A (1, 2) (2, 1) = 0 := by decide
  rw [e1, e2] at this
  norm_num at this

end OMA.P286132

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286132.main) := by
  intro h
  exact OMA.P286132.X_not_mem (h 3 OMA.P286132.X OMA.P286132.X_eqs)
