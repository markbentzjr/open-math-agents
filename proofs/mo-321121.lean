import OMAStatements.S_mo_321121
import Mathlib

namespace OMA.P_mo_321121

/-- The classical matrix for which Jacobi converges and Gauss-Seidel diverges. -/
def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, -2; 1, 1, 1; 2, 2, 1]

/-- The Gauss-Seidel run `2 ^ k • (1, -1, 0)`. -/
noncomputable def X : ℕ → Fin 3 → ℝ := fun k => ![2 ^ k, -2 ^ k, 0]

lemma diag : ∀ i, A i i ≠ 0 := by
  intro i
  fin_cases i <;> simp [A]

lemma jacobi_step (x : ℕ → Fin 3 → ℝ) (hx : OMA.S_mo_321121.IsJOR A 0 1 x) (k : ℕ) :
    x (k + 1) 0 = -(2 * x k 1 - 2 * x k 2) ∧ x (k + 1) 1 = -(x k 0 + x k 2) ∧
      x (k + 1) 2 = -(2 * x k 0 + 2 * x k 1) := by
  have h0 := hx k 0
  have h1 := hx k 1
  have h2 := hx k 2
  simp [A, Finset.sum_filter, Fin.sum_univ_three] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma jacobi_zero (x : ℕ → Fin 3 → ℝ) (hx : OMA.S_mo_321121.IsJOR A 0 1 x) (k : ℕ) :
    x (k + 3) = 0 := by
  obtain ⟨a0, a1, a2⟩ := jacobi_step x hx k
  obtain ⟨b0, b1, b2⟩ := jacobi_step x hx (k + 1)
  obtain ⟨c0, c1, c2⟩ := jacobi_step x hx (k + 2)
  funext i
  fin_cases i
  · simp only [Pi.zero_apply]
    show x (k + 2 + 1) 0 = 0
    rw [c0, b1, b2, a0, a1, a2]
    ring
  · simp only [Pi.zero_apply]
    show x (k + 2 + 1) 1 = 0
    rw [c1, b0, b2, a0, a1, a2]
    ring
  · simp only [Pi.zero_apply]
    show x (k + 2 + 1) 2 = 0
    rw [c2, b0, b1, a0, a1, a2]
    ring

lemma X_sor : OMA.S_mo_321121.IsSOR A 0 1 X := by
  intro k i
  fin_cases i <;> simp [A, X, Finset.sum_filter, Fin.sum_univ_three, pow_succ] <;> ring

lemma X_div : ¬ ∃ y, Filter.Tendsto X Filter.atTop (nhds y) := by
  rintro ⟨y, hy⟩
  have h0 : Filter.Tendsto (fun k => X k 0) Filter.atTop (nhds (y 0)) :=
    ((continuous_apply 0).tendsto y).comp hy
  have h1 : Filter.Tendsto (fun k => X k 0) Filter.atTop Filter.atTop := by
    simpa [X] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  exact not_tendsto_nhds_of_tendsto_atTop h1 _ h0

end OMA.P_mo_321121

open OMA.P_mo_321121 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321121.main) := by
  intro h
  refine X_div (h 3 A 0 1 diag ?_ X X_sor)
  intro x hx
  refine ⟨0, ?_⟩
  apply tendsto_nhds_of_eventually_eq
  rw [Filter.eventually_atTop]
  refine ⟨3, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact jacobi_zero x hx m
