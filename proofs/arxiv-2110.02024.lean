import OMAStatements.S_arxiv_2110_02024
import Mathlib

/-!
# arXiv 2110.02024: an alternating sign matrix whose finite order no permutation matrix has

The `6 × 6` alternating sign matrix `A` below satisfies `A⁴ ≠ 1` and `A⁸ = 1`, so it has order
`8`. A permutation of `Fin 6` has cycle lengths between `2` and `6`, so its order (the lcm of its
cycle type) divides `60`. The order of its permutation matrix divides the order of the
permutation (`Matrix.permMatrixHom σ⁻¹ = σ.permMatrix`), and `8 ∤ 60`.
-/

namespace OMA.P2110_02024

open OMA.S_arxiv_2110_02024

/-- An ASM of order 8. -/
def A : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 1, -1, 1, 0, 0;
    0, 0, 1, -1, 1, 0; 0, 0, 0, 1, 0, 0]

/-- `A ^ 2`. -/
def B : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 1, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; -1, 1, 0, 1, 0, 0;
    1, -1, 2, -2, 1, 0; 0, 1, -1, 1, 0, 0]

/-- `A ^ 4`. -/
def C : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 1, 0, 1, 0, 0; 0, 0, 0, 1, 0, 0; 0, 1, -1, 1, 0, 0; 0, 1, 0, 0, 0, 0;
    2, -3, 2, -3, 1, 2; 0, 1, 0, 1, 0, -1]

lemma isASM_A : IsASM A := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [A]
  · intro i; fin_cases i <;> simp [A, Fin.sum_univ_succ]
  · intro j; fin_cases j <;> simp [A, Fin.sum_univ_succ]
  · intro i k; fin_cases i <;> fin_cases k <;> decide
  · intro j k; fin_cases j <;> fin_cases k <;> decide

lemma A_sq : A ^ 2 = B := by
  rw [sq]; unfold A B; decide

lemma A_pow4 : A ^ 4 = C := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, A_sq, sq]; unfold B C; decide

lemma A_pow8 : A ^ 8 = 1 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, A_pow4, sq]; unfold C; decide

lemma A_pow4_ne : A ^ 4 ≠ 1 := by
  rw [A_pow4]; unfold C; decide

lemma orderOf_A : orderOf A = 8 := by
  have h := orderOf_eq_prime_pow (p := 2) (n := 2) (x := A)
    (by rw [show 2 ^ 2 = 4 from rfl]; exact A_pow4_ne)
    (by rw [show 2 ^ (2 + 1) = 8 from rfl]; exact A_pow8)
  simpa using h

lemma orderOf_perm_dvd (σ : Equiv.Perm (Fin 6)) : orderOf σ ∣ 60 := by
  rw [← σ.lcm_cycleType]
  apply Multiset.lcm_dvd.2
  intro b hb
  have h2 := σ.two_le_of_mem_cycleType hb
  have h6 : b ≤ 6 := le_trans (Multiset.le_sum_of_mem hb) (by simpa using σ.sum_cycleType_le)
  interval_cases b <;> norm_num

lemma orderOf_permMatrix_dvd (σ : Equiv.Perm (Fin 6)) :
    orderOf (σ.permMatrix ℤ) ∣ orderOf σ := by
  have e : σ.permMatrix ℤ = Matrix.permMatrixHom (n := Fin 6) (R := ℤ) σ⁻¹ := by
    rw [Matrix.permMatrixHom_apply, inv_inv]
  rw [e, ← orderOf_inv σ]
  exact orderOf_map_dvd _ _

theorem main' :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsASM A ∧ IsOfFinOrder A ∧
      ∀ σ : Equiv.Perm (Fin n), orderOf (σ.permMatrix ℤ) ≠ orderOf A := by
  refine ⟨6, A, isASM_A, isOfFinOrder_iff_pow_eq_one.2 ⟨8, by norm_num, A_pow8⟩, ?_⟩
  intro σ h
  rw [orderOf_A] at h
  have h1 := orderOf_permMatrix_dvd σ
  rw [h] at h1
  have := h1.trans (orderOf_perm_dvd σ)
  norm_num at this

end OMA.P2110_02024

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_02024.main := OMA.P2110_02024.main'
