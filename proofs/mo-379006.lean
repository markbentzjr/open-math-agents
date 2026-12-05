import OMAStatements.S_mo_379006
import Mathlib

open OMA.S_mo_379006

def s1q0 : Equiv.Perm (Fin 3) := ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩
def s1q1 : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
def s1q2 : Equiv.Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩
def s1q3 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
def s1q4 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
def s1q5 : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
theorem s1_univ3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {s1q0, s1q1, s1q2, s1q3, s1q4, s1q5} := by decide +kernel

theorem s1_core (D00 D01 D10 U01 U02 U12 L10 L20 L21 r01 r02 r10 r20 : ℝ) (h00 : D00 = 0)
    (h01 : D00 * U01 + D01 = r01) (h02 : D00 * U02 + D01 * U12 = r02)
    (h10 : L10 * D00 + D10 = r10) (h20 : L20 * D00 + L21 * D10 = r20)
    (hp : (r01 = 1 ∧ r02 = 0 ∧ r10 = 0 ∧ r20 = 1) ∨ (r01 = 0 ∧ r02 = 1 ∧ r10 = 1 ∧ r20 = 0)) :
    False := by
  subst h00
  rcases hp with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · have : D10 = 0 := by linarith
    subst this; linarith
  · have : D01 = 0 := by linarith
    subst this; linarith

theorem OMA.solution : type_of% @OMA.S_mo_379006.main := by
  refine ⟨by simp [A, Matrix.det_fin_three], ?_⟩
  rintro ⟨σ, L, D, U, hL1, hL0, hU1, hU0, ⟨hD02, hD20, -⟩, h⟩
  have hX : ∀ i j, (L * D * U) i j = (σ.permMatrix ℝ * A * (σ.permMatrix ℝ).transpose) i j :=
    fun i j => (congrFun (congrFun h i) j).symm
  have l01 := hL0 0 1 (by decide)
  have l02 := hL0 0 2 (by decide)
  have l12 := hL0 1 2 (by decide)
  have u10 := hU0 1 0 (by decide)
  have u20 := hU0 2 0 (by decide)
  have u21 := hU0 2 1 (by decide)
  have e00 := hX 0 0
  have e01 := hX 0 1
  have e02 := hX 0 2
  have e10 := hX 1 0
  have e20 := hX 2 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hL1, hU1, l01, l02, l12, u10, u20, u21,
    hD02, hD20, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] at e00 e01 e02 e10 e20
  have hmem : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))) := Finset.mem_univ σ
  rw [s1_univ3] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [s1q0, s1q1, s1q2, s1q3, s1q4, s1q5, A, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Matrix.transpose_apply] at e00 e01 e02 e10 e20 <;>
  exact s1_core _ _ _ _ _ _ _ _ _ _ _ _ _ e00 e01 e02 e10 e20 (by norm_num)
