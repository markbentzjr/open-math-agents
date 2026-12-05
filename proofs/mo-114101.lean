import OMAStatements.S_mo_114101
import Mathlib

noncomputable section
open Finset OMA.S_mo_114101

def Z1 (i j : Fin 256) : Fin 256 :=
  ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow (n := 8) i.isLt j.isLt⟩

def Z2 (i : Fin 256) : Fin 256 ≃ Fin 256 :=
  have twice : Function.Involutive (Z1 i) := by
    intro j
    apply Fin.ext
    change i.val ^^^ (i.val ^^^ j.val) = j.val
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  ⟨Z1 i, Z1 i, twice, twice⟩

def Z3 (i : Fin 256) (l : Fin 8) : ℚ :=
  if i.val.testBit l.val then -1 else 1

def Z4 (i : Fin 256) : ℚ := ∏ l : Fin 8, Z3 i l
lemma Z5 (i j : Fin 256) (l : Fin 8) :
    Z3 i l * Z3 j l = Z3 (Z1 i j) l := by
  simp only [Z3, Z1, Nat.testBit_xor]
  cases i.val.testBit l.val <;> cases j.val.testBit l.val <;> norm_num [Bool.xor]
lemma Z6 (i j : Fin 256) :
    Z4 i * Z4 j = Z4 (Z1 i j) := by
  simp only [Z4, ← Finset.prod_mul_distrib, Z5]

def row (j : Fin 256) : ℚ :=
  (∑ T ∈ (univ : Finset (Fin 8)).powersetCard 2, ∏ l ∈ T, (1-Z3 j l/4))⁻¹

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
lemma Z7 : (∑ j : Fin 256, row j * Z4 j) < 0 := by
  decide +kernel

def Z8 (i : Fin 256) (l : Fin 8) : ℝ := (Z3 i l : ℝ)/2

def Z9 (i : Fin 256) : ℝ := Z4 i
lemma Z10 (i j : Fin 256) :
    cauchy 2 Z8 i j = (row (Z1 i j) : ℝ) := by
  unfold cauchy elementary row
  push_cast
  apply congrArg Inv.inv
  apply sum_congr rfl
  intro T _
  apply prod_congr rfl
  intro l _
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Z5 i j l)
  push_cast at h
  rw [← h]
  unfold Z8
  ring

def Z11 : ℝ := ∑ j : Fin 256, (row j : ℝ) * Z9 j
lemma Z12 (i : Fin 256) :
    Z9 i * (∑ j : Fin 256, cauchy 2 Z8 i j * Z9 j) = Z11 := by
  rw [mul_sum]
  calc
    _ = ∑ j : Fin 256, (row (Z1 i j) : ℝ) * Z9 (Z1 i j) := by
      apply sum_congr rfl
      intro j _
      have hw := congrArg (fun q : ℚ => (q : ℝ)) (Z6 i j)
      push_cast at hw
      simp only [Z10, Z9]
      rw [← hw]
      ring
    _ = Z11 := (Z2 i).sum_comp (fun j => (row j : ℝ) * Z9 j)
lemma Z13 : type_of% @OMA.S_mo_114101.main := by
  refine ⟨256, 8, 2, Z8, by decide, by decide, by decide, ?_, ?_⟩
  · intro i l
    unfold Z8 Z3
    split <;> norm_num
  · intro h
    have quadratic := h.dotProduct_mulVec_nonneg Z9
    simp only [dotProduct, Matrix.mulVec, star_trivial, Z12, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at quadratic
    have he : Z11 < 0 := by
      have cast : ((∑ j : Fin 256, row j * Z4 j : ℚ) : ℝ) < 0 := by
        exact_mod_cast Z7
      simpa [Z11, Z9] using cast
    have hp : (0 : ℝ) < ((256 : ℕ) : ℝ) := by norm_num
    exact (not_lt_of_ge quadratic) (mul_neg_of_pos_of_neg hp he)
theorem OMA.solution : type_of% @OMA.S_mo_114101.main :=
  Z13