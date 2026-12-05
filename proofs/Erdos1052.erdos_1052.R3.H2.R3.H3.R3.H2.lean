import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R3.H3.R3.H2

Since `1 < 1 + 2 ^ (-a)` and both `A` and `C` abundancy products are `≥ 1`, each product and their
product are strictly less than `2`.

Credit: @DPS0340
-/

namespace ProofR3H2R3H3R3H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H2 := by
  intro n _ _
  dsimp only
  set A := n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))
  set C := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))
  intro hrat
  have hpos_inv : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  have hA_ge1 : (1 : ℚ) ≤ ∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.one_le_prod fun p _ => by
      have : (0 : ℚ) ≤ ((p : ℚ) ^ n.factorization p)⁻¹ := by positivity
      linarith
  have hC_ge1 : (1 : ℚ) ≤ ∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.one_le_prod fun p _ => by
      have : (0 : ℚ) ≤ ((p : ℚ) ^ n.factorization p)⁻¹ := by positivity
      linarith
  have hrat' : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      ((∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹))) = 2 := by
    simpa [mul_assoc] using hrat
  have hprod_pos : (0 : ℚ) <
      (∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) := by nlinarith
  have hlt2 : (∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 := by
    nlinarith only [hrat', hpos_inv, hprod_pos]
  exact ⟨hlt2, by nlinarith only [hlt2, hA_ge1, hC_ge1], by nlinarith only [hlt2, hA_ge1, hC_ge1]⟩

end ProofR3H2R3H3R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H2 :=
  ProofR3H2R3H3R3H2.h2
