import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H1: the exponent of 5 is one and a prime square other than 4 and 25 divides the non-squarefree odd part

open scoped BigOperators

namespace OMA.P_Erdos1052_sq5a

-- 5 divides n but not 25, so the exponent of 5 is one; the odd part of n is not squarefree, so some prime r
-- has r * r dividing it, and r is neither 2 (the odd part is odd) nor 5 (25 does not divide n).
theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    5 ∣ n → ¬ 2 ≤ n.factorization 5 →
    n.factorization 5 = 1 ∧ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ^ 2 ∣ n := by
  intro n hn hsq h5 he
  have hn0 : n ≠ 0 := hn.2.ne'
  have h51 : 1 ≤ n.factorization 5 :=
    Nat.Prime.factorization_pos_of_dvd (by norm_num : Nat.Prime 5) hn0 h5
  have he1 : n.factorization 5 = 1 := by omega
  refine ⟨he1, ?_⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨r, hr, hrr⟩ := hsq
  have hmn : n / 2 ^ padicValNat 2 n ∣ n :=
    ⟨2 ^ padicValNat 2 n, (Nat.div_mul_cancel pow_padicValNat_dvd).symm⟩
  have hodd : ¬ 2 ∣ n / 2 ^ padicValNat 2 n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hrn : r ^ 2 ∣ n := by rw [pow_two]; exact hrr.trans hmn
  refine ⟨r, hr, ?_, ?_, hrn⟩
  · intro h2
    rw [h2] at hrr
    exact hodd ((dvd_mul_right 2 2).trans hrr)
  · intro h5'
    rw [h5'] at hrn
    have := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hn0).mp hrn
    omega

end OMA.P_Erdos1052_sq5a

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1.H1 :=
  OMA.P_Erdos1052_sq5a.step
