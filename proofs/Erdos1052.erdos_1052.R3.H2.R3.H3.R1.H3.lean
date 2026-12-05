import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H3

Deduce `2 ^ a + 1 ∣ n / 2 ^ a` and prove `p % 4 = 3 ∧ Odd e_p ∧ 2 ≤ v_2(1 + p ^ e_p)` on `C`.

Credit: @DPS0340
-/

namespace ProofR3H2R3H3R1H3

private lemma v2_ge_two_of_mod4_odd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnot : ¬ (Even e ∨ p % 4 = 1)) :
    p % 4 = 3 ∧ Odd e ∧ 2 ≤ (1 + p ^ e).factorization 2 := by
  have hp_odd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
  have hp4 : p % 4 = 3 := by omega
  have hodd : Odd e := Nat.not_even_iff_odd.mp (fun he => hnot (Or.inl he))
  obtain ⟨k, rfl⟩ := hodd
  have hpow4 : p ^ (2 * k + 1) % 4 = 3 := by
    have hsq : (p * p) % 4 = 1 := by rw [Nat.mul_mod, hp4]; try norm_num
    rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp4]
    try norm_num
  have h4dvd : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by omega
  have hv2 : 2 ≤ (1 + p ^ (2 * k + 1)).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
  exact ⟨hp4, ⟨k, rfl⟩, hv2⟩

theorem h3 : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H3 := by
  intro n _ hprod ha1
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hprod, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2pow : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have h2mul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow]
  rw [h2mul] at hdvd2n
  have hcop2 : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    rw [Nat.coprime_two_right, Nat.odd_iff]
    obtain ⟨k, hk⟩ := h2p
    omega
  refine ⟨hcop2.dvd_of_dvd_mul_left hdvd2n, fun p hp => ?_⟩
  obtain ⟨hpf, hp2, hnot⟩ := Finset.mem_filter.mp hp
  exact v2_ge_two_of_mod4_odd (Nat.prime_of_mem_primeFactors hpf) hp2 hnot

end ProofR3H2R3H3R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H3 :=
  ProofR3H2R3H3R1H3.h3
