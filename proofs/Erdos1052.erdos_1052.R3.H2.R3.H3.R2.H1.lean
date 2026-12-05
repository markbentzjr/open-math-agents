import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H1

Prove `1 ≤ n.factorization 2` and `p % 4 = 3 ∧ Odd e_p ∧ 2 ≤ v_2(1 + p ^ e_p)` on `C`.

Credit: @DPS0340
-/

namespace ProofR3H2R3H3R2H1

private lemma prod_pf_pow {n : ℕ} (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.factorization_prod_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma one_le_v2 {n : ℕ} (hpos : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    1 ≤ n.factorization 2 := by
  by_contra h0
  have hf2 : n.factorization 2 = 0 := by omega
  have h2_not_dvd : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have h2_not_pf : 2 ∉ n.primeFactors := fun h => h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hne1 : n ≠ 1 := by
    rintro rfl
    simp at hprod
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    calc
      n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_ne2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
        obtain ⟨t, ht⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne2).pow
          (n := n.factorization p)
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨t + 1, by omega⟩
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  rw [hprod, hv_rhs] at hv_lhs
  have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hcard_eq1 : n.primeFactors.card = 1 := by omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (prod_pf_pow hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hprod
  omega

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

theorem h1 : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H1 := by
  intro n hpos hprod
  refine ⟨one_le_v2 hpos hprod, fun p hp => ?_⟩
  obtain ⟨hpf, hp2, hnot⟩ := Finset.mem_filter.mp hp
  exact v2_ge_two_of_mod4_odd (Nat.prime_of_mem_primeFactors hpf) hp2 hnot

end ProofR3H2R3H3R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H1 :=
  ProofR3H2R3H3R2H1.h1
