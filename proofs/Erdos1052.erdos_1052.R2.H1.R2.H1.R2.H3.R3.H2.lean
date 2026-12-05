import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H3.R3.H2

1. Split `∑_{q ∈ R} v_2(1 + q ^ e_q)` into `q % 4 = 3 ∧ Odd e_q` (each `≥ 2`) and the rest (`≥ 1`).
2. Cancel `2 ^ (a + 1)` from `(∏ p ∈ S, ordCompl[2] (1 + p)) ∣ 2 * n = 2 ^ (a + 1) * c * ∏ p ∈ S, p`.

Credit: @DPS0340
-/

namespace ProofR2H1R2H1R2H3R3H2

private lemma prod_eq_2n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  exact hsum

private lemma prod_pf_pow {n : ℕ} (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.factorization_prod_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma odd_count_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
      n.factorization 2 + 1 := by
  have hpos : 0 < n := hn.2
  have hsum := prod_eq_2n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let O := n.primeFactors.erase 2
  have hO_eq : O = S ∪ R := by
    ext p
    simp only [O, S, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun p hpS hpR =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hcard : S.card + R.card = O.card := by
    rw [hO_eq, Finset.card_union_of_disjoint hdisj]
  have htwo_dvd_O : 2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hpO => by
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpO
      have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
      exact (odd_one.add_odd hodd.pow).two_dvd
  have hO_dvd_all : (∏ p ∈ O, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset O n.primeFactors _ (Finset.erase_subset 2 _)
  have hpow_dvd : 2 ^ O.card ∣ 2 * n := htwo_dvd_O.trans hO_dvd_all
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide))
    (mul_ne_zero (by decide) hpos.ne')).mpr hpow_dvd 2
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  change S.card + R.card ≤ n.factorization 2 + 1
  omega

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R3.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro ha3 hsumRS hgeR hgeS hR3
  have hn0 : n ≠ 0 := hn.2.ne'
  have hR_bound : (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card ≤
      ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
    have hsplitR := (Finset.sum_filter_add_sum_filter_not R
      (fun q => q % 4 = 3 ∧ Odd (n.factorization q))
      (fun q => (1 + q ^ n.factorization q).factorization 2)).symm
    have hcardR := Finset.card_filter_add_card_filter_not (s := R)
      (fun q => q % 4 = 3 ∧ Odd (n.factorization q))
    have hR3_le : 2 * (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card ≤
        ∑ q ∈ R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q)),
          (1 + q ^ n.factorization q).factorization 2 := by
      calc 2 * (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card
          = ∑ _q ∈ R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q)), 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun q hq => by
            obtain ⟨hqR, hq4, hqodd⟩ := Finset.mem_filter.mp hq
            exact hR3 q hqR hq4 hqodd
    have hRnot_le : (R.filter (fun q => ¬ (q % 4 = 3 ∧ Odd (n.factorization q)))).card ≤
        ∑ q ∈ R.filter (fun q => ¬ (q % 4 = 3 ∧ Odd (n.factorization q))),
          (1 + q ^ n.factorization q).factorization 2 := by
      calc (R.filter (fun q => ¬ (q % 4 = 3 ∧ Odd (n.factorization q)))).card
          = ∑ _q ∈ R.filter (fun q => ¬ (q % 4 = 3 ∧ Odd (n.factorization q))), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun q hq => hgeR q (Finset.mem_filter.mp hq).1
    omega
  have hS_le : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hgeS
  have hRwt : (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      n.factorization 2 + 1 := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun p hpR hpS =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hd_S : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ 2 * n := by
    have h1 : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ ∏ p ∈ S, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.ordCompl_dvd (1 + p) 2
    have h2 : ∏ p ∈ S, (1 + p) = ∏ p ∈ S, (1 + p ^ n.factorization p) :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [h2] at h1
    exact h1.trans ((Finset.prod_dvd_prod_of_subset S n.primeFactors _ hSsub).trans (by rw [prod_eq_2n hn]))
  have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
    conv_lhs => rw [← prod_pf_pow hn0]
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisj]
    have hS1 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hS1, pow_succ]
    ring
  rw [h2n_eq] at hd_S
  have hcop : (∏ p ∈ S, ordCompl[2] (1 + p)).Coprime (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_prod_left_iff.mpr fun p _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0))).symm
  exact ⟨hRwt, hcop.dvd_of_dvd_mul_left hd_S⟩

end ProofR2H1R2H1R2H3R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R3.H2 :=
  ProofR2H1R2H1R2H3R3H2.h2
