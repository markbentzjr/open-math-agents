import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R3.H3.R3.H1

Prove `1 ≤ n.factorization 2`, split the rational abundancy identity across `2`, `A`, and `C`,
and bound the combined odd abundancy product below by `4 / 3`.

Credit: @DPS0340
-/

namespace ProofR3H2R3H3R3H1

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

theorem h1 : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H1 := by
  intro n hpos hprod
  dsimp only
  set A := n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))
  set C := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))
  have ha1 : 1 ≤ n.factorization 2 := one_le_v2 hpos hprod
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hpart : n.primeFactors.erase 2 = A ∪ C := by
    ext p
    simp only [A, C, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun p hpA hpC =>
    (Finset.mem_filter.mp hpC).2.2 (Finset.mem_filter.mp hpA).2.2
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast hprod
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast prod_pf_pow hpos.ne'
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2mem, hpart, Finset.prod_union hdisj, ← mul_assoc] at hratio
  have h2le : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 3 / 2 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 1)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha1)
    norm_num at hinv
    linarith
  have hrest_nn : (0 : ℚ) ≤
      (∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hratio' : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      ((∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹))) = 2 := by
    simpa [mul_assoc] using hratio
  exact ⟨ha1, hratio, by nlinarith only [hratio', h2le, hrest_nn]⟩

end ProofR3H2R3H3R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H1 :=
  ProofR3H2R3H3R3H1.h1
