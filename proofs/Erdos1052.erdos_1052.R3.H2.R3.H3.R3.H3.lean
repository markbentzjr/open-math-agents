import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R3.H3.R3.H3

From the 2-adic valuation of `∏ (1 + p ^ e_p) = 2 * n`, both `A.card` and `∑ p ∈ C, v_2(1 + p ^ e_p)`
are bounded above by `n.factorization 2 + 1`.

Credit: @DPS0340
-/

namespace ProofR3H2R3H3R3H3

theorem h3 : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H3 := by
  intro n hpos hprod ha1
  set A := n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))
  set C := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hpart : n.primeFactors.erase 2 = A ∪ C := by
    ext p
    simp only [A, C, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun p hpA hpC =>
    (Finset.mem_filter.mp hpC).2.2 (Finset.mem_filter.mp hpA).2.2
  have hv := congrArg (fun m : ℕ => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ h2mem] at hv
  have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  rw [hodd2, zero_add, hpart, Finset.sum_union hdisj] at hv
  have hA_le : A.card ≤ ∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2 := by
    calc A.card = ∑ _p ∈ A, 1 := by simp
      _ ≤ ∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
          obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
            (n := n.factorization p)
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  exact ⟨by omega, by omega⟩

end ProofR3H2R3H3R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H3 :=
  ProofR3H2R3H3R3H3.h3
