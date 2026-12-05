import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H3

Cancel `1 + q ^ e_q` from `∏_{p ∈ n.primeFactors} (1 + p ^ e_p) = 2 * n` by coprimality with `q ^ e_q`.

Credit: @DPS0340
-/

namespace ProofR3H2R3H3R2H3

theorem h3 : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H3 := by
  intro n _ hprod ha1 q hq
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hqdvd_2n : q ^ n.factorization q ∣ 2 * n :=
    (Nat.ordProj_dvd n q).trans (dvd_mul_left n 2)
  rw [← hprod, ← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ hq] at hqdvd_2n
  have hrearr : (1 + 2 ^ n.factorization 2) *
      ((1 + q ^ n.factorization q) * ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) =
      (1 + q ^ n.factorization q) *
      ((1 + 2 ^ n.factorization 2) * ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) := by
    ring
  rw [hrearr] at hqdvd_2n
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
    simpa [add_comm] using Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q ^ n.factorization q))
  exact hcop.dvd_of_dvd_mul_left hqdvd_2n

end ProofR3H2R3H3R2H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H3 :=
  ProofR3H2R3H3R2H3.h3
