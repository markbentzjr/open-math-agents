import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R4
import Mathlib

open Finset

private lemma no_carry_of_small_digits {p q : ℕ} (hp : p.Prime)
    (hsmall : ∀ d : ℕ, 2 * ((q / p ^ d) % p) < p) :
    ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => rw [pow_zero, Nat.mod_one]; decide
  | succ j ih =>
    have hd : 2 * ((q / p ^ j) % p) + 1 ≤ p := hsmall j
    rw [pow_succ, Nat.mod_mul]
    have hmul : p ^ j * (2 * ((q / p ^ j) % p)) + p ^ j ≤ p ^ j * p := by
      calc p ^ j * (2 * ((q / p ^ j) % p)) + p ^ j
          = p ^ j * (2 * ((q / p ^ j) % p) + 1) := by ring
        _ ≤ p ^ j * p := Nat.mul_le_mul_left _ hd
    have hlin : 2 * (q % p ^ j + p ^ j * ((q / p ^ j) % p)) =
        2 * (q % p ^ j) + p ^ j * (2 * ((q / p ^ j) % p)) := by ring
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R4.H1 := by
  intro p q i hp hi hdvd
  have hex_d : ∃ d : ℕ, p ≤ 2 * ((q / p ^ d) % p) := by
    by_contra! hsmall
    have hnc := no_carry_of_small_digits hp hsmall
    have hpos : 1 ≤ q.centralBinom.factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q)).mp hdvd
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
    have hc := (Finset.mem_filter.mp hj).2
    have hlt := hnc j
    omega
  obtain ⟨d, hd⟩ := hex_d
  refine ⟨d + 1, ?_⟩
  have hdiv_p : (p * q + i) / p = q := by
    rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi, add_zero]
  have hdiv_pow : (p * q + i) / p ^ (d + 1) = q / p ^ d := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv_p]
  rw [hdiv_pow]
  exact hd
