import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R1.H1 := by
  intro k n p hkn hp h
  have hmod : ∀ i : ℕ, (p ^ i ≤ (k + 1) % p ^ i + (n - (k + 1)) % p ^ i ↔ n % p ^ i < (k + 1) % p ^ i) := by
    intro i
    have hq : 0 < p ^ i := pow_pos hp.pos i
    have hn : n = (k + 1) + (n - (k + 1)) := by omega
    have ha := Nat.mod_lt (k + 1) hq
    have hc := Nat.mod_lt (n - (k + 1)) hq
    have key : n % p ^ i = ((k + 1) % p ^ i + (n - (k + 1)) % p ^ i) % p ^ i := by
      conv_lhs => rw [hn]
      exact Nat.add_mod _ _ _
    generalize (k + 1) % p ^ i = a at ha key ⊢
    generalize (n - (k + 1)) % p ^ i = c at hc key ⊢
    generalize p ^ i = q at hq ha hc key ⊢
    by_cases hle : q ≤ a + c
    · have : (a + c) % q = a + c - q := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (a + c) % q = a + c := Nat.mod_eq_of_lt (by omega)
      omega
  have hc : (n.choose (k + 1)).factorization p =
      ((Finset.Ico 1 (Nat.log p n + 1)).filter (fun i => n % p ^ i < (k + 1) % p ^ i)).card := by
    rw [Nat.factorization_choose hp (by omega : k + 1 ≤ n) (Nat.lt_succ_self _)]
    congr 1
    exact Finset.filter_congr (fun i _ => hmod i)
  have hcb : (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card := by
    rw [Nat.centralBinom_eq_two_mul_choose,
      Nat.factorization_choose hp (by omega : n ≤ 2 * n) (Nat.lt_succ_self _)]
    congr 1
    refine Finset.filter_congr (fun i _ => ?_)
    rw [show 2 * n - n = n by omega]
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply, hc, hcb]
  exact h
