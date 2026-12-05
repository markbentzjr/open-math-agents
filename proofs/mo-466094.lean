import OMAStatements.S_mo_466094
import Mathlib

open OMA.S_mo_466094

lemma S2_466094_ball4 : ball 2 4 = Finset.univ := by decide +kernel

lemma S2_466094_ball (k : ℕ) (hk : 4 ≤ k) : ball 2 k = Finset.univ := by
  induction k, hk using Nat.le_induction with
  | base => exact S2_466094_ball4
  | succ n _ ih =>
    rw [ball, ih]
    exact Finset.eq_univ_of_forall fun x => Finset.mem_union_left _ (Finset.mem_univ x)

theorem OMA.solution : type_of% @OMA.S_mo_466094.main := by
  intro k
  rcases lt_or_ge k 5 with hk | hk
  · interval_cases k
    · rw [show (sphere 2 0).card = 1 by decide +kernel]
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · rw [show (sphere 2 1).card = 2 by decide +kernel]
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · rw [show (sphere 2 2).card = 2 by decide +kernel]
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · rw [show (sphere 2 3).card = 2 by decide +kernel]
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · rw [show (sphere 2 4).card = 1 by decide +kernel]
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  · have hs : sphere 2 k = ∅ := by
      rw [sphere, if_neg (by omega), S2_466094_ball k (by omega), S2_466094_ball (k - 1) (by omega)]
      simp
    rw [hs, Finset.card_empty]
    have h0 : k ≠ 0 := by omega
    have h1 : 1 ≠ k := by omega
    have h2 : k ≠ 2 := by omega
    have h3 : k ≠ 3 := by omega
    have h4 : k ≠ 4 := by omega
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow, h0, h1, h2, h3, h4]
