import OMAReductions.R_Erdos396_erdos_396_R8_H2_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R3.H2 := by
  intro k n p hp hkn hp2k hdiv
  have hk1 : 1 ≤ k := by have := hp.two_le; omega
  have hle2k : k + 1 ≤ 2 * k := by omega
  have hfac_dvd : (k + 1).factorial ∣ (2 * k).factorial := Nat.factorial_dvd_factorial hle2k
  set F := (k + 1).factorial.factorization p
  set G := (2 * k).factorial.factorization p
  have hFG : F ≤ G :=
    Nat.factorization_le_factorization_of_dvd_right hfac_dvd
      (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hG_pos : 1 ≤ G :=
    hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (hp.dvd_factorial.mpr hp2k)
  have hpow2 : p ^ (2 * G) ∣ (2 * k).factorial ^ 2 := by
    have hG_dvd : p ^ G ∣ (2 * k).factorial :=
      (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).2 le_rfl
    have hsq := pow_dvd_pow_of_dvd hG_dvd 2
    simpa [← pow_mul, mul_comm] using hsq
  have hstable : p ^ (F + 1) ∣ n + 1 :=
    ((Nat.pow_dvd_pow p (by omega : F + 1 ≤ 2 * G)).trans hpow2).trans hdiv
  have hwin : (Nat.descFactorial n (k + 1)).factorization p = F := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun i hi => by
        have := Finset.mem_range.mp hi; omega)]
    have hfac_prod : (k + 1).factorial = ∏ i ∈ Finset.range (k + 1), (i + 1) :=
      Nat.factorial_eq_prod_range_add_one (k + 1)
    change ∑ i ∈ Finset.range (k + 1), (n - i).factorization p = (k + 1).factorial.factorization p
    rw [hfac_prod, Nat.factorization_prod_apply (fun i _ => by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hni_ne : n - i ≠ 0 := by omega
    have hi_ne : i + 1 ≠ 0 := by omega
    set v := (i + 1).factorization p
    have hv_le : v ≤ F :=
      Nat.factorization_le_factorization_of_dvd_right (Nat.dvd_factorial (by omega) (by omega))
        hi_ne (Nat.factorial_ne_zero _)
    have hps : p ^ (v + 1) ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hstable
    have hpi : p ^ v ∣ i + 1 := (hp.pow_dvd_iff_le_factorization hi_ne).2 le_rfl
    have hpi_not : ¬ p ^ (v + 1) ∣ i + 1 := by
      rw [hp.pow_dvd_iff_le_factorization hi_ne]; omega
    have hsplit : (n - i) + (i + 1) = n + 1 := by omega
    have hpni : p ^ v ∣ n - i := by
      have hsum : p ^ v ∣ (n - i) + (i + 1) := by
        rw [hsplit]; exact (Nat.pow_dvd_pow p (Nat.le_succ v)).trans hps
      exact (Nat.dvd_add_iff_left hpi).2 hsum
    have hpni_not : ¬ p ^ (v + 1) ∣ n - i := by
      intro h
      apply hpi_not
      rw [← hsplit] at hps
      exact (Nat.dvd_add_iff_right h).2 hps
    have hlow := (hp.pow_dvd_iff_le_factorization hni_ne).1 hpni
    have hup : ¬ v + 1 ≤ (n - i).factorization p := fun h =>
      hpni_not ((hp.pow_dvd_iff_le_factorization hni_ne).2 h)
    omega
  have hdesc_eq : Nat.descFactorial n (k + 1) = (k + 1).factorial * Nat.choose n (k + 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hch_ne : Nat.choose n (k + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hsplit_fac :
      (Nat.descFactorial n (k + 1)).factorization p =
        F + (Nat.choose n (k + 1)).factorization p := by
    rw [hdesc_eq, Nat.factorization_mul (Nat.factorial_ne_zero _) hch_ne]
    rfl
  constructor
  · omega
  · have hsup : p ^ F ∣ Nat.centralBinom n :=
      ((Nat.pow_dvd_pow p (Nat.le_succ F)).trans hstable).trans (Nat.succ_dvd_centralBinom n)
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').1 hsup
