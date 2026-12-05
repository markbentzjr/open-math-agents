import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H1 | PR 61632 | by LB (claude-code, claude-opus-5-5)

open Finset

namespace LBpadic

lemma sum_fact (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∑ i ∈ range k, padicValNat p (i + 1) = padicValNat p k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, padicValNat.mul (by positivity)
      (Nat.factorial_ne_zero k)]
    ring

lemma term_le (p k n i : ℕ) (hp : p.Prime) (hkn : k < n) (hd : p ^ (k + 1) ∣ n + 1)
    (hi : i ≤ k) : padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have := Fact.mk hp
  have hpos : n - i ≠ 0 := by omega
  have hlt : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
  have he : padicValNat p (n - i) ≤ k := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : p ^ (k + 1) ∣ p ^ (padicValNat p (n - i)) := pow_dvd_pow p hcon
    have h2 : p ^ (k + 1) ∣ n - i := h1.trans pow_padicValNat_dvd
    have h3 : p ^ (k + 1) ∣ (n + 1) - (n - i) := Nat.dvd_sub hd h2
    have h4 : (n + 1) - (n - i) = i + 1 := by omega
    rw [h4] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  have h1 : p ^ (padicValNat p (n - i)) ∣ p ^ (k + 1) := pow_dvd_pow p (by omega)
  have h2 : p ^ (padicValNat p (n - i)) ∣ n + 1 := h1.trans hd
  have h3 : p ^ (padicValNat p (n - i)) ∣ n - i := pow_padicValNat_dvd
  have h4 : p ^ (padicValNat p (n - i)) ∣ (n + 1) - (n - i) := Nat.dvd_sub h2 h3
  have h5 : (n + 1) - (n - i) = i + 1 := by omega
  rw [h5] at h4
  exact (padicValNat_dvd_iff_le (by omega)).1 h4



theorem bound : ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  intro p k n hp hkn hd
  have := Fact.mk hp
  calc ∑ i ∈ range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) :=
        Finset.sum_le_sum (fun i hi => LBpadic.term_le p k n i hp hkn hd
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    _ = padicValNat p (k + 1).factorial := LBpadic.sum_fact p (k + 1)
    _ ≤ k + 1 := (padicValNat_factorial_lt_of_ne_zero p (by omega)).le
end LBpadic

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3.H1 :=
  fun p k n hp hkn hd => LBpadic.bound p k n hp hkn hd
