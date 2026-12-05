import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4
import Mathlib

/-! Small-prime carries below a multiple of a squared factorial. -/

open Finset

/-- When both `j` and `p` divide `F`, removing `j` from a multiple of `F²`
leaves a factor of `j` whose cofactor is congruent to `-1` modulo `p`. -/
private lemma shiftedVal {p F j : ℕ} [Fact p.Prime] (hF : 2 ≤ F)
    (hpF : p ∣ F) (hj : j ∣ F) (hjpos : 0 < j) (t : ℕ) :
    padicValNat p (F ^ 2 * (t + 1) - j) = padicValNat p j := by
  obtain ⟨b, hb⟩ := hj
  have hbpos : 0 < b := by
    by_contra! h
    simp [show b = 0 by omega] at hb
    omega
  let u := F * b * (t + 1)
  have hu : 2 ≤ u := hF.trans ((Nat.le_mul_of_pos_right F hbpos).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos t)))
  have huD : p ∣ u := (hpF.mul_right b).mul_right _
  have hmiss : ¬p ∣ u - 1 := by
    intro hd
    have h := Nat.dvd_sub huD hd
    rw [show u - (u - 1) = 1 by omega] at h
    exact (Fact.out : p.Prime).not_dvd_one h
  have hprod : F ^ 2 * (t + 1) = j * u := by
    calc F ^ 2 * (t + 1) = F * (j * b) * (t + 1) := by rw [← hb, pow_two]
         _ = j * u := by dsimp [u]; ring
  rw [hprod, show j * u - j = j * (u - 1) by rw [Nat.mul_sub, Nat.mul_one],
    padicValNat.mul hjpos.ne' (by omega), padicValNat.eq_zero_of_not_dvd hmiss, add_zero]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4.H1 := by
  intro k t p hp hpk n
  let F := (k + 1).factorial
  have : Fact p.Prime := ⟨hp⟩
  have hpF : p ∣ F := hp.dvd_factorial.mpr hpk
  have hF : 2 ≤ F := hp.two_le.trans (hpk.trans (Nat.self_le_factorial _))
  have hterm (i : ℕ) (hi : i ∈ range (k + 1)) :
      padicValNat p (n - i) = padicValNat p (i + 1) := by
    have hi' := mem_range.mp hi
    simpa only [n, Nat.sub_sub, Nat.add_comm 1 i] using
      shiftedVal hF hpF (Nat.dvd_factorial (Nat.succ_pos i) (by omega)) (Nat.succ_pos i) t
  have hsum : ∑ i ∈ range (k + 1), padicValNat p (i + 1) = padicValNat p F := by
    simpa only [F, ← Nat.factorial_eq_prod_range_add_one, Nat.factorization_def _ hp] using
      (Nat.factorization_prod_apply (p := p) (S := range (k + 1))
        (g := fun i => i + 1) (fun i _ => Nat.succ_ne_zero i)).symm
  have hpos : 0 < F ^ 2 * (t + 1) := by positivity
  have hd : F ∣ n + 1 := by
    change F ∣ F ^ 2 * (t + 1) - 1 + 1
    rw [Nat.sub_add_cancel hpos, pow_two]
    exact (dvd_mul_right F F).mul_right _
  rw [sum_congr rfl hterm, hsum]
  calc padicValNat p F ≤ padicValNat p n.centralBinom :=
         (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero n)).mp
           (pow_padicValNat_dvd.trans (hd.trans n.succ_dvd_centralBinom))
       _ = _ := by
         simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul] using
           (padicValNat_choose' (p := p) (n := n) (k := n) (b := 2 * n + 1)
             (by simpa only [two_mul] using Nat.lt_succ_of_le (Nat.log_le_self p (n + n))))
