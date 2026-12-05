import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R2
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2.R2.H2` -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R2.H2 := by
  intro p q hp hlt
  have : Fact p.Prime := ⟨hp⟩
  have hleg := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := q) (n := q)
  have hlt' : (Nat.digits p (q + q)).sum < (Nat.digits p q).sum + (Nat.digits p q).sum := by
    simpa [two_mul] using hlt
  have hpos_mul : 0 < (p - 1) * padicValNat p ((q + q).choose q) := by omega
  have hpos_val : 1 ≤ padicValNat p ((q + q).choose q) := by
    by_contra h0
    have hz : padicValNat p ((q + q).choose q) = 0 := by omega
    rw [hz, mul_zero] at hpos_mul; omega
  have hcb : (q + q).choose q = q.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hcb] at hpos_val
  exact (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero q)).mpr hpos_val |> fun h => by
    simpa [pow_one] using h
