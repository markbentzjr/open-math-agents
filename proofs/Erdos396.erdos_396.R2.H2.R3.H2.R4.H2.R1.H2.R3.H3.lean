import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3.H3 := by
  intro p q hp hlt
  have : Fact p.Prime := ⟨hp⟩
  have hleg := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := q) (n := q)
  have hlt' : (Nat.digits p (q + q)).sum < (Nat.digits p q).sum + (Nat.digits p q).sum := by
    simpa [two_mul] using hlt
  have hpos_mul : 0 < (p - 1) * padicValNat p ((q + q).choose q) := by omega
  have hpos_val : 0 < padicValNat p ((q + q).choose q) := by
    by_contra h0
    have hz : padicValNat p ((q + q).choose q) = 0 := by omega
    rw [hz, mul_zero] at hpos_mul
    omega
  have hfac_pos : 0 < ((q + q).choose q).factorization p := by
    rw [Nat.factorization_def _ hp]
    exact hpos_val
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hfac_pos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hfac_pos
  obtain ⟨hjI, hjc⟩ := Finset.mem_filter.mp hj
  exact ⟨j, (Finset.mem_Ico.mp hjI).1, by omega⟩
