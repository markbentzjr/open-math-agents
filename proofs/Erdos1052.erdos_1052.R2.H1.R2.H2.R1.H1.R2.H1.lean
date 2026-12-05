import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H1: an odd prime dividing 1 + q ^ r with r even has -1 as a square, so it is 1 mod 4

namespace OMA.P_Erdos1052_evenexp

theorem step : ∀ p q r : ℕ, p.Prime → p ≠ 2 → Even r → p ∣ 1 + q ^ r → p % 4 = 1 := by
  intro p q r hp hp2 hr hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hr
  have h0 := (ZMod.natCast_eq_zero_iff (1 + q ^ (k + k)) p).mpr hdvd
  push_cast at h0
  have hsq : IsSquare (-1 : ZMod p) := ⟨(q : ZMod p) ^ k, by rw [← pow_add]; linear_combination (-1 : ZMod p) * h0⟩
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have hodd := hp.eq_one_or_self_of_dvd 2
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  omega

end OMA.P_Erdos1052_evenexp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2.H1 :=
  OMA.P_Erdos1052_evenexp.step
