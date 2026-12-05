import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1
open Nat



open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1.H2 := by
  intro A h
  have zd := le_card_add_mul_addEnergy A A
  rw [addEnergy_eq_card_filter, ← image_add_product] at zd
  generalize A.card = a at *
  generalize ((A ×ˢ A).image (fun p => p.1 + p.2)).card = s at *
  generalize (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card = E at *
  rcases Nat.eq_zero_or_pos a with h0 | zc
  · simp [h0]
  · have zb : a ^ 3 * a ^ 5 ≤ a ^ 3 * E ^ 2 := by
      calc a ^ 3 * a ^ 5 = (a ^ 2 * a ^ 2) ^ 2 := by ring
        _ ≤ (s * E) ^ 2 := Nat.pow_le_pow_left zd 2
        _ = s ^ 2 * E ^ 2 := by ring
        _ ≤ a ^ 3 * E ^ 2 := mul_le_mul_right _ h
    exact le_of_mul_le_mul_left zb (pow_pos zc 3)
