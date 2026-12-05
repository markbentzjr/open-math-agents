import OMAStatements.S_oeis_a094759

open OMA.S_oeis_a094759 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a094759.main := by
  apply Set.infinite_of_forall_exists_gt
  intro j
  have hp : 0 < 5 ^ j := by positivity
  refine ⟨28 * 5 ^ j, ⟨by omega, ?_⟩, ?_⟩
  · have hlt : 6 * 5 ^ j < 28 * 5 ^ j := Nat.mul_lt_mul_of_pos_right (by decide) hp
    have h6 : Nat.Coprime 6 (5 ^ j) := (by decide : Nat.Coprime 6 5).pow_right j
    have h28 : Nat.Coprime 28 (5 ^ j) := (by decide : Nat.Coprime 28 5).pow_right j
    have hs6 : sigma 1 6 = 12 := (sigma_one_apply 6).trans (by decide)
    have hs28 : sigma 1 28 = 56 := (sigma_one_apply 28).trans (by decide)
    have heq : 28 * 5 ^ j * sigma 1 (6 * 5 ^ j) =
        6 * 5 ^ j * sigma 1 (28 * 5 ^ j) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime h6, isMultiplicative_sigma.map_mul_of_coprime h28,
        hs6, hs28]
      ring
    exact lt_of_le_of_lt (Nat.sInf_le ⟨by omega, hlt.le, heq⟩) hlt
  · have hbound : j < 5 ^ j := Nat.lt_pow_self (by decide)
    omega
