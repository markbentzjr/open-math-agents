import OMAStatements.S_oeis_a269400

open OMA.S_oeis_a269400

-- Kernel decide pins (5, 11, 2, 9) as the only representation of 231, so a 231 = 1 while 231 is not in the exception list.
set_option synthInstance.maxSize 2000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269400.main) := fun h => by
  have k : ∀ w < 16, ∀ x < 16, ∀ y < 16, ∀ z < 16, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 231 →
      IsSquare (6 * w ^ 2 * x ^ 2 + 12 * x ^ 2 * y ^ 2 + 52 * y ^ 2 * z ^ 2 + 27 * z ^ 2 * w ^ 2) →
      w = 5 ∧ x = 11 ∧ y = 2 ∧ z = 9 := by decide +kernel
  have : a 231 = 1 := by
    rw [a, Set.ncard_eq_one]
    refine ⟨(5, 11, 2, 9), Set.ext fun ⟨w, x, y, z⟩ => ⟨fun ⟨_, hs, hq⟩ => ?_, ?_⟩⟩
    · simp [k w (by nlinarith) x (by nlinarith) y (by nlinarith) z (by nlinarith) hs hq]
    · rintro ⟨⟩; exact ⟨by norm_num, rfl, 309, rfl⟩
  rcases (h 231 (by norm_num)).2 this with hk | ⟨_ | k, hk⟩ | ⟨k, hk⟩ <;> simp [pow_succ] at hk <;> omega
