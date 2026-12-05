import FormalConjectures.Wikipedia.RefactorableNumber

-- Credit: @mjsechrest2
theorem OMA.solution : type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture := by
  rintro m n hm ⟨h0, hd⟩
  obtain ⟨p, hp, hg, hq⟩ := Nat.exists_prime_gt_modEq_one n (by omega : m ≠ 0)
  have h1 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hd2 := dvd_pow_self p h1
  refine ⟨_, lt_mul_of_one_lt_right h0 (Nat.one_lt_pow h1 hp.one_lt), ⟨mul_pos h0 (pow_pos hp.pos _), ?_⟩, ?_⟩
  · rw [((hp.coprime_iff_not_dvd.mpr fun h => hg.not_ge (Nat.le_of_dvd h0 h)).symm.pow_right _).card_divisors_mul,
      Nat.divisors_prime_pow hp]
    simpa [Nat.sub_add_cancel hp.pos] using Nat.mul_dvd_mul hd hd2
  · simpa using (hq.pow (p - 1)).mul_left n
