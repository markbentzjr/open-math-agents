import OMAStatements.S_oeis_a246702

open OMA.S_oeis_a246702

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a246702.main) := by
  classical
  intro conjecture
  have h1092 : 1092 ∈ positiveExponents ((oddValue 1640) ^ 2) := by
    change 0 < 1092 ∧ (10751841 : ℕ) ∣ (2 : ℕ) ^ 1092 - 1
    have hmod : (1 : ZMod 10751841) = (2 : ZMod 10751841) ^ (1092 : ℕ) := by
      reduce_mod_char
    refine ⟨by decide, Nat.ModEq.dvd' ?_⟩
    apply (ZMod.natCast_eq_natCast_iff 1 (2 ^ 1092) 10751841).mp
    simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hmod
  have hexists : ∃ b, b ∈ positiveExponents ((oddValue 1640) ^ 2) := ⟨1092, h1092⟩
  let B := Nat.find hexists
  have hleast : IsLeast (positiveExponents ((oddValue 1640) ^ 2)) B := by
    refine ⟨Nat.find_spec hexists, ?_⟩
    intro b hb
    exact Nat.find_min' hexists hb
  have hpos : 0 < B := hleast.1.1
  have hlt : B < 3279 := lt_of_le_of_lt (hleast.2 h1092) (by decide)
  have hconclusion := conjecture.2 1640 (by decide) B hleast
  change 3279 ∣ B ∨ IsWieferichPrime 3279 at hconclusion
  rcases hconclusion with hdivides | hWieferich
  · exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hdivides)
  · have hcomposite : ¬ Nat.Prime 3279 :=
      Nat.not_prime_of_mul_eq (a := 3) (b := 1093) (by decide) (by decide) (by decide)
    exact hcomposite hWieferich.1
