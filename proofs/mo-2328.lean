import OMAStatements.S_mo_2328

theorem OMA.solution : type_of% @OMA.S_mo_2328.main := by
  constructor
  · intro f
    refine ⟨f 1, ?_, ?_⟩
    · intro x
      have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
      have hx : x * (x.den : ℚ) = x.num := (eq_div_iff hd).1 (Rat.num_div_den x).symm
      have hsmul : (x.den : ℤ) • x = x.num • (1 : ℚ) := by
        rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, mul_one, mul_comm]
        exact hx
      have hf := congrArg f hsmul
      rw [f.map_smul, f.map_smul] at hf
      simp only [zsmul_eq_mul, Int.cast_natCast] at hf
      apply mul_left_cancel₀ hd
      rw [hf]
      linear_combination (f 1) * hx.symm
    · intro q h
      simpa using (h 1).symm
  · let S : Submodule ℤ ℚ := (Algebra.linearMap ℤ ℚ).range
    have hs : (1 : ℚ) ∈ S := ⟨1, by simp⟩
    have hhalf : (1/2 : ℚ) ∉ S := by
      rintro ⟨z,hz⟩
      change (z : ℚ) = 1/2 at hz
      have hh : ((2*z : ℤ) : ℚ) = 1 := by
        push_cast
        linarith
      have hn : 2*z = 1 := by exact_mod_cast hh
      omega
    refine ⟨S, ?_, ?_⟩
    · intro h
      rw [h] at hs
      simpa only [Submodule.mem_bot, one_ne_zero] using hs
    · intro h
      apply hhalf
      rw [h]
      exact Submodule.mem_top