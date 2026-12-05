import OMAStatements.S_oeis_a322300

namespace OMA.S_oeis_a322300

private theorem affine_takes_value {K : Type*} [Field K] {s : K} (hs : s ≠ 0)
    (c y : K) : ∃ x : K, s * x + c = y := by
  refine ⟨(y - c) / s, ?_⟩
  rw [mul_comm s, div_mul_cancel₀ _ hs, sub_add_cancel]

/-- The identity B g = A f + 1 gives a residue avoiding both roots at each prime. -/
private theorem admissible_pair {A B : ℕ} {c d : ℤ} (hEven : 2 ∣ B)
    (hBezout : (B : ℤ) * d = (A : ℤ) * c + 1) (p : ℕ) (hp : p.Prime) :
    ∃ t : ℤ, (¬ (p : ℤ) ∣ (B : ℤ) * t + c) ∧ (¬ (p : ℤ) ∣ (A : ℤ) * t + d) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f (x : ZMod p) : ZMod p := (B : ZMod p) * x + (c : ZMod p)
  let g (x : ZMod p) : ZMod p := (A : ZMod p) * x + (d : ZMod p)
  have hMod := congrArg (fun z : ℤ => (z : ZMod p)) hBezout
  push_cast at hMod
  have hRel (x : ZMod p) : (B : ZMod p) * g x = (A : ZMod p) * f x + 1 := by
    dsimp [f, g]
    linear_combination hMod
  have hResidue : ∃ x, f x ≠ 0 ∧ g x ≠ 0 := by
    by_cases hA : (A : ZMod p) = 0
    · -- The second form already has nonzero value at every residue.
      have hB : (B : ZMod p) ≠ 0 := by
        intro hB
        simpa [hA, hB] using hRel 0
      obtain ⟨x, hx⟩ := affine_takes_value hB (c : ZMod p) 1
      change f x = 1 at hx
      refine ⟨x, hx.trans_ne one_ne_zero, ?_⟩
      intro hg
      simpa [hA, hg] using hRel x
    · by_cases hB : (B : ZMod p) = 0
      · -- This case includes p = 2. The first form is already nonzero.
        obtain ⟨x, hx⟩ := affine_takes_value hA (d : ZMod p) 1
        change g x = 1 at hx
        refine ⟨x, ?_, hx.trans_ne one_ne_zero⟩
        intro hf
        simpa [hB, hf] using hRel x
      · -- Make A f equal to 1 and B g equal to 2. Here 2 is nonzero.
        obtain ⟨x, hx⟩ := affine_takes_value hB (c : ZMod p) (A : ZMod p)⁻¹
        change f x = (A : ZMod p)⁻¹ at hx
        have hAf : (A : ZMod p) * f x = 1 := by
          rw [hx, mul_inv_cancel₀ hA]
        have hBg : (B : ZMod p) * g x = 2 := by
          rw [hRel, hAf]
          norm_num
        have hTwo : (2 : ZMod p) ≠ 0 := by
          obtain ⟨u, hu⟩ := hEven
          intro hZero
          apply hB
          rw [hu, Nat.cast_mul, Nat.cast_ofNat, hZero, zero_mul]
        refine ⟨x, ?_, ?_⟩
        · intro hf
          simp [hf] at hAf
        · intro hg
          exact hTwo (by simpa [hg] using hBg.symm)
  obtain ⟨x, hf, hg⟩ := hResidue
  let t : ℤ := (x.val : ℤ)
  have ht : (t : ZMod p) = x := by
    dsimp [t]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨t, ?_, ?_⟩ <;> rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] <;> push_cast
  · simpa only [ht] using hf
  · simpa only [ht] using hg

private theorem has_candidate (hDickson : Dickson) (n : ℕ) : ∃ k, qualifies n k := by
  cases n with
  | zero =>
    exact ⟨1, by simp [qualifies, ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]⟩
  | succ m =>
    let A : ℕ := 3 ^ m
    let B : ℕ := 2 ^ (m + 1)
    have hA : 0 < A := by dsimp [A]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hEven : 2 ∣ B := by
      change 2 ∣ 2 ^ (m + 1)
      exact ⟨2 ^ m, by rw [pow_succ, mul_comm]⟩
    have hCoprime : A.Coprime B := (show Nat.Coprime 3 2 by decide).pow m (m + 1)
    let c : ℤ := -A.gcdA B
    let d : ℤ := A.gcdB B
    have hBezout : (B : ℤ) * d = (A : ℤ) * c + 1 := by
      have h := Nat.gcd_eq_gcd_ab A B
      rw [hCoprime.gcd_eq_one, Nat.cast_one] at h
      dsimp [c, d]
      linear_combination -h
    let slope : Fin 2 → ℤ := ![(B : ℤ), (A : ℤ)]
    let intercept : Fin 2 → ℤ := ![c, d]
    have hSlope : ∀ i, 0 < slope i := by
      intro i
      fin_cases i
      · change 0 < (B : ℤ)
        exact_mod_cast hB
      · change 0 < (A : ℤ)
        exact_mod_cast hA
    have hLocal (p : ℕ) (hp : p.Prime) :
        ∃ t : ℤ, ∀ i, ¬ (p : ℤ) ∣ slope i * t + intercept i := by
      obtain ⟨t, hf, hg⟩ := admissible_pair hEven hBezout p hp
      refine ⟨t, fun i => ?_⟩
      fin_cases i
      · exact hf
      · exact hg
    obtain ⟨t, _, hPrime⟩ := hDickson 2 (by decide) slope intercept hSlope hLocal 0
    let P : ℕ := ((B : ℤ) * (t : ℤ) + c).toNat
    let Q : ℕ := ((A : ℤ) * (t : ℤ) + d).toNat
    have hP : P.Prime := hPrime 0
    have hQ : Q.Prime := hPrime 1
    have hCastP : (P : ℤ) = (B : ℤ) * (t : ℤ) + c := by
      have h := hP.two_le
      dsimp only [P] at h ⊢
      exact Int.toNat_of_nonneg (by omega)
    have hCastQ : (Q : ℤ) = (A : ℤ) * (t : ℤ) + d := by
      have h := hQ.two_le
      dsimp only [Q] at h ⊢
      exact Int.toNat_of_nonneg (by omega)
    have hStepInt : (B : ℤ) * (Q : ℤ) = (A : ℤ) * (P : ℤ) + 1 := by
      rw [hCastP, hCastQ]
      linear_combination hBezout
    have hStep : B * Q = A * P + 1 := by exact_mod_cast hStepInt
    refine ⟨A * P, Nat.mul_pos hA hP.pos, ?_, ?_⟩
    · rw [ArithmeticFunction.cardFactors_mul hA.ne' hP.ne_zero]
      simp [A, Nat.prime_three, hP]
    · rw [← hStep, ArithmeticFunction.cardFactors_mul hB.ne' hQ.ne_zero]
      simp [B, Nat.prime_two, hQ]

end OMA.S_oeis_a322300

theorem OMA.solution : type_of% @OMA.S_oeis_a322300.main := by
  intro hDickson n
  have h := OMA.S_oeis_a322300.has_candidate hDickson n
  unfold OMA.S_oeis_a322300.a
  rw [dif_pos h]
  exact ⟨_, rfl⟩
