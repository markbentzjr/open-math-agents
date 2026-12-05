import OMAStatements.S_mo_427973

-- Problem: MathOverflow 427973 (Ramanujan bound as a symmetric polynomial inequality)
-- Credit: @SulkBash

/-- With `s = √q`, the polynomial is `(l - q - 1)^2 - (2s)^2 = (l - q - 1 - 2s)(l - q - 1 + 2s)`,
which is `≤ 0` exactly when `q + 1 - 2s ≤ l ≤ q + 1 + 2s`. -/
theorem OMA.solution : type_of% @OMA.S_mo_427973.main := by
  refine ⟨fun q l hq => ?_, fun q l => by ring⟩
  have hs := Real.sq_sqrt hq
  have hs0 := Real.sqrt_nonneg q
  set s := Real.sqrt q
  constructor
  · rintro ⟨h1, h2⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  · intro h
    constructor
    · by_contra hc
      push Not at hc
      nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < q + 1 + 2 * s - l by linarith)]
    · by_contra hc
      push Not at hc
      nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < l - (q + 1 - 2 * s) by linarith)]
