import FormalConjectures.OEIS.«181076»

/-! The inner series has zero constant term, so only its zeroth power contributes. -/

open PowerSeries OeisA181076

theorem OMA.solution : type_of% @OeisA181076.a_0 := by
  rw [a, hannaExp, coeff_subst' ?_, finsum_eq_single _ 0] <;> simp_all [HasSubst, hannaLog]
  rfl
