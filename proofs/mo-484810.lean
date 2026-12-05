import OMAStatements.S_mo_484810

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem OMA.solution : type_of% @OMA.S_mo_484810.main := by
  intro f hf
  refine ⟨(ζ : ArithmeticFunction ℂ), (μ : ArithmeticFunction ℂ) * f,
    isMultiplicative_zeta.natCast, isMultiplicative_moebius.intCast.mul hf, rfl, ?_, fun _ => rfl⟩
  rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
