import OMAReductions.R_mo_438166_R1_H1_R1
import Mathlib.CategoryTheory.Adjunction.Lifting.Left

-- Original argument: @camronh, commit 3ac270d1bc9b2095e494f6ff2bf62ee11d6f7c80.
-- Use the faithful right-adjoint counit instance for the epimorphism step.

/-! Restriction of scalars keeps the underlying set and function. The adjoint
triangle theorem therefore lifts the free-module adjunction, since every module
is a quotient of the free module on its elements. -/

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : OMA.R_mo_438166_R1_H1_R1.H1 := by
  intro A D _ _ _ _ e
  let R := ModuleCat.restrictScalars.{0} e.toRingHom
  let U := forget (ModuleCat.{0} A)
  have : (R ⋙ U).IsRightAdjoint := by
    change (forget (ModuleCat.{0} D)).IsRightAdjoint
    infer_instance
  apply isRightAdjoint_triangle_lift R (ModuleCat.adj A)
  intro X
  exact regularEpiOfEpi _

