import OMAStatements.S_mo_243434
import Mathlib

namespace OMA.P_mo_243434

universe u

open Cardinal

/-- Restriction along an injection `X ↪ Y` sends a cofinal family of `P_κ(Y)` to a cofinal
family of `P_κ(X)` of no larger cardinality. -/
theorem sol (κ : Cardinal.{u}) (X Y : Type u) (hXY : #X ≤ #Y) :
    Order.cof (OMA.S_mo_243434.SmallSubsets κ X) ≤
      Order.cof (OMA.S_mo_243434.SmallSubsets κ Y) := by
  obtain ⟨f⟩ := Cardinal.le_def X Y |>.1 hXY
  obtain ⟨s, hs, hsc⟩ := Order.exists_cof_eq (OMA.S_mo_243434.SmallSubsets κ Y)
  let g : OMA.S_mo_243434.SmallSubsets κ Y → OMA.S_mo_243434.SmallSubsets κ X :=
    fun a => ⟨f ⁻¹' a.1, (mk_preimage_of_injective f a.1 f.injective).trans_lt a.2⟩
  have hcof : IsCofinal (g '' s) := by
    intro b
    obtain ⟨a, ha, hba⟩ := hs ⟨f '' b.1, mk_image_le.trans_lt b.2⟩
    refine ⟨g a, Set.mem_image_of_mem g ha, ?_⟩
    intro x hx
    exact hba (Set.mem_image_of_mem f hx)
  calc Order.cof (OMA.S_mo_243434.SmallSubsets κ X) ≤ #(g '' s) := Order.cof_le hcof
    _ ≤ #s := mk_image_le
    _ = _ := hsc

end OMA.P_mo_243434

theorem OMA.solution : type_of% @OMA.S_mo_243434.main := by
  intro κ _ X Y hXY
  exact OMA.P_mo_243434.sol κ X Y hXY
