import OMAStatements.S_mo_182300
import Mathlib

namespace OMA.P182300

open OMA.S_mo_182300

theorem main : ∃ (X : Type) (_ : CompleteLattice X),
    (∃ (c d : ClosureOperator X) (f : X → X), Monotone f ∧ compatible c d f ∧
      ¬ ScottContinuous f) ∧
    (∃ (c d : ClosureOperator X) (f : X → X), Monotone f ∧ ScottContinuous f ∧
      ¬ compatible c d f) := by
  classical
  refine ⟨ℕ∞, inferInstance, ?_, ?_⟩
  · let f : ℕ∞ → ℕ∞ := fun x => if x = ⊤ then ⊤ else 0
    have mon : Monotone f := by
      intro x y h
      by_cases hx : x = ⊤
      · have hy : y = ⊤ := top_unique (hx ▸ h)
        simp [f, hx, hy]
      · simp [f, hx]
    refine ⟨ClosureOperator.id _, ClosureOperator.id _, f, mon, fun _ => le_rfl, ?_⟩
    intro hc
    let e : ℕ → ℕ∞ := fun n => n
    have hd : Directed (· ≤ ·) e := fun i j => ⟨max i j, by dsimp [e]; exact_mod_cast le_max_left i j,
      by dsimp [e]; exact_mod_cast le_max_right i j⟩
    have h := hc.map_sSup (Set.range_nonempty e) hd.directedOn_range
    rw [sSup_range, ← Set.range_comp, sSup_range] at h
    simpa [e, f, Function.comp_def, ENat.iSup_natCast] using h
  · let c : ClosureOperator ℕ∞ := {
      toFun := fun _ => ⊤
      monotone' := fun _ _ _ => le_rfl
      le_closure' := fun _ => le_top
      idempotent' := fun _ => rfl }
    refine ⟨c, ClosureOperator.id _, id, monotone_id, ScottContinuous.id, ?_⟩
    intro h
    have h0 : (⊤ : ℕ∞) ≤ 0 := h 0
    simpa using h0

end OMA.P182300

theorem OMA.solution : type_of% @OMA.S_mo_182300.main := OMA.P182300.main
