import OMAStatements.S_mo_228740
import Mathlib

namespace Mo228740Proof

theorem main :
    ∀ T : Bool → Bool → ℝ, (∀ i j, 0 ≤ T i j) →
      ∃ e : Equiv.Perm Bool,
        let F : Bool × Bool → ℝ := fun x => T x.1 (e x.2)
        (∀ x y : Bool × Bool, F (x ⊓ y) + F (x ⊔ y) ≤ F x + F y) ∧
        (∀ x : Bool × Bool,
          (∀ y, F x ≤ F y) ↔ ∀ y : Bool × Bool, T x.1 (e x.2) ≤ T y.1 y.2) := by
  intro T _
  have submodular (F : Bool × Bool → ℝ)
      (h : F (false, false) + F (true, true) ≤ F (false, true) + F (true, false)) :
      ∀ x y : Bool × Bool, F (x ⊓ y) + F (x ⊔ y) ≤ F x + F y := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact le_rfl
      | exact le_of_eq (add_comm _ _)
      | exact h
      | exact h.trans_eq (add_comm _ _)
  have hChoose : ∃ e : Equiv.Perm Bool,
      (∀ x y : Bool × Bool,
        T (x ⊓ y).1 (e (x ⊓ y).2) + T (x ⊔ y).1 (e (x ⊔ y).2) ≤
          T x.1 (e x.2) + T y.1 (e y.2)) := by
    rcases le_total (T false false + T true true) (T false true + T true false) with h | h
    · exact ⟨Equiv.refl _, submodular (fun x => T x.1 x.2) h⟩
    · refine ⟨Equiv.swap false true, submodular (fun x => T x.1 (Equiv.swap false true x.2)) ?_⟩
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using h
  obtain ⟨e, he⟩ := hChoose
  refine ⟨e, he, ?_⟩
  intro x
  constructor
  · intro hx y
    simpa only [Equiv.apply_symm_apply] using hx (y.1, e.symm y.2)
  · intro hx y
    exact hx (y.1, e y.2)

end Mo228740Proof

theorem OMA.solution : type_of% @OMA.S_mo_228740.main := Mo228740Proof.main
