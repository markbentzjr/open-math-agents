import OMAStatements.S_mo_438543
import Mathlib

open Matrix
open scoped Matrix

namespace Mo438543Proof

theorem main :
    ∀ (m : ℕ) (U V W : Matrix (Fin m) (Fin m) ℝ) (dG dH dX : Fin m → ℝ),
      Uᵀ * U = 1 → Vᵀ * V = 1 → IsUnit W →
      let X := W⁻¹ * diagonal dX * W
      let E := fromBlocks (Uᵀ * diagonal dG * U) X Xᵀ (Vᵀ * diagonal dH * V)
      E * E = 1 →
      let e := Pi.basisFun ℝ (Fin m ⊕ Fin m)
      let candidates := Set.range (fun i => e i + E *ᵥ e i) ∪
        Set.range (fun i => e i - E *ᵥ e i)
      ∃ (S : Set ((Fin m ⊕ Fin m) → ℝ)) (b : Module.Basis S ℝ ((Fin m ⊕ Fin m) → ℝ)),
        Set.range b ⊆ candidates ∧ ∀ i, E *ᵥ b i = b i ∨ E *ᵥ b i = -b i := by
  intro m U V W dG dH dX _ _ _ X E hE e candidates
  have hspan : ⊤ ≤ Submodule.span ℝ candidates := by
    rw [← e.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hplus : e i + E *ᵥ e i ∈ Submodule.span ℝ candidates :=
      Submodule.subset_span (Or.inl (Set.mem_range_self i))
    have hminus : e i - E *ᵥ e i ∈ Submodule.span ℝ candidates :=
      Submodule.subset_span (Or.inr (Set.mem_range_self i))
    have h := (Submodule.span ℝ candidates).smul_mem (1 / 2 : ℝ)
      ((Submodule.span ℝ candidates).add_mem hplus hminus)
    have he : (1 / 2 : ℝ) • (e i + E *ᵥ e i + (e i - E *ᵥ e i)) = e i := by
      ext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rwa [he] at h
  let b := Module.Basis.ofSpan hspan
  refine ⟨_, b, Module.Basis.ofSpan_subset hspan, ?_⟩
  intro i
  have hi := Module.Basis.ofSpan_subset hspan (Set.mem_range_self i)
  change b i ∈ candidates at hi
  rcases hi with ⟨j, hj⟩ | ⟨j, hj⟩
  · left
    rw [← hj, Matrix.mulVec_add, Matrix.mulVec_mulVec, hE, Matrix.one_mulVec, add_comm]
  · right
    rw [← hj, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE, Matrix.one_mulVec, neg_sub]

end Mo438543Proof

theorem OMA.solution : type_of% @OMA.S_mo_438543.main := Mo438543Proof.main
