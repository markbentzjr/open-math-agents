import OMAStatements.S_mo_263955
import Mathlib

open Set Filter TopologicalSpace Topology

namespace OMA

open S_mo_263955

-- The continuously parametrized constant maps force the two constant opens
-- to agree in any Hausdorff exponential topology.
private theorem exponentialEmpty {X : Type} [TopologicalSpace X]
    (t : TopologicalSpace (Opens X)) (hT : @T2Space _ t)
    (h : sierpinskiExponential t) : IsEmpty X := by
  classical
  let := t
  let := hT
  let g : Prop → Opens X := fun p => if p then ⊤ else ⊥
  have hg : Continuous g := (h Prop sierpinskiSpace g).mpr (by
    convert (continuous_fst : Continuous (Prod.fst : Prop × X → Prop)) using 1
    funext p
    apply propext
    by_cases hp : p.1 <;> simp [g, hp])
  have htb : (⊤ : Opens X) = ⊥ := by
    by_contra hne
    let W : Set Prop := g ⁻¹' {⊤}ᶜ
    have hW : IsOpen W := isOpen_compl_singleton.preimage hg
    have hf : False ∈ W := by simp [W, g, Ne.symm hne]
    have hf' : W ∈ (⊤ : Filter Prop) := nhds_false ▸ hW.mem_nhds hf
    have ht := Filter.mem_top_iff_forall.mp hf' True
    simp [W, g] at ht
  exact ⟨fun x => by
    have hx : x ∈ (⊤ : Opens X) := by simp
    simp [htb] at hx⟩

private theorem notCompactInduced :
    ¬ @CompactSpace C(Unit, OnePoint ℕ)
      (onMaps (⊥ : TopologicalSpace (Opens Unit))) := by
  intro h
  let : TopologicalSpace (Opens Unit) := ⊥
  let : DiscreteTopology (Opens Unit) := ⟨rfl⟩
  let : TopologicalSpace C(Unit, OnePoint ℕ) := onMaps (⊥ : TopologicalSpace (Opens Unit))
  let : CompactSpace C(Unit, OnePoint ℕ) := h
  let : DiscreteTopology C(Unit, OnePoint ℕ) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro f
    let V : Opens (OnePoint ℕ) := ⟨{f ()}ᶜ, isOpen_compl_singleton⟩
    apply isOpen_generateFrom_of_mem
    refine ⟨{⊥}, isOpen_discrete _, V, ?_⟩
    ext g
    simp only [mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro rfl
      ext u
      cases u
      simp [V, Opens.coe_comap]
    · intro heq
      have hf : g () = f () := by
        by_contra hne
        have hmem : () ∈ Opens.comap g V := by simpa [V, Opens.coe_comap] using hne
        simp [heq] at hmem
      exact ContinuousMap.ext fun u => by cases u; exact hf
  have : Infinite C(Unit, OnePoint ℕ) :=
    Infinite.of_injective (fun n : ℕ => ContinuousMap.const Unit (n : OnePoint ℕ))
      (fun _ _ heq => OnePoint.coe_injective (congrArg (fun f : C(Unit, OnePoint ℕ) => f ()) heq))
  let : Finite C(Unit, OnePoint ℕ) := finite_of_compact_of_discrete
  exact _root_.not_finite C(Unit, OnePoint ℕ)

end OMA

open OMA.S_mo_263955

theorem OMA.solution : type_of% @OMA.S_mo_263955.main := by
  constructor
  · intro X Y _ _ t ht hexp
    let : IsEmpty X := OMA.exponentialEmpty t ht hexp
    let : TopologicalSpace C(X, Y) := onMaps t
    let : Subsingleton C(X, Y) := ⟨fun _ _ => ContinuousMap.ext fun x => isEmptyElim x⟩
    exact ⟨inferInstance, inferInstance⟩
  · intro h
    let : TopologicalSpace (Opens Unit) := ⊥
    let : DiscreteTopology (Opens Unit) := ⟨rfl⟩
    exact OMA.notCompactInduced (h Unit (OnePoint ℕ) ⊥ inferInstance inferInstance)
