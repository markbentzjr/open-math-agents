import OMAStatements.S_oeis_a392131
import Mathlib

/-!
# A392131: permanent over determinant of the Pell circulant tends to 1

Source of the Lean proof: the-omega-institute/trureturing (https://github.com/the-omega-institute/trureturing),
commit 2f6852af52bff80c0ef75470fe248a9cc2b8e2b6, files:
  D5/S3/Combinatorics/Geometry/CrownOrderPolytope.lean
  D5/S3/Combinatorics/Geometry/CrownOrderPolytopeCCP.lean
  D5/S3/Combinatorics/Geometry/CrownOrderPolytopeEnumeration.lean
  D5/S1/Recurrence/PellCompanionGcd.lean
  D5/S3/Combinatorics/Permanental/SpeziaA392131PellCirculantRatio.lean
Copyright the trureturing contributors (the-omega-institute).
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Used and adapted under that licence. Changes: the modules are flattened into one file, their
imports, module headers and axiom printouts are removed, and a final bridge to the statement's
definitions is added.
-/

-- Compatibility shims for the pinned Mathlib/Lean toolchain (these lemmas exist in newer versions).
theorem Finset.prod_le_prod₀ {ι R : Type _} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R]
    [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod h0 h1

theorem Finset.sum_le_sum_of_injOn {ι α : Type _} [DecidableEq α] {f : ι → ℝ} {g : α → ℝ}
    {s : Finset ι} {t : Finset α} (e : ι → α) (he : Set.InjOn e s) (ht : s.image e ⊆ t)
    (h : ∀ i ∈ s, f i ≤ g (e i)) (hg : ∀ a ∈ t, a ∉ s.image e → 0 ≤ g a) :
    ∑ i ∈ s, f i ≤ ∑ a ∈ t, g a := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ht hg)
  rw [Finset.sum_image he]
  exact Finset.sum_le_sum h

noncomputable section
namespace D5.S3.Combinatorics.Geometry.CrownOrderPolytope

open scoped BigOperators

/- The zero-based even coordinates represent the odd vertices of the crown.  Each such
   coordinate is below its two neighbouring odd coordinates in the cyclic order. -/
def crownRelation (n : ℕ) (i j : Fin (2 * n)) : Prop :=
  i.val % 2 = 0 ∧
    (j.val = (i.val + 1) % (2 * n) ∨ j.val = (i.val + (2 * n) - 1) % (2 * n))

def crownOrderPolytope (n : ℕ) : Set (Fin (2 * n) → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, crownRelation n i j → x i ≤ x j}

structure AffineSlackFamily (E : Type*) [AddCommGroup E] [Module ℝ E] (m : ℕ) where
  slack : Fin m → AffineMap ℝ E ℝ

def AffineSlackFamily.feasible {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (A : AffineSlackFamily E m) : Set E :=
  {x | ∀ i, 0 ≤ A.slack i x}

def AffineSlackFamily.tightlyHolds {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (A : AffineSlackFamily E m) (F : Set E) (i : Fin m) : Prop :=
  ∀ y, y ∈ F → A.slack i y = 0

theorem finite_extension_of_active_slacks
    {d m : ℕ} (A : AffineSlackFamily (Fin d → ℝ) m) (F : Set (Fin d → ℝ))
    (hF : IsExposed ℝ A.feasible F) (anchor : Fin d → ℝ) (hanchor : anchor ∈ F) :
    ∃ center, center ∈ F ∧
      ∀ z, z ∈ A.feasible →
        (∀ i, A.tightlyHolds F i → A.slack i z = 0) →
        ∃ z', z' ∈ A.feasible ∧ center ∈ openSegment ℝ z z' := by
  have affine_map_lineMap {E : Type} [AddCommGroup E] [Module ℝ E]
      (f : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
      f (AffineMap.lineMap x y t) = AffineMap.lineMap (f x) (f y) t := by
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    rw [f.map_vadd, map_smulₛₗ, f.linearMap_vsub]
    simp only [map_smulₛₗ, vadd_eq_add, smul_eq_mul]
    simp only [RingHom.id_apply]
  classical
  have hconv : Convex ℝ A.feasible := by
    intro x hx y hy a b ha hb hab
    intro i
    have hline : a • x + b • y = AffineMap.lineMap x y b := by
      rw [AffineMap.lineMap_apply_module]
      congr 1
      rw [← hab]
      module
    rw [hline, affine_map_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    have ha' : 0 ≤ 1 - b := by linarith
    exact add_nonneg (mul_nonneg ha' (hx i)) (mul_nonneg hb (hy i))
  have hFconv : Convex ℝ F := hF.convex hconv
  have witness_exists (i : Fin m) (hi : ¬ A.tightlyHolds F i) :
      ∃ y, y ∈ F ∧ A.slack i y ≠ 0 := by
    by_contra h
    apply hi
    intro y hy
    by_contra hne
    exact h ⟨y, hy, hne⟩
  let witness : Fin m → (Fin d → ℝ) := fun i =>
    if hi : A.tightlyHolds F i then anchor else Classical.choose (witness_exists i hi)
  have witness_mem (i : Fin m) : witness i ∈ F := by
    by_cases hi : A.tightlyHolds F i
    · simp [witness, hi, hanchor]
    · simpa [witness, hi] using (Classical.choose_spec (witness_exists i hi)).1
  have witness_slack_pos (i : Fin m) (hi : ¬ A.tightlyHolds F i) :
      0 < A.slack i (witness i) := by
    have hne := (Classical.choose_spec (witness_exists i hi)).2
    have hnonneg : 0 ≤ A.slack i (Classical.choose (witness_exists i hi)) :=
      (hF.subset (Classical.choose_spec (witness_exists i hi)).1) i
    simpa [witness, hi] using (lt_of_le_of_ne hnonneg (Ne.symm hne))
  let p : Option (Fin m) → (Fin d → ℝ) := fun o =>
    match o with
    | none => anchor
    | some i => witness i
  let s : Finset (Option (Fin m)) := Finset.univ
  let w : Option (Fin m) → ℝ := fun _ => (Fintype.card (Option (Fin m)) : ℝ)⁻¹
  have hcard : (Fintype.card (Option (Fin m)) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Option (Fin m)) ≠ 0)
  have hsum : ∑ i ∈ s, w i = 1 := by
    simp only [s, w, Finset.sum_const, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
    exact mul_inv_cancel₀ (show (↑m + 1 : ℝ) ≠ 0 by positivity)
  let center : (Fin d → ℝ) := s.centerMass w p
  have hcenter_eq : center = s.affineCombination ℝ p w := by
    simp only [center]
    rw [Finset.centerMass_eq_of_sum_1 s p hsum,
      Finset.affineCombination_eq_linear_combination s p w hsum]
  have hp_mem (o : Option (Fin m)) : p o ∈ F := by
    cases o with
    | none => exact hanchor
    | some i => exact witness_mem i
  have hcenter_mem : center ∈ F := by
    apply hFconv.centerMass_mem
    · intro i hi
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · rw [show ∑ i ∈ s, w i = 1 from hsum]
      exact zero_lt_one
    · exact fun i hi => hp_mem i
  have hslack_average (i : Fin m) :
      A.slack i center = ∑ o ∈ s, w o • A.slack i (p o) := by
    rw [hcenter_eq, Finset.map_affineCombination s p w hsum (A.slack i)]
    simpa [Function.comp_def] using
      (Finset.affineCombination_eq_linear_combination s (fun o => A.slack i (p o)) w hsum)
  have hcenter_feasible : center ∈ A.feasible := hF.subset hcenter_mem
  have hcenter_inactive_pos (i : Fin m) (hi : ¬ A.tightlyHolds F i) :
      0 < A.slack i center := by
    rw [hslack_average]
    apply Finset.sum_pos'
    · intro o ho
      exact smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ((hF.subset (hp_mem o)) i)
    · refine ⟨some i, Finset.mem_univ _, ?_⟩
      simp only [p, w, smul_eq_mul, Option.some.injEq]
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr inferInstance)))
        (witness_slack_pos i hi)
  refine ⟨center, hcenter_mem, ?_⟩
  intro z hz hactive
  let I : Finset (Fin m) := Finset.univ.filter (fun i => ¬ A.tightlyHolds F i)
  by_cases hI : I.Nonempty
  · let values : Finset ℝ := I.image (fun i => A.slack i center)
    have hvalues : values.Nonempty := by
      rcases hI with ⟨i, hi⟩
      exact ⟨A.slack i center, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
    let δ : ℝ := values.min' hvalues
    have hδ_pos : 0 < δ := by
      have hm := values.min'_mem hvalues
      rcases Finset.mem_image.mp hm with ⟨i, hi, hval⟩
      dsimp [δ]
      rw [← hval]
      exact hcenter_inactive_pos i (Finset.mem_filter.mp hi).2
    have hδ_le (i : Fin m) (hi : i ∈ I) : δ ≤ A.slack i center := by
      exact values.min'_le _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    let Z : ℝ := ∑ i ∈ I, A.slack i z
    have hZ_nonneg : 0 ≤ Z := by
      apply Finset.sum_nonneg
      intro i hi
      exact hz i
    let ε : ℝ := δ / (1 + Z)
    have hden_pos : 0 < 1 + Z := by linarith
    have hε_pos : 0 < ε := div_pos hδ_pos hden_pos
    let z' : (Fin d → ℝ) := AffineMap.lineMap center z (-ε)
    have hz'_feasible : z' ∈ A.feasible := by
      intro i
      by_cases hi : A.tightlyHolds F i
      · have hci : A.slack i center = 0 := hi _ hcenter_mem
        have hzi : A.slack i z = 0 := hactive i hi
        dsimp [z']
        rw [affine_map_lineMap, AffineMap.lineMap_apply_module]
        simp [hci, hzi]
      · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hzi_le : A.slack i z ≤ Z := by
          exact Finset.single_le_sum (fun j hj => hz j) hiI
        have hεZ : ε * Z ≤ δ := by
          dsimp [ε]
          calc
            δ / (1 + Z) * Z = (δ * Z) / (1 + Z) := by ring
            _ ≤ δ := (div_le_iff₀ hden_pos).2 (by nlinarith)
        have hεzi : ε * A.slack i z ≤ δ :=
          (mul_le_mul_of_nonneg_left hzi_le (le_of_lt hε_pos)).trans hεZ
        have hεzi_fc : ε * A.slack i z ≤ A.slack i center :=
          hεzi.trans (hδ_le i hiI)
        have hci : 0 ≤ A.slack i center := le_of_lt (hcenter_inactive_pos i hi)
        dsimp [z']
        rw [affine_map_lineMap, AffineMap.lineMap_apply_module]
        simp only [smul_eq_mul, neg_mul, sub_neg_eq_add]
        nlinarith [mul_nonneg (le_of_lt hε_pos) hci]
    have hsegment : center ∈ openSegment ℝ z z' := by
      have ht0 : 0 < (1 + ε)⁻¹ := inv_pos.mpr (by linarith)
      have ht1 : (1 + ε)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr (by linarith)
      have heq : AffineMap.lineMap z z' (1 + ε)⁻¹ = center := by
        simp only [z']
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
        ext j
        dsimp
        field_simp
        ring
      rw [← heq]
      exact lineMap_mem_openSegment ℝ z z' ⟨ht0, ht1⟩
    exact ⟨z', hz'_feasible, hsegment⟩
  · have hall : ∀ i, A.tightlyHolds F i := by
      intro i
      by_contra hi
      exact hI (⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    let z' : (Fin d → ℝ) := AffineMap.lineMap center z (-1 : ℝ)
    have hz'_feasible : z' ∈ A.feasible := by
      intro i
      have hci : A.slack i center = 0 := hall i _ hcenter_mem
      have hzi : A.slack i z = 0 := hactive i (hall i)
      change 0 ≤ A.slack i (AffineMap.lineMap center z (-1 : ℝ))
      have hmap := affine_map_lineMap (A.slack i) center z (-1 : ℝ)
      have hright : 0 ≤ AffineMap.lineMap ((A.slack i) center) ((A.slack i) z) (-1 : ℝ) := by
        rw [AffineMap.lineMap_apply_module]
        simp [hci, hzi]
      calc
        0 ≤ AffineMap.lineMap ((A.slack i) center) ((A.slack i) z) (-1) := hright
        _ = (A.slack i) (AffineMap.lineMap center z (-1 : ℝ)) := hmap.symm
    have hsegment : center ∈ openSegment ℝ z z' := by
      have heq : AffineMap.lineMap z z' (2 : ℝ)⁻¹ = center := by
        simp only [z']
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
        ext j
        dsimp
        ring
      rw [← heq]
      exact lineMap_mem_openSegment ℝ z z' ⟨by norm_num, by norm_num⟩
    exact ⟨z', hz'_feasible, hsegment⟩
theorem exposed_eq_active_of_finite_slacks
    {d m : ℕ} (A : AffineSlackFamily (Fin d → ℝ) m) (F : Set (Fin d → ℝ))
    (hF : IsExposed ℝ A.feasible F) (anchor : Fin d → ℝ) (hanchor : anchor ∈ F) :
    F = {z | z ∈ A.feasible ∧ ∀ i, A.tightlyHolds F i → A.slack i z = 0} := by
  have exposed_eq_active_of_finite_extension
      {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      {m : ℕ} (A : AffineSlackFamily E m) (F : Set E)
      (hF : IsExposed ℝ A.feasible F) (center : E) (hcenter : center ∈ F)
      (hExtension : ∀ z, z ∈ A.feasible →
        (∀ i, A.tightlyHolds F i → A.slack i z = 0) →
        ∃ z', z' ∈ A.feasible ∧ center ∈ openSegment ℝ z z') :
      F = {z | z ∈ A.feasible ∧ ∀ i, A.tightlyHolds F i → A.slack i z = 0} := by
    apply Set.Subset.antisymm
    · intro z hz
      refine ⟨hF.subset hz, ?_⟩
      intro i hi
      exact hi z hz
    · rintro z ⟨hz, hactive⟩
      obtain ⟨z', hz', hsegment⟩ := hExtension z hz hactive
      exact hF.isExtreme.left_mem_of_mem_openSegment hz hz' hcenter hsegment
  obtain ⟨center, hcenter, hExtension⟩ :=
    finite_extension_of_active_slacks A F hF anchor hanchor
  exact exposed_eq_active_of_finite_extension A F hF center hcenter hExtension
/-- A crown constraint is either a lower coordinate bound, an upper coordinate bound, or one
    of the defining comparable pairs. -/
abbrev CrownConstraint (n : ℕ) :=
  Fin (2 * n) ⊕ (Fin (2 * n) ⊕ {p : Fin (2 * n) × Fin (2 * n) //
    crownRelation n p.1 p.2})

noncomputable instance crownConstraintFintype (n : ℕ) : Fintype (CrownConstraint n) := by
  classical
  infer_instance

def crownConstraintSlack (n : ℕ) (c : CrownConstraint n) :
    (Fin (2 * n) → ℝ) →ᵃ[ℝ] ℝ :=
  match c with
  | Sum.inl i => (LinearMap.proj i).toAffineMap
  | Sum.inr (Sum.inl i) =>
      AffineMap.const ℝ (Fin (2 * n) → ℝ) (1 : ℝ) - (LinearMap.proj i).toAffineMap
  | Sum.inr (Sum.inr p) =>
      (LinearMap.proj p.1.2).toAffineMap - (LinearMap.proj p.1.1).toAffineMap

/-- The finite affine family consisting of every actual defining inequality of the crown order
    polytope. -/
noncomputable def crownAffineSlackFamily (n : ℕ) :
    AffineSlackFamily (Fin (2 * n) → ℝ) (Fintype.card (CrownConstraint n)) where
  slack i := crownConstraintSlack n ((Fintype.equivFin (CrownConstraint n)).symm i)

/-- The actual exposed faces of the crown order polytope, including the empty face and the whole
    polytope. -/
abbrev CrownExposedFace (n : ℕ) :=
  {F : Set (Fin (2 * n) → ℝ) // IsExposed ℝ (crownOrderPolytope n) F}

private noncomputable def crownActiveMask (n : ℕ) (F : Set (Fin (2 * n) → ℝ)) :
    Finset (Fin (Fintype.card (CrownConstraint n))) := by
  classical
  exact Finset.univ.filter fun i => (crownAffineSlackFamily n).tightlyHolds F i

private noncomputable def crownFaceCode (n : ℕ) (F : CrownExposedFace n) :
    Option (Finset (Fin (Fintype.card (CrownConstraint n)))) := by
  classical
  exact if F.1.Nonempty then some (crownActiveMask n F.1) else none

/-- Actual crown exposed faces form a finite family.  Nonempty faces inject into finite masks of
    tight defining inequalities; the empty face occupies the remaining option. -/
theorem finite_crown_exposed_faces (n : ℕ) : Finite (CrownExposedFace n) := by
  have crown_affine_slack_feasible_eq (n : ℕ) :
      (crownAffineSlackFamily n).feasible = crownOrderPolytope n := by
    classical
    ext x
    let e := Fintype.equivFin (CrownConstraint n)
    constructor
    · intro hx
      constructor
      · intro i
        constructor
        · have h := hx (e (Sum.inl i))
          simpa [crownAffineSlackFamily, crownConstraintSlack, e] using h
        · have h := hx (e (Sum.inr (Sum.inl i)))
          simpa [crownAffineSlackFamily, crownConstraintSlack, e] using h
      · intro i j hij
        let p : {p : Fin (2 * n) × Fin (2 * n) // crownRelation n p.1 p.2} :=
          ⟨(i, j), hij⟩
        have h := hx (e (Sum.inr (Sum.inr p)))
        simpa [crownAffineSlackFamily, crownConstraintSlack, e, p] using h
    · rintro ⟨hbounds, horder⟩ i
      let c := e.symm i
      have hi : i = e c := by simp [c]
      rw [hi]
      rcases c with i | i | p
      · simpa [crownAffineSlackFamily, crownConstraintSlack, e] using (hbounds i).1
      · simpa [crownAffineSlackFamily, crownConstraintSlack, e] using (hbounds i).2
      · simpa [crownAffineSlackFamily, crownConstraintSlack, e] using
          (sub_nonneg.mpr (horder p.1.1 p.1.2 p.2))
  classical
  apply Finite.of_injective (crownFaceCode n)
  intro F G hcode
  apply Subtype.ext
  by_cases hF : F.1.Nonempty
  · by_cases hG : G.1.Nonempty
    · have hmask : crownActiveMask n F.1 = crownActiveMask n G.1 := by
        simpa [crownFaceCode, hF, hG] using hcode
      have htight (i : Fin (Fintype.card (CrownConstraint n))) :
          (crownAffineSlackFamily n).tightlyHolds F.1 i ↔
            (crownAffineSlackFamily n).tightlyHolds G.1 i := by
        have hi := Finset.ext_iff.mp hmask i
        simpa [crownActiveMask] using hi
      obtain ⟨f, hf⟩ := hF
      obtain ⟨g, hg⟩ := hG
      have hFex : IsExposed ℝ (crownAffineSlackFamily n).feasible F.1 := by
        simpa [crown_affine_slack_feasible_eq] using F.2
      have hGex : IsExposed ℝ (crownAffineSlackFamily n).feasible G.1 := by
        simpa [crown_affine_slack_feasible_eq] using G.2
      have hFact := exposed_eq_active_of_finite_slacks
        (crownAffineSlackFamily n) F.1 hFex f hf
      have hGact := exposed_eq_active_of_finite_slacks
        (crownAffineSlackFamily n) G.1 hGex g hg
      rw [hFact, hGact]
      ext z
      constructor
      · rintro ⟨hz, hactive⟩
        refine ⟨hz, ?_⟩
        intro i hi
        exact hactive i ((htight i).mpr hi)
      · rintro ⟨hz, hactive⟩
        refine ⟨hz, ?_⟩
        intro i hi
        exact hactive i ((htight i).mp hi)
    · simp [crownFaceCode, hF, hG] at hcode
  · by_cases hG : G.1.Nonempty
    · simp [crownFaceCode, hF, hG] at hcode
    · have hFempty : F.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
      have hGempty : G.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hG
      exact hFempty.trans hGempty.symm
/-- The crown augmented by a bottom and a top vertex. -/
inductive CrownAugmentedVertex (n : ℕ)
  | bottom
  | vertex (i : Fin (2 * n))
  | top
  deriving DecidableEq, Fintype

/-- Extend crown coordinates by the fixed bottom coordinate zero and top coordinate one. -/
def augmentedCoordinate {n : ℕ} (x : Fin (2 * n) → ℝ) : CrownAugmentedVertex n → ℝ
  | .bottom => 0
  | .vertex i => x i
  | .top => 1

/-- The source-specific order on the augmented crown.  Since the crown has height two, its only
    nontrivial interior comparisons are the defining crown relations. -/
def crownAugmentedLE {n : ℕ} : CrownAugmentedVertex n → CrownAugmentedVertex n → Prop
  | .bottom, _ => True
  | _, .top => True
  | .vertex i, .vertex j => i = j ∨ crownRelation n i j
  | _, _ => False

/-- Two augmented vertices are tightly related on a face when they are comparable and their
    extended coordinates agree at every point of the face. -/
def crownFaceTightRel {n : ℕ} (F : CrownExposedFace n)
    (u v : CrownAugmentedVertex n) : Prop :=
  crownAugmentedLE u v ∧ ∀ x, x ∈ F.1 → augmentedCoordinate x u = augmentedCoordinate x v

/-- The tight comparable-pair graph of an actual crown exposed face. -/
def crownFaceTightGraph {n : ℕ} (F : CrownExposedFace n) :
    SimpleGraph (CrownAugmentedVertex n) :=
  SimpleGraph.fromRel (crownFaceTightRel F)

/-- Every point of an actual exposed face is constant on each connected block of its tight
    comparable-pair graph. -/
theorem augmentedCoordinate_eq_of_tightComponent {n : ℕ} (F : CrownExposedFace n)
    {u v : CrownAugmentedVertex n}
    (hcomponent : (crownFaceTightGraph F).connectedComponentMk u =
      (crownFaceTightGraph F).connectedComponentMk v)
    {x : Fin (2 * n) → ℝ} (hx : x ∈ F.1) :
    augmentedCoordinate x u = augmentedCoordinate x v := by
  have crownFaceTightGraph_adj_eq {n : ℕ} (F : CrownExposedFace n)
      {u v : CrownAugmentedVertex n} (huv : (crownFaceTightGraph F).Adj u v)
      {x : Fin (2 * n) → ℝ} (hx : x ∈ F.1) :
      augmentedCoordinate x u = augmentedCoordinate x v := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp huv with ⟨_, h | h⟩
    · exact h.2 x hx
    · exact (h.2 x hx).symm
  have hreach : (crownFaceTightGraph F).Reachable u v :=
    SimpleGraph.ConnectedComponent.exact hcomponent
  have walk_eq {a b : CrownAugmentedVertex n}
      (p : (crownFaceTightGraph F).Walk a b) :
      augmentedCoordinate x a = augmentedCoordinate x b := by
    induction p with
    | nil => rfl
    | cons h p ih => exact (crownFaceTightGraph_adj_eq F h hx).trans ih
  exact walk_eq hreach.some
end D5.S3.Combinatorics.Geometry.CrownOrderPolytope

end

noncomputable section
namespace D5.S3.Combinatorics.Geometry.CrownOrderPolytope

open scoped BigOperators

/-- The blocks cut out by the tight comparable-pair graph of an actual crown face. -/
abbrev CrownFaceBlock {n : ℕ} (F : CrownExposedFace n) :=
  (crownFaceTightGraph F).ConnectedComponent

/-- A block precedes another when some augmented crown comparison crosses between them. -/
def crownFaceBlockRel {n : ℕ} (F : CrownExposedFace n)
    (C D : CrownFaceBlock F) : Prop :=
  ∃ u v : CrownAugmentedVertex n,
    (crownFaceTightGraph F).connectedComponentMk u = C ∧
      (crownFaceTightGraph F).connectedComponentMk v = D ∧ crownAugmentedLE u v

/-- The quotient order candidate on tight blocks is the reflexive transitive closure of the
    comparisons crossing between blocks. -/
def crownFaceBlockLE {n : ℕ} (F : CrownExposedFace n) :
    CrownFaceBlock F → CrownFaceBlock F → Prop :=
  Relation.ReflTransGen (crownFaceBlockRel F)

private theorem augmentedCoordinate_le_of_faceBlockRel {n : ℕ} (F : CrownExposedFace n)
    {C D : CrownFaceBlock F} (hCD : crownFaceBlockRel F C D)
    {a b : CrownAugmentedVertex n}
    (ha : (crownFaceTightGraph F).connectedComponentMk a = C)
    (hb : (crownFaceTightGraph F).connectedComponentMk b = D)
    {x : Fin (2 * n) → ℝ} (hx : x ∈ F.1) :
    augmentedCoordinate x a ≤ augmentedCoordinate x b := by
  have augmentedCoordinate_mono {n : ℕ} {x : Fin (2 * n) → ℝ}
      (hx : x ∈ crownOrderPolytope n) {u v : CrownAugmentedVertex n}
      (huv : crownAugmentedLE u v) : augmentedCoordinate x u ≤ augmentedCoordinate x v := by
    cases u with
    | bottom =>
        cases v with
        | bottom => simp [augmentedCoordinate]
        | vertex j => exact (hx.1 j).1
        | top => norm_num [augmentedCoordinate]
    | top =>
        cases v with
        | bottom => simp [crownAugmentedLE] at huv
        | vertex j => simp [crownAugmentedLE] at huv
        | top => simp [augmentedCoordinate]
    | vertex i =>
        cases v with
        | bottom => simp [crownAugmentedLE] at huv
        | top => exact (hx.1 i).2
        | vertex j =>
            rcases huv with hij | hij
            · simpa [hij]
            · exact hx.2 i j hij
  obtain ⟨u, v, hu, hv, huv⟩ := hCD
  have hau : augmentedCoordinate x a = augmentedCoordinate x u :=
    augmentedCoordinate_eq_of_tightComponent F (ha.trans hu.symm) hx
  have hbv : augmentedCoordinate x b = augmentedCoordinate x v :=
    augmentedCoordinate_eq_of_tightComponent F (hb.trans hv.symm) hx
  rw [hau, hbv]
  exact augmentedCoordinate_mono (F.2.subset hx) huv
private theorem augmentedCoordinate_le_of_faceBlockLE {n : ℕ} (F : CrownExposedFace n)
    {C D : CrownFaceBlock F} (hCD : crownFaceBlockLE F C D)
    {a b : CrownAugmentedVertex n}
    (ha : (crownFaceTightGraph F).connectedComponentMk a = C)
    (hb : (crownFaceTightGraph F).connectedComponentMk b = D)
    {x : Fin (2 * n) → ℝ} (hx : x ∈ F.1) :
    augmentedCoordinate x a ≤ augmentedCoordinate x b := by
  induction hCD generalizing a b with
  | refl =>
      exact le_of_eq (augmentedCoordinate_eq_of_tightComponent F (ha.trans hb.symm) hx)
  | @tail E D hCE hED ih =>
      obtain ⟨e, he⟩ := Quot.exists_rep E
      exact (ih ha he).trans (augmentedCoordinate_le_of_faceBlockRel F hED he hb hx)

private theorem faceBlockRel_eq_of_reverse {n : ℕ} (F : CrownExposedFace n)
    {C D : CrownFaceBlock F} (hCD : crownFaceBlockRel F C D)
    (hDC : crownFaceBlockLE F D C) : C = D := by
  have augmentedCoordinate_mono {n : ℕ} {x : Fin (2 * n) → ℝ}
      (hx : x ∈ crownOrderPolytope n) {u v : CrownAugmentedVertex n}
      (huv : crownAugmentedLE u v) : augmentedCoordinate x u ≤ augmentedCoordinate x v := by
    cases u with
    | bottom =>
        cases v with
        | bottom => simp [augmentedCoordinate]
        | vertex j => exact (hx.1 j).1
        | top => norm_num [augmentedCoordinate]
    | top =>
        cases v with
        | bottom => simp [crownAugmentedLE] at huv
        | vertex j => simp [crownAugmentedLE] at huv
        | top => simp [augmentedCoordinate]
    | vertex i =>
        cases v with
        | bottom => simp [crownAugmentedLE] at huv
        | top => exact (hx.1 i).2
        | vertex j =>
            rcases huv with hij | hij
            · simpa [hij]
            · exact hx.2 i j hij
  obtain ⟨u, v, hu, hv, huv⟩ := hCD
  by_cases huv_eq : u = v
  · subst v
    exact hu.symm.trans hv
  have heq : ∀ x, x ∈ F.1 → augmentedCoordinate x u = augmentedCoordinate x v := by
    intro x hx
    apply le_antisymm
    · exact augmentedCoordinate_mono (F.2.subset hx) huv
    · exact augmentedCoordinate_le_of_faceBlockLE F hDC hv hu hx
  have hadj : (crownFaceTightGraph F).Adj u v := by
    rw [crownFaceTightGraph, SimpleGraph.fromRel_adj]
    exact ⟨huv_eq, Or.inl ⟨huv, heq⟩⟩
  exact hu.symm.trans <|
    (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hv
/-- For every actual face, directed cycles in the quotient block relation collapse to
    one tight component.  Thus the reflexive transitive quotient relation is antisymmetric. -/
theorem crownFaceBlockLE_antisymm {n : ℕ} (F : CrownExposedFace n) :
    ∀ {C D : CrownFaceBlock F}, crownFaceBlockLE F C D →
      crownFaceBlockLE F D C → C = D := by
  intro C D hCD hDC
  induction hCD with
  | refl => rfl
  | @tail E D hCE hED ih =>
      have hEC : crownFaceBlockLE F E C :=
        (Relation.ReflTransGen.single hED).trans hDC
      have hCE_eq : C = E := ih hEC
      subst E
      exact faceBlockRel_eq_of_reverse F hED hDC

/-- An actual crown face has a finite partial order of tight connected blocks. -/
noncomputable def crownFaceBlockPartialOrder {n : ℕ} (F : CrownExposedFace n) :
    PartialOrder (CrownFaceBlock F) where
  le := crownFaceBlockLE F
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ := crownFaceBlockLE_antisymm F

/-- The graph of comparable pairs that lie in the same block of a partition. -/
def crownPartitionGraph {n : ℕ} (s : Setoid (CrownAugmentedVertex n)) :
    SimpleGraph (CrownAugmentedVertex n) :=
  SimpleGraph.fromRel fun u v => s.r u v ∧ crownAugmentedLE u v

/-- The directed relation induced between the quotient blocks of an augmented-crown partition. -/
def crownPartitionBlockRel {n : ℕ} (s : Setoid (CrownAugmentedVertex n))
    (C D : Quotient s) : Prop :=
  ∃ u v : CrownAugmentedVertex n,
    Quotient.mk'' u = C ∧ Quotient.mk'' v = D ∧ crownAugmentedLE u v

/-- Reachability in the directed quotient relation of an augmented-crown partition. -/
def crownPartitionBlockLE {n : ℕ} (s : Setoid (CrownAugmentedVertex n)) :
    Quotient s → Quotient s → Prop :=
  Relation.ReflTransGen (crownPartitionBlockRel s)

/-- A source-specific connected compatible partition of the augmented crown.  Connectedness says
    that each equivalence class is generated by comparable pairs internal to that class;
    compatibility says that the induced directed quotient relation has no nontrivial cycle. -/
structure CrownConnectedCompatiblePartition (n : ℕ) where
  toSetoid : Setoid (CrownAugmentedVertex n)
  connected : ∀ u v, toSetoid.r u v ↔ (crownPartitionGraph toSetoid).Reachable u v
  compatible : ∀ {C D : Quotient toSetoid}, crownPartitionBlockLE toSetoid C D →
    crownPartitionBlockLE toSetoid D C → C = D

/-- Compatibility equips the finite quotient blocks of a CCP with their induced partial order. -/
noncomputable def CrownConnectedCompatiblePartition.blockPartialOrder {n : ℕ}
    (P : CrownConnectedCompatiblePartition n) : PartialOrder (Quotient P.toSetoid) where
  le := crownPartitionBlockLE P.toSetoid
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ := P.compatible

private def crownFaceSetoid {n : ℕ} (F : CrownExposedFace n) :
    Setoid (CrownAugmentedVertex n) :=
  (crownFaceTightGraph F).reachableSetoid

private theorem crownFace_partitionGraph_reachable {n : ℕ} (F : CrownExposedFace n)
    (u v : CrownAugmentedVertex n) :
    (crownPartitionGraph (crownFaceSetoid F)).Reachable u v ↔
      (crownFaceTightGraph F).Reachable u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c hab p ih =>
        have hab' : (crownFaceTightGraph F).Reachable a b := by
          rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨_, h | h⟩
          · exact h.1
          · exact h.1.symm
        exact hab'.trans ih
  · intro huv
    apply huv.mono
    intro a b hab
    rw [crownPartitionGraph, SimpleGraph.fromRel_adj]
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl ⟨hab.reachable, h.1⟩⟩
    · exact ⟨hne, Or.inr ⟨hab.reachable.symm, h.1⟩⟩

/-- Every actual crown exposed face determines a connected compatible partition: its blocks are
    exactly the connected components of the tight comparable-pair graph. -/
noncomputable def crownFacePartition {n : ℕ} (F : CrownExposedFace n) :
    CrownConnectedCompatiblePartition n where
  toSetoid := crownFaceSetoid F
  connected u v := (crownFace_partitionGraph_reachable F u v).symm
  compatible := by
    intro C D hCD hDC
    exact crownFaceBlockLE_antisymm F hCD hDC

/-- The quotient block containing the augmented bottom vertex. -/
def crownPartitionBottomBlock {n : ℕ} (P : CrownConnectedCompatiblePartition n) :
    Quotient P.toSetoid :=
  Quotient.mk'' CrownAugmentedVertex.bottom

/-- The quotient block containing the augmented top vertex. -/
def crownPartitionTopBlock {n : ℕ} (P : CrownConnectedCompatiblePartition n) :
    Quotient P.toSetoid :=
  Quotient.mk'' CrownAugmentedVertex.top

private def linearExtensionFintype (α : Type*) [Fintype α] : Fintype (LinearExtension α) :=
  Fintype.ofEquiv α
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The strict integer rank of a block in a fixed linear extension of the finite quotient order. -/
noncomputable def crownPartitionBlockRank {n : ℕ} (P : CrownConnectedCompatiblePartition n)
    (C : Quotient P.toSetoid) : ℕ := by
  letI := P.blockPartialOrder
  letI : Fintype (Quotient P.toSetoid) := Fintype.ofFinite _
  letI : Fintype (LinearExtension (Quotient P.toSetoid)) := linearExtensionFintype _
  exact ((monoEquivOfFin (LinearExtension (Quotient P.toSetoid)) rfl).symm
    (toLinearExtension C)).val

/-- Normalize linear-extension ranks so that the bottom and top blocks have coordinates zero and
    one.  It is used only when those endpoint blocks are distinct. -/
noncomputable def crownPartitionRankPoint {n : ℕ} (P : CrownConnectedCompatiblePartition n) :
    Fin (2 * n) → ℝ := fun i =>
  ((crownPartitionBlockRank P (Quotient.mk'' (.vertex i)) : ℝ) -
      crownPartitionBlockRank P (crownPartitionBottomBlock P)) /
    ((crownPartitionBlockRank P (crownPartitionTopBlock P) : ℝ) -
      crownPartitionBlockRank P (crownPartitionBottomBlock P))

private def crownComparableTightSet {n : ℕ} (u v : CrownAugmentedVertex n) :
    Set (Fin (2 * n) → ℝ) :=
  {x | x ∈ crownOrderPolytope n ∧ augmentedCoordinate x u = augmentedCoordinate x v}

private theorem crownComparableTightSet_isExposed {n : ℕ} {u v : CrownAugmentedVertex n}
    (huv : crownAugmentedLE u v) :
    IsExposed ℝ (crownOrderPolytope n) (crownComparableTightSet u v) := by
  have zero_mem_crown_order_polytope (n : ℕ) :
      (0 : Fin (2 * n) → ℝ) ∈ crownOrderPolytope n := by
    constructor
    · intro i
      simp
    · intro i j hij
      simp
  have one_mem_crown_order_polytope (n : ℕ) :
      (1 : Fin (2 * n) → ℝ) ∈ crownOrderPolytope n := by
    constructor
    · intro i
      simp
    · intro i j hij
      simp
  cases u with
  | bottom =>
      cases v with
      | bottom =>
          simpa [crownComparableTightSet, augmentedCoordinate] using
            (IsExposed.refl (𝕜 := ℝ) (crownOrderPolytope n))
      | vertex j =>
          intro _
          refine ⟨-(ContinuousLinearMap.proj j), ?_⟩
          ext x
          constructor
          · rintro ⟨hx, heq⟩
            refine ⟨hx, ?_⟩
            intro y hy
            simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.proj_apply]
            have hxj : x j = 0 := by simpa [augmentedCoordinate] using heq.symm
            linarith [(hy.1 j).1]
          · rintro ⟨hx, hmax⟩
            refine ⟨hx, ?_⟩
            have hzero := hmax 0 (zero_mem_crown_order_polytope n)
            simp only [map_zero, ContinuousLinearMap.neg_apply,
              ContinuousLinearMap.proj_apply, Pi.zero_apply, neg_zero] at hzero
            have hxnonneg := (hx.1 j).1
            simp only [augmentedCoordinate]
            linarith
      | top =>
          simpa [crownComparableTightSet, augmentedCoordinate] using
            (isExposed_empty (𝕜 := ℝ) (A := crownOrderPolytope n))
  | vertex i =>
      cases v with
      | bottom => simp [crownAugmentedLE] at huv
      | top =>
          intro _
          refine ⟨ContinuousLinearMap.proj i, ?_⟩
          ext x
          constructor
          · rintro ⟨hx, heq⟩
            refine ⟨hx, ?_⟩
            intro y hy
            simp only [ContinuousLinearMap.proj_apply]
            have hxi : x i = 1 := by simpa [augmentedCoordinate] using heq
            linarith [(hy.1 i).2]
          · rintro ⟨hx, hmax⟩
            refine ⟨hx, ?_⟩
            have hone := hmax 1 (one_mem_crown_order_polytope n)
            simp only [ContinuousLinearMap.proj_apply, Pi.one_apply] at hone
            have hxle := (hx.1 i).2
            simp only [augmentedCoordinate]
            linarith
      | vertex j =>
          rcases huv with rfl | hij
          · simpa [crownComparableTightSet] using
              (IsExposed.refl (𝕜 := ℝ) (crownOrderPolytope n))
          · intro _
            refine ⟨(ContinuousLinearMap.proj (R := ℝ) i :
              (Fin (2 * n) → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j, ?_⟩
            ext x
            constructor
            · rintro ⟨hx, heq⟩
              refine ⟨hx, ?_⟩
              intro y hy
              simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply]
              have hxy : x i = x j := by simpa [augmentedCoordinate] using heq
              linarith [hy.2 i j hij]
            · rintro ⟨hx, hmax⟩
              refine ⟨hx, ?_⟩
              have hzero := hmax 0 (zero_mem_crown_order_polytope n)
              simp only [map_zero, ContinuousLinearMap.sub_apply,
                ContinuousLinearMap.proj_apply, Pi.zero_apply, sub_self] at hzero
              have hxle := hx.2 i j hij
              simp only [augmentedCoordinate]
              linarith
  | top =>
      cases v with
      | bottom => simp [crownAugmentedLE] at huv
      | vertex j => simp [crownAugmentedLE] at huv
      | top =>
          simpa [crownComparableTightSet, augmentedCoordinate] using
            (IsExposed.refl (𝕜 := ℝ) (crownOrderPolytope n))
private noncomputable def crownPartitionInternalPairs {n : ℕ}
    (P : CrownConnectedCompatiblePartition n) :
    Finset (CrownAugmentedVertex n × CrownAugmentedVertex n) := by
  classical
  exact Finset.univ.filter fun p => P.toSetoid.r p.1 p.2 ∧ crownAugmentedLE p.1 p.2

/-- The actual polytope subset cut out by all comparable equalities internal to a CCP. -/
noncomputable def crownPartitionFaceSet {n : ℕ} (P : CrownConnectedCompatiblePartition n) :
    Set (Fin (2 * n) → ℝ) :=
  ⋂₀ ((crownPartitionInternalPairs P).image fun p => crownComparableTightSet p.1 p.2 :
    Finset (Set (Fin (2 * n) → ℝ)))

/-- The inverse subset attached to a CCP is an actual exposed face of the crown order polytope. -/
theorem crownPartitionFaceSet_isExposed {n : ℕ} (P : CrownConnectedCompatiblePartition n) :
    IsExposed ℝ (crownOrderPolytope n) (crownPartitionFaceSet P) := by
  classical
  apply IsExposed.sInter
  · refine Finset.image_nonempty.mpr ⟨(.bottom, .bottom), ?_⟩
    rw [crownPartitionInternalPairs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, P.toSetoid.refl _, by simp [crownAugmentedLE]⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨p, hp, rfl⟩
    exact crownComparableTightSet_isExposed (Finset.mem_filter.mp hp).2.2

/-- Membership in the inverse face means feasibility together with constancy on every CCP block. -/
theorem mem_crownPartitionFaceSet_iff {n : ℕ} (P : CrownConnectedCompatiblePartition n)
    (x : Fin (2 * n) → ℝ) :
    x ∈ crownPartitionFaceSet P ↔
      x ∈ crownOrderPolytope n ∧ ∀ u v, P.toSetoid.r u v →
        augmentedCoordinate x u = augmentedCoordinate x v := by
  classical
  constructor
  · intro hx
    have hmem (u v : CrownAugmentedVertex n) (hrel : P.toSetoid.r u v)
        (hle : crownAugmentedLE u v) : x ∈ crownComparableTightSet u v := by
      rw [crownPartitionFaceSet, Set.mem_sInter] at hx
      apply hx
      apply Finset.mem_coe.mpr
      apply Finset.mem_image.mpr
      refine ⟨(u, v), ?_, rfl⟩
      rw [crownPartitionInternalPairs, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hrel, hle⟩
    have hpoly : x ∈ crownOrderPolytope n :=
      (hmem .bottom .bottom (P.toSetoid.refl _) (by simp [crownAugmentedLE])).1
    refine ⟨hpoly, ?_⟩
    intro u v huv
    have hreach := (P.connected u v).mp huv
    have walk_eq {a b : CrownAugmentedVertex n}
        (p : (crownPartitionGraph P.toSetoid).Walk a b) :
        augmentedCoordinate x a = augmentedCoordinate x b := by
      induction p with
      | nil => rfl
      | @cons a b c hab p ih =>
          have hab_eq : augmentedCoordinate x a = augmentedCoordinate x b := by
            rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨_, h | h⟩
            · exact (hmem a b h.1 h.2).2
            · exact (hmem b a h.1 h.2).2.symm
          exact hab_eq.trans ih
    exact walk_eq hreach.some
  · rintro ⟨hpoly, hblocks⟩
    rw [crownPartitionFaceSet, Set.mem_sInter]
    intro B hB
    have hB' := Finset.mem_coe.mp hB
    rcases Finset.mem_image.mp hB' with ⟨p, hp, rfl⟩
    exact ⟨hpoly, hblocks p.1 p.2 (Finset.mem_filter.mp hp).2.1⟩

/-- The actual exposed face inverse to a connected compatible partition. -/
noncomputable def crownPartitionFace {n : ℕ} (P : CrownConnectedCompatiblePartition n) :
    CrownExposedFace n :=
  ⟨crownPartitionFaceSet P, crownPartitionFaceSet_isExposed P⟩

/-- The tight graph of the inverse face has exactly the prescribed connected blocks. -/
theorem crownPartitionFace_tightComponent_iff {n : ℕ}
    (P : CrownConnectedCompatiblePartition n) (u v : CrownAugmentedVertex n) :
    (crownFaceTightGraph (crownPartitionFace P)).Reachable u v ↔ P.toSetoid.r u v := by
  have crownFaceTightGraph_adj_eq {n : ℕ} (F : CrownExposedFace n)
      {u v : CrownAugmentedVertex n} (huv : (crownFaceTightGraph F).Adj u v)
      {x : Fin (2 * n) → ℝ} (hx : x ∈ F.1) :
      augmentedCoordinate x u = augmentedCoordinate x v := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp huv with ⟨_, h | h⟩
    · exact h.2 x hx
    · exact (h.2 x hx).symm
  have crownPartition_bottom_le {n : ℕ} (P : CrownConnectedCompatiblePartition n)
      (C : Quotient P.toSetoid) :
      crownPartitionBlockLE P.toSetoid (crownPartitionBottomBlock P) C := by
    refine Quotient.inductionOn C ?_
    intro v
    apply Relation.ReflTransGen.single
    exact ⟨.bottom, v, rfl, rfl, by simp [crownAugmentedLE]⟩
  have crownPartition_le_top {n : ℕ} (P : CrownConnectedCompatiblePartition n)
      (C : Quotient P.toSetoid) :
      crownPartitionBlockLE P.toSetoid C (crownPartitionTopBlock P) := by
    refine Quotient.inductionOn C ?_
    intro v
    apply Relation.ReflTransGen.single
    refine ⟨v, .top, rfl, rfl, ?_⟩
    cases v <;> simp [crownAugmentedLE]
  have crownPartitionBlockRank_mono {n : ℕ} (P : CrownConnectedCompatiblePartition n)
      {C D : Quotient P.toSetoid} (hCD : crownPartitionBlockLE P.toSetoid C D) :
      crownPartitionBlockRank P C ≤ crownPartitionBlockRank P D := by
    letI := P.blockPartialOrder
    letI : Fintype (Quotient P.toSetoid) := Fintype.ofFinite _
    letI : Fintype (LinearExtension (Quotient P.toSetoid)) :=
        Fintype.ofEquiv (Quotient P.toSetoid)
          { toFun := fun x => x
            invFun := fun x => x
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
    let e := monoEquivOfFin (LinearExtension (Quotient P.toSetoid)) rfl
    have hlinear : toLinearExtension C ≤ toLinearExtension D := toLinearExtension.monotone hCD
    have hfin : e.symm (toLinearExtension C) ≤ e.symm (toLinearExtension D) :=
      e.symm.monotone hlinear
    change (e.symm (toLinearExtension C)).val ≤ (e.symm (toLinearExtension D)).val
    exact hfin
  have crownPartitionBlockRank_injective {n : ℕ}
      (P : CrownConnectedCompatiblePartition n) :
      Function.Injective (crownPartitionBlockRank P) := by
    intro C D h
    letI := P.blockPartialOrder
    unfold crownPartitionBlockRank at h
    have hCD : toLinearExtension C = toLinearExtension D :=
      OrderIso.injective _ (Fin.ext h)
    exact hCD
  have crownPartition_rank_denominator_pos {n : ℕ}
      (P : CrownConnectedCompatiblePartition n)
      (hendpoints : crownPartitionBottomBlock P ≠ crownPartitionTopBlock P) :
      (0 : ℝ) < (crownPartitionBlockRank P (crownPartitionTopBlock P) : ℝ) -
        crownPartitionBlockRank P (crownPartitionBottomBlock P) := by
    have hle := crownPartitionBlockRank_mono P
      (crownPartition_bottom_le P (crownPartitionTopBlock P))
    have hne : crownPartitionBlockRank P (crownPartitionBottomBlock P) ≠
        crownPartitionBlockRank P (crownPartitionTopBlock P) :=
      fun h => hendpoints (crownPartitionBlockRank_injective P h)
    have hlt := lt_of_le_of_ne hle hne
    have hltR : (crownPartitionBlockRank P (crownPartitionBottomBlock P) : ℝ) <
        crownPartitionBlockRank P (crownPartitionTopBlock P) := by
      exact_mod_cast hlt
    linarith
  have crownPartition_block_le_of_augmentedLE {n : ℕ}
      (P : CrownConnectedCompatiblePartition n) {u v : CrownAugmentedVertex n}
      (huv : crownAugmentedLE u v) :
      crownPartitionBlockLE P.toSetoid (Quotient.mk'' u) (Quotient.mk'' v) := by
    exact
      Relation.ReflTransGen.single ⟨u, v, rfl, rfl, huv⟩
  have crownPartitionRankPoint_mem {n : ℕ} (P : CrownConnectedCompatiblePartition n)
      (hendpoints : crownPartitionBottomBlock P ≠ crownPartitionTopBlock P) :
      crownPartitionRankPoint P ∈ crownOrderPolytope n := by
    have hden := crownPartition_rank_denominator_pos P hendpoints
    constructor
    · intro i
      have hbottom := crownPartitionBlockRank_mono P
        (crownPartition_bottom_le P (Quotient.mk'' (.vertex i)))
      have htop := crownPartitionBlockRank_mono P
        (crownPartition_le_top P (Quotient.mk'' (.vertex i)))
      have hbottomR : (crownPartitionBlockRank P (crownPartitionBottomBlock P) : ℝ) ≤
          crownPartitionBlockRank P (Quotient.mk'' (.vertex i)) := by
        exact_mod_cast hbottom
      have htopR : (crownPartitionBlockRank P (Quotient.mk'' (.vertex i)) : ℝ) ≤
          crownPartitionBlockRank P (crownPartitionTopBlock P) := by
        exact_mod_cast htop
      constructor
      · apply div_nonneg
        · exact sub_nonneg.mpr hbottomR
        · exact le_of_lt hden
      · apply (div_le_one hden).2
        linarith
    · intro i j hij
      have hmono := crownPartitionBlockRank_mono P
        (crownPartition_block_le_of_augmentedLE P
          (u := CrownAugmentedVertex.vertex i) (v := CrownAugmentedVertex.vertex j) (Or.inr hij))
      have hmonoR : (crownPartitionBlockRank P (Quotient.mk'' (.vertex i)) : ℝ) ≤
          crownPartitionBlockRank P (Quotient.mk'' (.vertex j)) := by
        exact_mod_cast hmono
      apply (div_le_div_iff_of_pos_right hden).2
      linarith
  have augmentedCoordinate_crownPartitionRankPoint {n : ℕ}
      (P : CrownConnectedCompatiblePartition n)
      (hendpoints : crownPartitionBottomBlock P ≠ crownPartitionTopBlock P)
      (u : CrownAugmentedVertex n) :
      augmentedCoordinate (crownPartitionRankPoint P) u =
        ((crownPartitionBlockRank P (Quotient.mk'' u) : ℝ) -
            crownPartitionBlockRank P (crownPartitionBottomBlock P)) /
          ((crownPartitionBlockRank P (crownPartitionTopBlock P) : ℝ) -
            crownPartitionBlockRank P (crownPartitionBottomBlock P)) := by
    have hden := (crownPartition_rank_denominator_pos P hendpoints).ne'
    cases u with
    | bottom => simp [augmentedCoordinate, crownPartitionBottomBlock]
    | vertex i => rfl
    | top =>
        simp only [augmentedCoordinate, crownPartitionTopBlock]
        exact (div_self hden).symm
  have augmentedCoordinate_crownPartitionRankPoint_eq_iff {n : ℕ}
      (P : CrownConnectedCompatiblePartition n)
      (hendpoints : crownPartitionBottomBlock P ≠ crownPartitionTopBlock P)
      (u v : CrownAugmentedVertex n) :
      augmentedCoordinate (crownPartitionRankPoint P) u =
        augmentedCoordinate (crownPartitionRankPoint P) v ↔ P.toSetoid.r u v := by
    rw [augmentedCoordinate_crownPartitionRankPoint P hendpoints u,
      augmentedCoordinate_crownPartitionRankPoint P hendpoints v]
    have hden := (crownPartition_rank_denominator_pos P hendpoints).ne'
    constructor
    · intro h
      have hnum : (crownPartitionBlockRank P (Quotient.mk'' u) : ℝ) -
          crownPartitionBlockRank P (crownPartitionBottomBlock P) =
          (crownPartitionBlockRank P (Quotient.mk'' v) : ℝ) -
            crownPartitionBlockRank P (crownPartitionBottomBlock P) :=
        (div_left_inj' hden).mp h
      have hrank : crownPartitionBlockRank P (Quotient.mk'' u) =
          crownPartitionBlockRank P (Quotient.mk'' v) := by
        exact_mod_cast (sub_left_inj.mp hnum)
      exact Quotient.exact (crownPartitionBlockRank_injective P hrank)
    · intro huv
      exact congrArg (fun C =>
        ((crownPartitionBlockRank P C : ℝ) -
            crownPartitionBlockRank P (crownPartitionBottomBlock P)) /
          ((crownPartitionBlockRank P (crownPartitionTopBlock P) : ℝ) -
            crownPartitionBlockRank P (crownPartitionBottomBlock P))) (Quotient.sound huv)
  have crownPartition_all_related_of_endpoints_eq {n : ℕ}
      (P : CrownConnectedCompatiblePartition n)
      (hendpoints : crownPartitionBottomBlock P = crownPartitionTopBlock P)
      (u v : CrownAugmentedVertex n) : P.toSetoid.r u v := by
    apply Quotient.exact
    apply P.compatible
    · exact (crownPartition_le_top P (Quotient.mk'' u)).trans <|
        hendpoints.symm ▸ crownPartition_bottom_le P (Quotient.mk'' v)
    · exact (crownPartition_le_top P (Quotient.mk'' v)).trans <|
        hendpoints.symm ▸ crownPartition_bottom_le P (Quotient.mk'' u)
  classical
  constructor
  · intro huv
    by_cases hendpoints : crownPartitionBottomBlock P = crownPartitionTopBlock P
    · exact crownPartition_all_related_of_endpoints_eq P hendpoints u v
    · have hrank_mem : crownPartitionRankPoint P ∈ (crownPartitionFace P).1 :=
        (mem_crownPartitionFaceSet_iff P _).2
          ⟨crownPartitionRankPoint_mem P hendpoints,
            fun a b hab => (augmentedCoordinate_crownPartitionRankPoint_eq_iff
              P hendpoints a b).2 hab⟩
      have walk_rel {a b : CrownAugmentedVertex n}
          (p : (crownFaceTightGraph (crownPartitionFace P)).Walk a b) :
          P.toSetoid.r a b := by
        induction p with
        | nil => exact P.toSetoid.refl _
        | @cons a b c hab p ih =>
            have hab_eq := crownFaceTightGraph_adj_eq (crownPartitionFace P) hab hrank_mem
            exact P.toSetoid.trans
              ((augmentedCoordinate_crownPartitionRankPoint_eq_iff P hendpoints a b).1 hab_eq) ih
      exact walk_rel huv.some
  · intro huv
    have hreach := (P.connected u v).mp huv
    apply hreach.mono
    intro a b hab
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨hne, h | h⟩
    · rw [crownFaceTightGraph, SimpleGraph.fromRel_adj]
      refine ⟨hne, Or.inl ⟨h.2, ?_⟩⟩
      intro x hx
      exact (mem_crownPartitionFaceSet_iff P x).1 hx |>.2 a b h.1
    · rw [crownFaceTightGraph, SimpleGraph.fromRel_adj]
      refine ⟨hne, Or.inr ⟨h.2, ?_⟩⟩
      intro x hx
      exact (mem_crownPartitionFaceSet_iff P x).1 hx |>.2 b a h.1
private theorem crownFace_mem_of_partition_constraints {n : ℕ} (F : CrownExposedFace n)
    (hF : F.1.Nonempty) {x : Fin (2 * n) → ℝ}
    (hxpoly : x ∈ crownOrderPolytope n)
    (hxblocks : ∀ u v, (crownFaceTightGraph F).Reachable u v →
      augmentedCoordinate x u = augmentedCoordinate x v) : x ∈ F.1 := by
  have crown_affine_slack_feasible_eq (n : ℕ) :
      (crownAffineSlackFamily n).feasible = crownOrderPolytope n := by
    classical
    ext x
    let e := Fintype.equivFin (CrownConstraint n)
    constructor
    · intro hx
      constructor
      · intro i
        constructor
        · have h := hx (e (Sum.inl i))
          simpa [crownAffineSlackFamily, crownConstraintSlack, e] using h
        · have h := hx (e (Sum.inr (Sum.inl i)))
          simpa [crownAffineSlackFamily, crownConstraintSlack, e] using h
      · intro i j hij
        let p : {p : Fin (2 * n) × Fin (2 * n) // crownRelation n p.1 p.2} :=
          ⟨(i, j), hij⟩
        have h := hx (e (Sum.inr (Sum.inr p)))
        simpa [crownAffineSlackFamily, crownConstraintSlack, e, p] using h
    · rintro ⟨hbounds, horder⟩ i
      let c := e.symm i
      have hi : i = e c := by simp [c]
      rw [hi]
      rcases c with i | i | p
      · simpa [crownAffineSlackFamily, crownConstraintSlack, e] using (hbounds i).1
      · simpa [crownAffineSlackFamily, crownConstraintSlack, e] using (hbounds i).2
      · simpa [crownAffineSlackFamily, crownConstraintSlack, e] using
          (sub_nonneg.mpr (horder p.1.1 p.1.2 p.2))
  classical
  obtain ⟨anchor, hanchor⟩ := hF
  have hFex : IsExposed ℝ (crownAffineSlackFamily n).feasible F.1 := by
    simpa [crown_affine_slack_feasible_eq] using F.2
  rw [exposed_eq_active_of_finite_slacks (crownAffineSlackFamily n) F.1 hFex
    anchor hanchor]
  refine ⟨?_, ?_⟩
  · simpa [crown_affine_slack_feasible_eq] using hxpoly
  · intro i hi
    let e := Fintype.equivFin (CrownConstraint n)
    let c := e.symm i
    have hic : i = e c := by simp [c]
    rw [hic] at hi ⊢
    rcases c with j | j | p
    · have htight : crownFaceTightRel F .bottom (.vertex j) := by
        refine ⟨by simp [crownAugmentedLE], ?_⟩
        intro y hy
        have hz := hi y hy
        simpa [crownAffineSlackFamily, crownConstraintSlack, e,
          augmentedCoordinate] using hz.symm
      have hadj : (crownFaceTightGraph F).Adj .bottom (.vertex j) := by
        rw [crownFaceTightGraph, SimpleGraph.fromRel_adj]
        exact ⟨by simp, Or.inl htight⟩
      have heq := hxblocks .bottom (.vertex j) hadj.reachable
      simpa [crownAffineSlackFamily, crownConstraintSlack, e,
        augmentedCoordinate] using heq.symm
    · have htight : crownFaceTightRel F (.vertex j) .top := by
        refine ⟨by simp [crownAugmentedLE], ?_⟩
        intro y hy
        have hz := hi y hy
        have hyj : y j = 1 := by
          have hz' : 1 - y j = 0 := by
            simpa [crownAffineSlackFamily, crownConstraintSlack, e] using hz
          linarith
        simpa [augmentedCoordinate, hyj]
      have hadj : (crownFaceTightGraph F).Adj (.vertex j) .top := by
        rw [crownFaceTightGraph, SimpleGraph.fromRel_adj]
        exact ⟨by simp, Or.inl htight⟩
      have heq := hxblocks (.vertex j) .top hadj.reachable
      simpa [crownAffineSlackFamily, crownConstraintSlack, e,
        augmentedCoordinate] using sub_eq_zero.mpr heq.symm
    · by_cases hp : p.1.1 = p.1.2
      · simp [crownAffineSlackFamily, crownConstraintSlack, e, hp]
      · have htight : crownFaceTightRel F (.vertex p.1.1) (.vertex p.1.2) := by
          refine ⟨Or.inr p.2, ?_⟩
          intro y hy
          have hz := hi y hy
          have hyij : y p.1.2 - y p.1.1 = 0 := by
            simpa [crownAffineSlackFamily, crownConstraintSlack, e] using hz
          simp only [augmentedCoordinate]
          linarith
        have hadj : (crownFaceTightGraph F).Adj (.vertex p.1.1) (.vertex p.1.2) := by
          rw [crownFaceTightGraph, SimpleGraph.fromRel_adj]
          exact ⟨by simpa using hp, Or.inl htight⟩
        have heq := hxblocks (.vertex p.1.1) (.vertex p.1.2) hadj.reachable
        simpa [crownAffineSlackFamily, crownConstraintSlack, e,
          augmentedCoordinate] using sub_eq_zero.mpr heq.symm
/-- Taking tight blocks of an actual face and then applying the CCP inverse recovers that face. -/
theorem crownPartitionFace_crownFacePartition {n : ℕ} (F : CrownExposedFace n) :
    crownPartitionFace (crownFacePartition F) = F := by
  have crownPartition_bottom_le {n : ℕ} (P : CrownConnectedCompatiblePartition n)
      (C : Quotient P.toSetoid) :
      crownPartitionBlockLE P.toSetoid (crownPartitionBottomBlock P) C := by
    refine Quotient.inductionOn C ?_
    intro v
    apply Relation.ReflTransGen.single
    exact ⟨.bottom, v, rfl, rfl, by simp [crownAugmentedLE]⟩
  have crownPartition_le_top {n : ℕ} (P : CrownConnectedCompatiblePartition n)
      (C : Quotient P.toSetoid) :
      crownPartitionBlockLE P.toSetoid C (crownPartitionTopBlock P) := by
    refine Quotient.inductionOn C ?_
    intro v
    apply Relation.ReflTransGen.single
    refine ⟨v, .top, rfl, rfl, ?_⟩
    cases v <;> simp [crownAugmentedLE]
  have crownPartitionBlockRank_mono {n : ℕ} (P : CrownConnectedCompatiblePartition n)
      {C D : Quotient P.toSetoid} (hCD : crownPartitionBlockLE P.toSetoid C D) :
      crownPartitionBlockRank P C ≤ crownPartitionBlockRank P D := by
    letI := P.blockPartialOrder
    letI : Fintype (Quotient P.toSetoid) := Fintype.ofFinite _
    letI : Fintype (LinearExtension (Quotient P.toSetoid)) :=
        Fintype.ofEquiv (Quotient P.toSetoid)
          { toFun := fun x => x
            invFun := fun x => x
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
    let e := monoEquivOfFin (LinearExtension (Quotient P.toSetoid)) rfl
    have hlinear : toLinearExtension C ≤ toLinearExtension D := toLinearExtension.monotone hCD
    have hfin : e.symm (toLinearExtension C) ≤ e.symm (toLinearExtension D) :=
      e.symm.monotone hlinear
    change (e.symm (toLinearExtension C)).val ≤ (e.symm (toLinearExtension D)).val
    exact hfin
  have crownPartitionBlockRank_injective {n : ℕ}
      (P : CrownConnectedCompatiblePartition n) :
      Function.Injective (crownPartitionBlockRank P) := by
    intro C D h
    letI := P.blockPartialOrder
    unfold crownPartitionBlockRank at h
    have hCD : toLinearExtension C = toLinearExtension D :=
      OrderIso.injective _ (Fin.ext h)
    exact hCD
  have crownPartition_rank_denominator_pos {n : ℕ}
      (P : CrownConnectedCompatiblePartition n)
      (hendpoints : crownPartitionBottomBlock P ≠ crownPartitionTopBlock P) :
      (0 : ℝ) < (crownPartitionBlockRank P (crownPartitionTopBlock P) : ℝ) -
        crownPartitionBlockRank P (crownPartitionBottomBlock P) := by
    have hle := crownPartitionBlockRank_mono P
      (crownPartition_bottom_le P (crownPartitionTopBlock P))
    have hne : crownPartitionBlockRank P (crownPartitionBottomBlock P) ≠
        crownPartitionBlockRank P (crownPartitionTopBlock P) :=
      fun h => hendpoints (crownPartitionBlockRank_injective P h)
    have hlt := lt_of_le_of_ne hle hne
    have hltR : (crownPartitionBlockRank P (crownPartitionBottomBlock P) : ℝ) <
        crownPartitionBlockRank P (crownPartitionTopBlock P) := by
      exact_mod_cast hlt
    linarith
  have crownPartition_block_le_of_augmentedLE {n : ℕ}
      (P : CrownConnectedCompatiblePartition n) {u v : CrownAugmentedVertex n}
      (huv : crownAugmentedLE u v) :
      crownPartitionBlockLE P.toSetoid (Quotient.mk'' u) (Quotient.mk'' v) := by
    exact
      Relation.ReflTransGen.single ⟨u, v, rfl, rfl, huv⟩
  have crownPartitionRankPoint_mem {n : ℕ} (P : CrownConnectedCompatiblePartition n)
      (hendpoints : crownPartitionBottomBlock P ≠ crownPartitionTopBlock P) :
      crownPartitionRankPoint P ∈ crownOrderPolytope n := by
    have hden := crownPartition_rank_denominator_pos P hendpoints
    constructor
    · intro i
      have hbottom := crownPartitionBlockRank_mono P
        (crownPartition_bottom_le P (Quotient.mk'' (.vertex i)))
      have htop := crownPartitionBlockRank_mono P
        (crownPartition_le_top P (Quotient.mk'' (.vertex i)))
      have hbottomR : (crownPartitionBlockRank P (crownPartitionBottomBlock P) : ℝ) ≤
          crownPartitionBlockRank P (Quotient.mk'' (.vertex i)) := by
        exact_mod_cast hbottom
      have htopR : (crownPartitionBlockRank P (Quotient.mk'' (.vertex i)) : ℝ) ≤
          crownPartitionBlockRank P (crownPartitionTopBlock P) := by
        exact_mod_cast htop
      constructor
      · apply div_nonneg
        · exact sub_nonneg.mpr hbottomR
        · exact le_of_lt hden
      · apply (div_le_one hden).2
        linarith
    · intro i j hij
      have hmono := crownPartitionBlockRank_mono P
        (crownPartition_block_le_of_augmentedLE P
          (u := CrownAugmentedVertex.vertex i) (v := CrownAugmentedVertex.vertex j) (Or.inr hij))
      have hmonoR : (crownPartitionBlockRank P (Quotient.mk'' (.vertex i)) : ℝ) ≤
          crownPartitionBlockRank P (Quotient.mk'' (.vertex j)) := by
        exact_mod_cast hmono
      apply (div_le_div_iff_of_pos_right hden).2
      linarith
  have augmentedCoordinate_crownPartitionRankPoint {n : ℕ}
      (P : CrownConnectedCompatiblePartition n)
      (hendpoints : crownPartitionBottomBlock P ≠ crownPartitionTopBlock P)
      (u : CrownAugmentedVertex n) :
      augmentedCoordinate (crownPartitionRankPoint P) u =
        ((crownPartitionBlockRank P (Quotient.mk'' u) : ℝ) -
            crownPartitionBlockRank P (crownPartitionBottomBlock P)) /
          ((crownPartitionBlockRank P (crownPartitionTopBlock P) : ℝ) -
            crownPartitionBlockRank P (crownPartitionBottomBlock P)) := by
    have hden := (crownPartition_rank_denominator_pos P hendpoints).ne'
    cases u with
    | bottom => simp [augmentedCoordinate, crownPartitionBottomBlock]
    | vertex i => rfl
    | top =>
        simp only [augmentedCoordinate, crownPartitionTopBlock]
        exact (div_self hden).symm
  have augmentedCoordinate_crownPartitionRankPoint_eq_iff {n : ℕ}
      (P : CrownConnectedCompatiblePartition n)
      (hendpoints : crownPartitionBottomBlock P ≠ crownPartitionTopBlock P)
      (u v : CrownAugmentedVertex n) :
      augmentedCoordinate (crownPartitionRankPoint P) u =
        augmentedCoordinate (crownPartitionRankPoint P) v ↔ P.toSetoid.r u v := by
    rw [augmentedCoordinate_crownPartitionRankPoint P hendpoints u,
      augmentedCoordinate_crownPartitionRankPoint P hendpoints v]
    have hden := (crownPartition_rank_denominator_pos P hendpoints).ne'
    constructor
    · intro h
      have hnum : (crownPartitionBlockRank P (Quotient.mk'' u) : ℝ) -
          crownPartitionBlockRank P (crownPartitionBottomBlock P) =
          (crownPartitionBlockRank P (Quotient.mk'' v) : ℝ) -
            crownPartitionBlockRank P (crownPartitionBottomBlock P) :=
        (div_left_inj' hden).mp h
      have hrank : crownPartitionBlockRank P (Quotient.mk'' u) =
          crownPartitionBlockRank P (Quotient.mk'' v) := by
        exact_mod_cast (sub_left_inj.mp hnum)
      exact Quotient.exact (crownPartitionBlockRank_injective P hrank)
    · intro huv
      exact congrArg (fun C =>
        ((crownPartitionBlockRank P C : ℝ) -
            crownPartitionBlockRank P (crownPartitionBottomBlock P)) /
          ((crownPartitionBlockRank P (crownPartitionTopBlock P) : ℝ) -
            crownPartitionBlockRank P (crownPartitionBottomBlock P))) (Quotient.sound huv)
  have crownPartition_all_related_of_endpoints_eq {n : ℕ}
      (P : CrownConnectedCompatiblePartition n)
      (hendpoints : crownPartitionBottomBlock P = crownPartitionTopBlock P)
      (u v : CrownAugmentedVertex n) : P.toSetoid.r u v := by
    apply Quotient.exact
    apply P.compatible
    · exact (crownPartition_le_top P (Quotient.mk'' u)).trans <|
        hendpoints.symm ▸ crownPartition_bottom_le P (Quotient.mk'' v)
    · exact (crownPartition_le_top P (Quotient.mk'' v)).trans <|
        hendpoints.symm ▸ crownPartition_bottom_le P (Quotient.mk'' u)
  have crownPartitionFace_nonempty_iff {n : ℕ} (P : CrownConnectedCompatiblePartition n) :
      (crownPartitionFace P).1.Nonempty ↔
        crownPartitionBottomBlock P ≠ crownPartitionTopBlock P := by
    constructor
    · rintro ⟨x, hx⟩ hendpoints
      have hall := crownPartition_all_related_of_endpoints_eq P hendpoints
        CrownAugmentedVertex.bottom CrownAugmentedVertex.top
      have heq := (mem_crownPartitionFaceSet_iff P x).1 hx |>.2 _ _ hall
      norm_num [augmentedCoordinate] at heq
    · intro hendpoints
      refine ⟨crownPartitionRankPoint P, ?_⟩
      exact (mem_crownPartitionFaceSet_iff P _).2
        ⟨crownPartitionRankPoint_mem P hendpoints,
          fun u v huv => (augmentedCoordinate_crownPartitionRankPoint_eq_iff
            P hendpoints u v).2 huv⟩
  apply Subtype.ext
  by_cases hF : F.1.Nonempty
  · ext x
    constructor
    · intro hx
      have hx' := (mem_crownPartitionFaceSet_iff (crownFacePartition F) x).1 hx
      exact crownFace_mem_of_partition_constraints F hF hx'.1 hx'.2
    · intro hx
      apply (mem_crownPartitionFaceSet_iff (crownFacePartition F) x).2
      refine ⟨F.2.subset hx, ?_⟩
      intro u v huv
      exact augmentedCoordinate_eq_of_tightComponent F
        (SimpleGraph.ConnectedComponent.sound huv) hx
  · have hFempty : F.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
    rw [hFempty]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hbottomtop :
        (crownFaceTightGraph F).Reachable .bottom .top := by
      apply SimpleGraph.Adj.reachable
      rw [crownFaceTightGraph, SimpleGraph.fromRel_adj]
      refine ⟨by simp, Or.inl ⟨by simp [crownAugmentedLE], ?_⟩⟩
      intro y hy
      rw [hFempty] at hy
      exact False.elim (by simpa using hy)
    have hendpoints : crownPartitionBottomBlock (crownFacePartition F) =
        crownPartitionTopBlock (crownFacePartition F) :=
      SimpleGraph.ConnectedComponent.sound hbottomtop
    exact ((crownPartitionFace_nonempty_iff (crownFacePartition F)).1 ⟨x, hx⟩) hendpoints
end D5.S3.Combinatorics.Geometry.CrownOrderPolytope

end

noncomputable section
/- Library search (2026-09-19): the pinned Mathlib Composition API supplies positive
   list compositions, blocksFun, and the unrestricted composition equivalence, but no
   fixed-length prescribed-parity count. Repository search found no crown-partition or
   prescribed-parity composition enumeration. The construction below is the reversible
   evenization in Lemma 3.5 of arXiv:2504.05123v3, before cyclic cut multiplicity. -/

namespace D5.S3.Combinatorics.Geometry.CrownOrderPolytopeEnumeration

open scoped BigOperators

/-- A positive ordered composition with its number of blocks fixed in the type. -/
structure IndexedComposition (total length : ℕ) where
  blocks : List ℕ
  blocks_length : blocks.length = length
  blocks_pos : ∀ {a}, a ∈ blocks → 0 < a
  blocks_sum : blocks.sum = total
  deriving DecidableEq

namespace IndexedComposition

/-- The block at a fixed-length index. -/
def block {total length : ℕ} (c : IndexedComposition total length) (j : Fin length) : ℕ :=
  c.blocks.get (Fin.cast c.blocks_length.symm j)

/-- Fixed-length compositions in the source model are exactly fixed-length Mathlib
compositions. This is the bridge used by the later path-partition enumeration. -/
def compositionEquiv (total length : ℕ) :
    IndexedComposition total length ≃ {c : Composition total // c.length = length} where
  toFun c := ⟨
    { blocks := c.blocks
      blocks_pos := c.blocks_pos
      blocks_sum := c.blocks_sum },
    c.blocks_length⟩
  invFun c :=
    { blocks := c.1.blocks
      blocks_length := c.2
      blocks_pos := c.1.blocks_pos
      blocks_sum := c.1.blocks_sum }
  left_inv c := by rfl
  right_inv c := by cases c; rfl

private noncomputable instance fintype (total length : ℕ) :
    Fintype (IndexedComposition total length) :=
  Fintype.ofEquiv {c : Composition total // c.length = length}
    (compositionEquiv total length).symm

end IndexedComposition

/-- Positions of the odd blocks of a fixed-length composition. -/
def oddSupport {total length : ℕ} (c : IndexedComposition total length) : Finset (Fin length) :=
  Finset.univ.filter fun j => Odd (c.block j)

/-- Positive compositions with a prescribed number of odd blocks. -/
abbrev PrescribedOddComposition (total length oddCount : ℕ) :=
  {c : IndexedComposition total length // (oddSupport c).card = oddCount}

/-- Finsets of positions having a prescribed cardinality. -/
abbrev PositionSet (length count : ℕ) :=
  {S : Finset (Fin length) // S.card = count}

private def evenizedBlock {total length : ℕ} (c : IndexedComposition total length)
    (j : Fin length) : ℕ :=
  if Odd (c.block j) then c.block j / 2 + 1 else c.block j / 2

private def evenize {n i m : ℕ} (c : PrescribedOddComposition (2 * n) i (2 * m)) :
    IndexedComposition (n + m) i := by
  have sum_block {total length : ℕ} (c : IndexedComposition total length) :
      ∑ j, c.block j = total := by
    have hlist : List.ofFn c.block = c.blocks := by
      apply List.ext_get
      · simp [c.blocks_length]
      · intro j hj₁ hj₂
        simp [IndexedComposition.block]
    calc
      ∑ j, c.block j = (List.ofFn c.block).sum := List.sum_ofFn.symm
      _ = c.blocks.sum := congrArg List.sum hlist
      _ = total := c.blocks_sum
  have two_mul_evenizedBlock {total length : ℕ}
      (c : IndexedComposition total length) (j : Fin length) :
      2 * evenizedBlock c j = c.block j + if Odd (c.block j) then 1 else 0 := by
    unfold evenizedBlock
    split_ifs with h
    · have hhalf := Nat.two_mul_div_two_add_one_of_odd h
      rw [mul_add]
      omega
    · have heven : Even (c.block j) := Nat.not_odd_iff_even.mp h
      rw [Nat.two_mul_div_two_of_even heven]
      omega
  have block_pos {total length : ℕ} (c : IndexedComposition total length)
      (j : Fin length) : 0 < c.block j := by
    exact c.blocks_pos (List.get_mem _ _)
  have evenizedBlock_pos {total length : ℕ}
      (c : IndexedComposition total length) (j : Fin length) :
      0 < evenizedBlock c j := by
    unfold evenizedBlock
    split_ifs with h
    · omega
    · have heven : Even (c.block j) := Nat.not_odd_iff_even.mp h
      obtain ⟨a, ha⟩ := heven
      have := block_pos c j
      omega
  exact {
    blocks := List.ofFn (evenizedBlock c.1)
    blocks_length := List.length_ofFn
    blocks_pos := by
      intro a ha
      rw [List.mem_ofFn] at ha
      obtain ⟨j, rfl⟩ := ha
      exact evenizedBlock_pos c.1 j
    blocks_sum := by
      have hpoint :
          2 * ∑ j, evenizedBlock c.1 j =
            ∑ j, (c.1.block j + if Odd (c.1.block j) then 1 else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => two_mul_evenizedBlock c.1 j
      have hindicator :
          (∑ j, if Odd (c.1.block j) then 1 else 0) = 2 * m := by
        rw [← Finset.card_filter]
        exact c.2
      have hsum := (sum_block c.1)
      simp only [Finset.sum_add_distrib] at hpoint
      rw [hsum, hindicator] at hpoint
      rw [List.sum_ofFn]
      omega }
private def decodeBlock {n i m : ℕ} (S : Finset (Fin i)) (c : IndexedComposition (n + m) i)
    (j : Fin i) : ℕ :=
  if j ∈ S then 2 * c.block j - 1 else 2 * c.block j

private def decodedComposition {n i m : ℕ}
    (data : PositionSet i (2 * m) × IndexedComposition (n + m) i) :
    IndexedComposition (2 * n) i := by
  have sum_block {total length : ℕ} (c : IndexedComposition total length) :
      ∑ j, c.block j = total := by
    have hlist : List.ofFn c.block = c.blocks := by
      apply List.ext_get
      · simp [c.blocks_length]
      · intro j hj₁ hj₂
        simp [IndexedComposition.block]
    calc
      ∑ j, c.block j = (List.ofFn c.block).sum := List.sum_ofFn.symm
      _ = c.blocks.sum := congrArg List.sum hlist
      _ = total := c.blocks_sum
  have block_pos {total length : ℕ} (c : IndexedComposition total length)
      (j : Fin length) : 0 < c.block j := by
    exact c.blocks_pos (List.get_mem _ _)
  have decodeBlock_pos {n i m : ℕ} (S : Finset (Fin i))
      (c : IndexedComposition (n + m) i) (j : Fin i) :
      0 < decodeBlock S c j := by
    unfold decodeBlock
    split_ifs <;> have := block_pos c j <;> omega
  have decodeBlock_add_indicator {n i m : ℕ} (S : Finset (Fin i))
      (c : IndexedComposition (n + m) i) (j : Fin i) :
      decodeBlock S c j + (if j ∈ S then 1 else 0) = 2 * c.block j := by
    unfold decodeBlock
    split_ifs <;> have := block_pos c j <;> omega
  let S := data.1.1
  let c := data.2
  exact
    { blocks := List.ofFn (decodeBlock S c)
      blocks_length := List.length_ofFn
      blocks_pos := by
        intro a ha
        rw [List.mem_ofFn] at ha
        obtain ⟨j, rfl⟩ := ha
        exact decodeBlock_pos S c j
      blocks_sum := by
        have hpoint :
            (∑ j, decodeBlock S c j) + (∑ j, if j ∈ S then 1 else 0) =
              ∑ j, 2 * c.block j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => decodeBlock_add_indicator S c j
        have hindicator : (∑ j, if j ∈ S then 1 else 0) = 2 * m := by
          simpa [S] using data.1.2
        have hright : (∑ j, 2 * c.block j) = 2 * (n + m) := by
          rw [← Finset.mul_sum, (sum_block c)]
        rw [hindicator, hright] at hpoint
        rw [List.sum_ofFn]
        omega }
private def decode {n i m : ℕ}
    (data : PositionSet i (2 * m) × IndexedComposition (n + m) i) :
    PrescribedOddComposition (2 * n) i (2 * m) := by
  have block_pos {total length : ℕ} (c : IndexedComposition total length)
      (j : Fin length) : 0 < c.block j := by
    exact c.blocks_pos (List.get_mem _ _)
  have odd_decodeBlock_iff {n i m : ℕ} (S : Finset (Fin i))
      (c : IndexedComposition (n + m) i) (j : Fin i) :
      Odd (decodeBlock S c j) ↔ j ∈ S := by
    unfold decodeBlock
    split_ifs with h
    · refine ⟨fun _ => h, fun _ => ?_⟩
      have hpos := block_pos c j
      refine ⟨c.block j - 1, ?_⟩
      omega
    · refine ⟨?_, fun hj => (h hj).elim⟩
      rintro ⟨a, ha⟩
      omega
  have block_decodedComposition {n i m : ℕ}
      (data : PositionSet i (2 * m) × IndexedComposition (n + m) i) (j : Fin i) :
      (decodedComposition data).block j = decodeBlock data.1.1 data.2 j := by
    unfold IndexedComposition.block
    have hindex : Fin.cast (decodedComposition data).blocks_length.symm j =
        ⟨j, by simp [decodedComposition]⟩ := Fin.ext rfl
    rw [hindex]
    exact List.get_ofFn _ _
  refine ⟨decodedComposition data, ?_⟩
  calc
    (oddSupport (decodedComposition data)).card = data.1.1.card := by
      apply congrArg Finset.card
      ext j
      simp only [oddSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [block_decodedComposition]
      exact odd_decodeBlock_iff _ _ _
    _ = 2 * m := data.1.2
/-- Lemma 3.5's parity step: a positive composition of `2n` into `i` blocks
with exactly `2m` odd blocks is equivalent to choosing those `2m` positions
and a positive composition of `n+m` into `i` blocks. The forward map adds one
to each odd block and halves; the inverse doubles and subtracts one exactly at
the recorded positions. -/
def parityEvenizationEquiv (n i m : ℕ) :
    PrescribedOddComposition (2 * n) i (2 * m) ≃
      PositionSet i (2 * m) × IndexedComposition (n + m) i := by
  have ic_ext {total length : ℕ} {c d : IndexedComposition total length}
      (h : c.blocks = d.blocks) : c = d := by
    cases c
    cases d
    cases h
    rfl
  have ic_ext_block {total length : ℕ} {c d : IndexedComposition total length}
      (h : ∀ j, c.block j = d.block j) : c = d := by
    apply ic_ext
    apply List.ext_get
    · exact c.blocks_length.trans d.blocks_length.symm
    · intro j hjc hjd
      have hblock := h (Fin.cast c.blocks_length ⟨j, hjc⟩)
      simpa [IndexedComposition.block] using hblock
  have block_decodedComposition {n i m : ℕ}
      (data : PositionSet i (2 * m) × IndexedComposition (n + m) i) (j : Fin i) :
      (decodedComposition data).block j = decodeBlock data.1.1 data.2 j := by
    unfold IndexedComposition.block
    have hindex : Fin.cast (decodedComposition data).blocks_length.symm j =
        ⟨j, by simp [decodedComposition]⟩ := Fin.ext rfl
    rw [hindex]
    exact List.get_ofFn _ _
  have block_decode {n i m : ℕ}
      (data : PositionSet i (2 * m) × IndexedComposition (n + m) i) (j : Fin i) :
      (decode data).1.block j = decodeBlock data.1.1 data.2 j := by
    exact block_decodedComposition data j
  have block_evenize {n i m : ℕ}
      (c : PrescribedOddComposition (2 * n) i (2 * m)) (j : Fin i) :
      (evenize c).block j = evenizedBlock c.1 j := by
    unfold IndexedComposition.block
    have hindex : Fin.cast (evenize c).blocks_length.symm j =
        ⟨j, by simp [evenize]⟩ := Fin.ext rfl
    rw [hindex]
    exact List.get_ofFn _ _
  have decodeBlock_evenizedBlock {n i m : ℕ}
      (c : PrescribedOddComposition (2 * n) i (2 * m)) (j : Fin i) :
      decodeBlock (oddSupport c.1) (evenize c) j = c.1.block j := by
    have hmem : j ∈ oddSupport c.1 ↔ Odd (c.1.block j) := by simp [oddSupport]
    simp only [decodeBlock, hmem, block_evenize]
    unfold evenizedBlock
    split_ifs with h
    · have hhalf := Nat.two_mul_div_two_add_one_of_odd h
      rw [mul_add]
      omega
    · have heven : Even (c.1.block j) := Nat.not_odd_iff_even.mp h
      rw [Nat.two_mul_div_two_of_even heven]
  have decode_evenize {n i m : ℕ}
      (c : PrescribedOddComposition (2 * n) i (2 * m)) :
      decode (⟨oddSupport c.1, c.2⟩, evenize c) = c := by
    apply Subtype.ext
    apply ic_ext_block
    intro j
    rw [block_decode]
    exact decodeBlock_evenizedBlock c j
  have block_pos {total length : ℕ} (c : IndexedComposition total length)
      (j : Fin length) : 0 < c.block j := by
    exact c.blocks_pos (List.get_mem _ _)
  have odd_decodeBlock_iff {n i m : ℕ} (S : Finset (Fin i))
      (c : IndexedComposition (n + m) i) (j : Fin i) :
      Odd (decodeBlock S c j) ↔ j ∈ S := by
    unfold decodeBlock
    split_ifs with h
    · refine ⟨fun _ => h, fun _ => ?_⟩
      have hpos := block_pos c j
      refine ⟨c.block j - 1, ?_⟩
      omega
    · refine ⟨?_, fun hj => (h hj).elim⟩
      rintro ⟨a, ha⟩
      omega
  have oddSupport_decode {n i m : ℕ}
      (data : PositionSet i (2 * m) × IndexedComposition (n + m) i) :
      oddSupport (decode data).1 = data.1.1 := by
    ext j
    simp only [oddSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [block_decode]
    exact odd_decodeBlock_iff _ _ _
  have evenizedBlock_decodeBlock {n i m : ℕ}
      (data : PositionSet i (2 * m) × IndexedComposition (n + m) i) (j : Fin i) :
      evenizedBlock (decode data).1 j = data.2.block j := by
    have hodd : Odd ((decode data).1.block j) ↔ j ∈ data.1.1 := by
      rw [block_decode]
      exact odd_decodeBlock_iff _ _ _
    unfold evenizedBlock
    rw [block_decode]
    have hodd' : Odd (decodeBlock data.1.1 data.2 j) ↔ j ∈ data.1.1 :=
      odd_decodeBlock_iff _ _ _
    rw [if_congr hodd' rfl rfl]
    simp only [decodeBlock]
    split_ifs with h
    · have hpos := block_pos data.2 j
      omega
    · omega
  have evenize_decode {n i m : ℕ}
      (data : PositionSet i (2 * m) × IndexedComposition (n + m) i) :
      (⟨oddSupport (decode data).1, (decode data).2⟩, evenize (decode data)) = data := by
    apply Prod.ext
    · apply Subtype.ext
      exact oddSupport_decode data
    · apply ic_ext_block
      intro j
      rw [block_evenize]
      exact evenizedBlock_decodeBlock data j
  exact {
    toFun c := (⟨oddSupport c.1, c.2⟩, evenize c)
    invFun := decode
    left_inv := decode_evenize
    right_inv := evenize_decode }
/-- The parity-evenization equivalence with its second component exposed as the
pinned Mathlib `Composition` type used by the subsequent path-block count. -/
def parityCompositionEquiv (n i m : ℕ) :
    PrescribedOddComposition (2 * n) i (2 * m) ≃
      PositionSet i (2 * m) × {c : Composition (n + m) // c.length = i} :=
  (parityEvenizationEquiv n i m).trans
    (Equiv.prodCongr (Equiv.refl _) (IndexedComposition.compositionEquiv (n + m) i))

def fixedLengthCompositionEquiv (total length : ℕ) (htotal : 0 < total)
    (hlength : 0 < length) :
    {c : Composition total // c.length = length} ≃
      {s : Finset (Fin (total - 1)) // s.card = length - 1} := by
  have card_compositionAsSetEquiv {total : ℕ} (htotal : 0 < total)
      (c : CompositionAsSet total) :
      ((compositionAsSetEquiv total) c).card = c.length - 1 := by
    classical
    let shift : Fin (total - 1) ↪ Fin (total + 1) :=
      { toFun := fun j => ⟨j + 1, by omega⟩
        inj' := by intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h) }
    let s := (compositionAsSetEquiv total) c
    have hmem (j : Fin (total - 1)) :
        j ∈ s ↔ (⟨1 + j.val, by omega⟩ : Fin total.succ) ∈ c.boundaries := by
      simp [s, compositionAsSetEquiv]
    have hbound : c.boundaries = insert 0 (insert (Fin.last total) (s.map shift)) := by
      ext x
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · simp [hx0]
        by_cases hxlast : x = Fin.last total
        · simp [hxlast]
        have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 (Fin.ext h)
        have hxlt : x.val < total := by
          have hxle : x.val ≤ total := Nat.le_of_lt_succ x.isLt
          exact lt_of_le_of_ne hxle fun h => hxlast (Fin.ext h)
        let j : Fin (total - 1) := ⟨x.val - 1, by omega⟩
        have hshift : shift j = x := by
          apply Fin.ext
          change x.val - 1 + 1 = x.val
          omega
        have hj : j ∈ s := by
          apply (hmem j).2
          have hpoint : (⟨1 + j.val, by omega⟩ : Fin total.succ) = x := by
            apply Fin.ext
            change 1 + (x.val - 1) = x.val
            omega
          rw [hpoint]
          exact hx
        simp [hj, ← hshift]
      · intro hx
        rcases Finset.mem_insert.mp hx with hx0 | hx
        · simpa [hx0] using c.zero_mem
        rcases Finset.mem_insert.mp hx with hxlast | hx
        · simpa [hxlast] using c.getLast_mem
        rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
        have hj' := (hmem j).1 hj
        have hpoint : (⟨1 + j.val, by omega⟩ : Fin total.succ) = shift j := by
          apply Fin.ext
          change 1 + j.val = j.val + 1
          omega
        rw [← hpoint]
        exact hj'
    have hzero_not_mem : (0 : Fin (total + 1)) ∉ s.map shift := by
      intro h
      rcases Finset.mem_map.mp h with ⟨j, _, hj⟩
      have hval := congrArg Fin.val hj
      change j.val + 1 = 0 at hval
      omega
    have hlast_not_mem : Fin.last total ∉ s.map shift := by
      intro h
      rcases Finset.mem_map.mp h with ⟨j, _, hj⟩
      have hjlt : j.val + 1 < total := by omega
      have hval := congrArg Fin.val hj
      change j.val + 1 = total at hval
      omega
    have hzero_ne_last : (0 : Fin (total + 1)) ≠ Fin.last total := by
      intro h
      have hval := congrArg Fin.val h
      change 0 = total at hval
      omega
    have hcard : c.boundaries.card = s.card + 2 := by
      rw [hbound, Finset.card_insert_of_notMem]
      · rw [Finset.card_insert_of_notMem hlast_not_mem, Finset.card_map]
      · simp [hzero_ne_last, hzero_not_mem]
    have hlen : s.card + 2 = c.length + 1 :=
      hcard.symm.trans c.card_boundaries_eq_succ_length
    dsimp [s] at hlen
    omega
  let e := (_root_.compositionEquiv total).trans (compositionAsSetEquiv total)
  apply e.subtypeEquiv
  intro c
  have hcard := card_compositionAsSetEquiv htotal c.toCompositionAsSet
  have hclength : 0 < c.length := c.length_pos_of_pos htotal
  change c.length = length ↔
    ((compositionAsSetEquiv total) c.toCompositionAsSet).card = length - 1
  rw [hcard, c.toCompositionAsSet_length]
  omega
private theorem card_prescribedOddComposition (n i m : ℕ)
    (htotal : 0 < n + m) (hlength : 0 < i) :
    Fintype.card (PrescribedOddComposition (2 * n) i (2 * m)) =
      Nat.choose i (2 * m) * Nat.choose (n + m - 1) (i - 1) := by
  have card_fixedLengthComposition_of_pos (total length : ℕ)
      (htotal : 0 < total) (hlength : 0 < length) :
      Fintype.card {c : Composition total // c.length = length} =
        Nat.choose (total - 1) (length - 1) := by
    rw [Fintype.card_congr (fixedLengthCompositionEquiv total length htotal hlength),
      Fintype.card_finset_len, Fintype.card_fin]
  have card_fixedLengthComposition (total length : ℕ) :
      Fintype.card {c : Composition total // c.length = length} =
        if total = 0 then if length = 0 then 1 else 0
        else if length = 0 then 0 else Nat.choose (total - 1) (length - 1) := by
    by_cases htotal : total = 0
    · subst total
      by_cases hlength : length = 0
      · subst length
        simp only [if_pos]
        apply Fintype.card_eq_one_iff.2
        let c0 : Composition 0 :=
          { blocks := []
            blocks_pos := by simp
            blocks_sum := by simp }
        refine ⟨⟨c0, rfl⟩, ?_⟩
        intro c
        apply Subtype.ext
        apply Composition.ext
        simpa [c0] using c.1.blocks_eq_nil.mpr rfl
      · simp only [if_pos, hlength, if_false]
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun c => hlength (c.2.symm.trans (c.1.length_eq_zero.mpr rfl))⟩
    · by_cases hlength : length = 0
      · subst length
        simp only [htotal, if_false, if_pos]
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun c => htotal (c.1.length_eq_zero.mp c.2)⟩
      · simp only [htotal, hlength, if_false]
        exact card_fixedLengthComposition_of_pos total length (Nat.pos_of_ne_zero htotal)
          (Nat.pos_of_ne_zero hlength)
  have card_indexedComposition (total length : ℕ) :
      Fintype.card (IndexedComposition total length) =
        if total = 0 then if length = 0 then 1 else 0
        else if length = 0 then 0 else Nat.choose (total - 1) (length - 1) := by
    rw [Fintype.card_congr (IndexedComposition.compositionEquiv total length)]
    exact card_fixedLengthComposition total length
  rw [Fintype.card_congr (parityEvenizationEquiv n i m), Fintype.card_prod,
    Fintype.card_finset_len, Fintype.card_fin, card_indexedComposition]
  have hlength_ne : i ≠ 0 := Nat.ne_of_gt hlength
  have hparts : ¬(n = 0 ∧ m = 0) := by omega
  simp [hlength_ne, hparts]
open D5.S3.Combinatorics.Geometry.CrownOrderPolytope

private theorem crownPartitionGraph_walk_to_cycle {n : ℕ} (hn : 2 ≤ n)
    (s : Setoid (CrownAugmentedVertex n)) {u v : CrownAugmentedVertex n}
    (p : (crownPartitionGraph s).Walk u v) :
    ∀ {i j : Fin (2 * n)}, u = .vertex i → v = .vertex j →
      (¬ s.r u .bottom) → (¬ s.r u .top) →
      ∃ q : (SimpleGraph.cycleGraph (2 * n)).Walk i j,
        ∀ k ∈ q.support, s.r u (.vertex k) := by
  have parity_succ_mod {n : ℕ} (_hn : 2 ≤ n) (a : Fin (2 * n)) :
      ((a.val + 1) % (2 * n)) % 2 = (a.val + 1) % 2 := by
    rw [Nat.mod_mod_of_dvd]
    exact dvd_mul_right 2 n
  have pred_mod_succ_mod {N a b : ℕ} (hN : 0 < N) (ha : a < N) (hb : b < N)
      (hab : a = (b + 1) % N) : b = (a + N - 1) % N := by
    by_cases hwrap : b + 1 < N
    · rw [Nat.mod_eq_of_lt hwrap] at hab
      rw [hab, show b + 1 + N - 1 = b + N by omega, Nat.add_mod, Nat.mod_self,
        Nat.add_zero, Nat.mod_eq_of_lt hb]
      exact (Nat.mod_eq_of_lt hb).symm
    · have hbtop : b + 1 = N := by omega
      rw [hbtop, Nat.mod_self] at hab
      subst a
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have succ_mod_of_pred_mod {N a b : ℕ} (hN : 0 < N) (ha : a < N) (hb : b < N)
      (hba : b = (a + N - 1) % N) : a = (b + 1) % N := by
    by_cases ha0 : a = 0
    · subst a
      rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hba
      rw [hba, show N - 1 + 1 = N by omega, Nat.mod_self]
    · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
      have hform : a + N - 1 = (a - 1) + N := by omega
      have hpredlt : a - 1 < N := by omega
      have hsum : ((a - 1) + N) % N = a - 1 := by
        simp [Nat.mod_eq_of_lt hpredlt]
      rw [hform, hsum] at hba
      rw [hba, show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha]
  have crownRelation_symm_iff_cycleGraph_adj {n : ℕ} (hn : 2 ≤ n)
      (i j : Fin (2 * n)) :
      crownRelation n i j ∨ crownRelation n j i ↔
        (SimpleGraph.cycleGraph (2 * n)).Adj i j := by
    letI : NeZero (2 * n) := ⟨by omega⟩
    constructor
    · intro h
      rw [SimpleGraph.cycleGraph_adj']
      rcases h with hij | hji
      · rcases hij with ⟨_, hnext | hprev⟩
        · right
          have hji : j = i + 1 := by
            apply Fin.ext
            simpa [Fin.add_def] using hnext
          simpa [hji] using (Nat.mod_eq_of_lt (show 1 < 2 * n by omega))
        · left
          have hij : i = j + 1 := by
            apply Fin.ext
            have hsucc := succ_mod_of_pred_mod (N := 2 * n) (a := i.val) (b := j.val)
              (by omega) i.isLt j.isLt hprev
            simpa [Fin.add_def] using hsucc
          simpa [hij] using (Nat.mod_eq_of_lt (show 1 < 2 * n by omega))
      · rcases hji with ⟨_, hnext | hprev⟩
        · left
          have hij : i = j + 1 := by
            apply Fin.ext
            simpa [Fin.add_def] using hnext
          simpa [hij] using (Nat.mod_eq_of_lt (show 1 < 2 * n by omega))
        · right
          have hji : j = i + 1 := by
            apply Fin.ext
            have hsucc := succ_mod_of_pred_mod (N := 2 * n) (a := j.val) (b := i.val)
              (by omega) j.isLt i.isLt hprev
            simpa [Fin.add_def] using hsucc
          simpa [hji] using (Nat.mod_eq_of_lt (show 1 < 2 * n by omega))
    · intro hij
      rw [SimpleGraph.cycleGraph_adj'] at hij
      rcases hij with hij | hji
      · have hsub : i - j = (1 : Fin (2 * n)) := by
          apply Fin.ext
          change (i - j).val = 1 % (2 * n)
          rw [Nat.mod_eq_of_lt (by omega)]
          exact hij
        have hij' : i = j + 1 := (sub_eq_iff_eq_add').mp hsub
        by_cases hj : j.val % 2 = 0
        · right
          refine ⟨hj, Or.inl ?_⟩
          have hval := congrArg Fin.val hij'
          simpa [Fin.add_def] using hval
        · left
          have hjodd : j.val % 2 = 1 := by omega
          have hival := congrArg Fin.val hij'
          have hival' : i.val = (j.val + 1) % (2 * n) := by
            simpa [Fin.add_def] using hival
          have hi : i.val % 2 = 0 := by
            rw [hival']
            rw [parity_succ_mod hn]
            omega
          refine ⟨hi, Or.inr ?_⟩
          exact pred_mod_succ_mod (N := 2 * n) (a := i.val) (b := j.val)
            (by omega) i.isLt j.isLt hival'
      · have hsub : j - i = (1 : Fin (2 * n)) := by
          apply Fin.ext
          change (j - i).val = 1 % (2 * n)
          rw [Nat.mod_eq_of_lt (by omega)]
          exact hji
        have hji' : j = i + 1 := (sub_eq_iff_eq_add').mp hsub
        by_cases hi : i.val % 2 = 0
        · left
          refine ⟨hi, Or.inl ?_⟩
          have hval := congrArg Fin.val hji'
          simpa [Fin.add_def] using hval
        · right
          have hiodd : i.val % 2 = 1 := by omega
          have hjval := congrArg Fin.val hji'
          have hjval' : j.val = (i.val + 1) % (2 * n) := by
            simpa [Fin.add_def] using hjval
          have hj : j.val % 2 = 0 := by
            rw [hjval']
            rw [parity_succ_mod hn]
            omega
          refine ⟨hj, Or.inr ?_⟩
          exact pred_mod_succ_mod (N := 2 * n) (a := j.val) (b := i.val)
            (by omega) j.isLt i.isLt hjval'
  have crownPartitionGraph_vertex_adj_iff_cycleGraph_adj {n : ℕ} (hn : 2 ≤ n)
      (s : Setoid (CrownAugmentedVertex n)) (i j : Fin (2 * n)) :
      (crownPartitionGraph s).Adj (.vertex i) (.vertex j) ↔
        s.r (.vertex i) (.vertex j) ∧ (SimpleGraph.cycleGraph (2 * n)).Adj i j := by
    rw [crownPartitionGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, h | h⟩
      · have hij : i ≠ j := by
          intro hij
          apply hne
          simp [hij]
        rcases h.2 with hij' | hrel
        · exact (hij hij').elim
        · exact ⟨h.1, (crownRelation_symm_iff_cycleGraph_adj hn i j).1 (Or.inl hrel)⟩
      · have hij : i ≠ j := by
          intro hij
          apply hne
          simp [hij]
        rcases h.2 with hji' | hrel
        · exact (hij hji'.symm).elim
        · exact ⟨s.symm h.1, (crownRelation_symm_iff_cycleGraph_adj hn i j).1 (Or.inr hrel)⟩
    · rintro ⟨hs, hadj⟩
      have hne : CrownAugmentedVertex.vertex i ≠ CrownAugmentedVertex.vertex j := by
        intro h
        have hij : i = j := by injection h
        exact hadj.ne hij
      refine ⟨hne, ?_⟩
      rcases (crownRelation_symm_iff_cycleGraph_adj hn i j).2 hadj with hrel | hrel
      · exact Or.inl ⟨hs, Or.inr hrel⟩
      · exact Or.inr ⟨s.symm hs, Or.inr hrel⟩
  induction p with
  | nil =>
      intro i j hui huv hbottom htop
      have hij : i = j := by simpa [hui] using huv
      subst j
      refine ⟨.nil, ?_⟩
      intro k hk
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hk
      subst k
      rw [← hui]
  | @cons a b c hab p ih =>
      intro i j hui hv hbottom htop
      subst a
      have hsab : s.r (.vertex i) b := by
        rw [crownPartitionGraph, SimpleGraph.fromRel_adj] at hab
        rcases hab.2 with h | h
        · exact h.1
        · exact s.symm h.1
      cases b with
      | bottom => exact (hbottom hsab).elim
      | top => exact (htop hsab).elim
      | vertex k =>
          have hcycle : (SimpleGraph.cycleGraph (2 * n)).Adj i k :=
            (crownPartitionGraph_vertex_adj_iff_cycleGraph_adj hn s i k).mp hab |>.2
          have hbottom' : ¬ s.r (.vertex k) .bottom := by
            intro hk
            exact hbottom (s.trans hsab hk)
          have htop' : ¬ s.r (.vertex k) .top := by
            intro hk
            exact htop (s.trans hsab hk)
          obtain ⟨q, hq⟩ := ih rfl hv hbottom' htop'
          refine ⟨q.cons hcycle, ?_⟩
          intro x hx
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact s.refl _
          · exact s.trans hsab (hq x hx)
/-- For `n ≥ 2`, the original vertices in an actual CCP block disjoint from the augmented
bottom and top induce a connected subgraph of the cyclic comparability graph.  The transported
walk remains inside the same real partition block at every vertex, including across the cyclic
wraparound edge. -/
theorem crownPartition_originalBlock_cycleGraph_connected {n : ℕ} (hn : 2 ≤ n)
    (P : CrownConnectedCompatiblePartition n) (i : Fin (2 * n))
    (hbottom : ¬ P.toSetoid.r (.vertex i) .bottom)
    (htop : ¬ P.toSetoid.r (.vertex i) .top) :
    ((SimpleGraph.cycleGraph (2 * n)).induce
      {j | P.toSetoid.r (.vertex i) (.vertex j)}).Connected := by
  refine { preconnected := ?_, nonempty := ⟨⟨i, P.toSetoid.refl _⟩⟩ }
  intro a b
  obtain ⟨q, hq⟩ := crownPartitionGraph_walk_to_cycle hn P.toSetoid
    ((P.connected _ _).mp (P.toSetoid.trans (P.toSetoid.symm a.2) b.2)).some
    rfl rfl
    (fun ha => hbottom (P.toSetoid.trans a.2 ha))
    (fun ha => htop (P.toSetoid.trans a.2 ha))
  have hsupport : ∀ k ∈ q.support,
      P.toSetoid.r (.vertex i) (.vertex k) := by
    intro k hk
    exact P.toSetoid.trans a.2 (hq k hk)
  have w := q.induce {j | P.toSetoid.r (.vertex i) (.vertex j)} hsupport
  change Nonempty (((SimpleGraph.cycleGraph (2 * n)).induce
    {j | P.toSetoid.r (.vertex i) (.vertex j)}).Walk a b)
  simpa only [Subtype.coe_eta] using (show Nonempty _ from ⟨w⟩)

end D5.S3.Combinatorics.Geometry.CrownOrderPolytopeEnumeration

end

noncomputable section
namespace D5.S1.Recurrence.PellCompanionGcd

/- The proposed escape witness is pell_companion_step: the first-order cross
   recurrence is derived from the two second-order recurrences by induction.
   The main gcd formula is a bind-only companion using the coprimality and
   parity results below. Admission basis: escape-witness. All declarations
   concern arbitrary indices; utility none (no finite computation delivered).
   Consumer -> prerequisite: pell_companion_gcd -> pell_companion_coprime,
   companion_odd; pell_companion_coprime, companion_odd -> pell_companion_step.
   No direct frozen D5 dependencies. -/

/-- Pell numbers, with initial values zero and one. -/
def P : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * P (n + 1) + P n

/-- Companion Pell numbers, with both initial values equal to one. -/
def Q : Nat -> Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * Q (n + 1) + Q n

/-- The two second-order sequences satisfy a coupled first-order recurrence. -/
theorem pell_companion_step (n : Nat) :
    P (n + 1) = P n + Q n ∧ Q (n + 1) = 2 * P n + Q n := by
  induction n with
  | zero => simp [P, Q]
  | succ n ih =>
      change P (n + 2) = P (n + 1) + Q (n + 1) ∧
        Q (n + 2) = 2 * P (n + 1) + Q (n + 1)
      rw [P, Q]
      omega

/-- Pell and companion Pell numbers at the same index are coprime. -/
theorem pell_companion_coprime (n : Nat) : Nat.Coprime (P n) (Q n) := by
  induction n with
  | zero => simp [P, Q]
  | succ n ih =>
      rw [(pell_companion_step n).1, (pell_companion_step n).2]
      rw [show 2 * P n + Q n = P n + (P n + Q n) by omega]
      rw [Nat.coprime_add_self_right, Nat.coprime_self_add_left]
      exact ih.symm

/-- Every companion Pell number is odd, including the initial value. -/
theorem companion_odd (n : Nat) : Odd (Q n) := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
      rw [(pell_companion_step n).2]
      obtain ⟨k, hk⟩ := ih
      exact ⟨P n + k, by omega⟩

/-- The normalized gcd conjecture from OEIS A084068, also valid at index zero. -/
theorem pell_companion_gcd (n : Nat) :
    Nat.gcd (if 2 ∣ n then 2 * P n ^ 2 else Q n ^ 2) (P n * Q n) =
      (if 2 ∣ n then P n else Q n) := by
  have hc := pell_companion_coprime n
  split_ifs with hn
  · have hc2 : Nat.Coprime (2 * P n) (Q n) :=
      (companion_odd n).coprime_two_left.mul_left hc
    calc
      Nat.gcd (2 * P n ^ 2) (P n * Q n) =
          Nat.gcd (P n * (2 * P n)) (P n * Q n) := by congr 1; ring
      _ = P n * Nat.gcd (2 * P n) (Q n) := Nat.gcd_mul_left ..
      _ = P n := by rw [hc2.gcd_eq_one, Nat.mul_one]
  · calc
      Nat.gcd (Q n ^ 2) (P n * Q n) =
          Nat.gcd (Q n * Q n) (Q n * P n) := by rw [pow_two, Nat.mul_comm (P n)]
      _ = Q n * Nat.gcd (Q n) (P n) := Nat.gcd_mul_left ..
      _ = Q n := by rw [hc.symm.gcd_eq_one, Nat.mul_one]

end D5.S1.Recurrence.PellCompanionGcd

end

noncomputable section
/- Mathematical classification:
   result: proof_shape: content
   escape_witness: cycle_activity_le, the weighted modular-cycle/composition estimate.
   admission_basis: open-problem-resolution (#21886; Proved)
   Direct frozen dependencies (declaration identities):
     D5.S1.Recurrence.PellCompanionGcd.P: sha256:9f54ab32a63dc156a14cd142dd1b3f0ae907265eae6f0c41fff9d561578aa069
     D5.S1.Recurrence.PellCompanionGcd.Q: sha256:68801f34b9be712ffac61e700e7a79347df9882bb467aced8bf778269ed4a87e
     D5.S1.Recurrence.PellCompanionGcd.pell_companion_step: sha256:cb470f2c3566a3c7813f32c2069cd458f5e459f1a34348e85dc4887bb4f18a37
     D5.S1.Recurrence.PellCompanionGcd.companion_odd: sha256:9c745166099e4e5785642f4352e5a0c043fa85fd1cb0ccdbb6ec3fadccff808b
     D5.S3.Combinatorics.Geometry.CrownOrderPolytopeEnumeration.fixedLengthCompositionEquiv: sha256:e13797c5886c7347202e440ed4bf55aca9fb52270d6f4d58787eea469c0d7806
   Per-declaration proof_shape, consumers and frozen dependencies (same-delivery helpers expanded):
     C: definition; consumers: A392131, A392132, normalized, normalized_nonneg, normalized_ratio; frozen: P.
     A392131: definition; consumers: claim, normalized_ratio, result; frozen: P.
     A392132: definition; consumers: claim, normalized_ratio, result; frozen: P.
     claim: definition; consumers: result; frozen: P.
     pell_strict: bind-only; consumers: pell_pos; frozen: P, Q, companion_odd, pell_companion_step.
     pell_pos: bind-only; consumers: pell_entry_majorant, normalized_diagonal, normalized_ratio; frozen: P, Q, companion_odd, pell_companion_step.
     pell_ratio_bounds: content; consumers: pell_lower_step; frozen: P.
     pell_lower_step: content; consumers: pell_growth; frozen: P.
     pell_growth: content; consumers: pell_entry_majorant; frozen: P.
     pell_entry_majorant: content; consumers: normalized_entry; frozen: P, Q, companion_odd, pell_companion_step.
     cycleWeight: definition; consumers: cycleWeight_nonneg, cycleWeight_eq_term, cycleWeight_disjoint, cycleWeight_factors, permanent_le_cycle_product, permanent_le_exp_activity, cycleWeight_eq_orbit_product, cycleWeight_le_total, activity, cycle_activity_index_le, cycle_activity_le, activity_nonneg; frozen: none.
     cycleWeight_nonneg: bind-only; consumers: permanent_le_cycle_product, permanent_le_exp_activity, activity_nonneg; frozen: none.
     cycleWeight_eq_term: bind-only; consumers: permanent_le_cycle_product; frozen: none.
     cycleWeight_disjoint: bind-only; consumers: cycleWeight_factors; frozen: none.
     cycleWeight_factors: bind-only; consumers: permanent_le_cycle_product; frozen: none.
     permanent_le_cycle_product: bind-only; consumers: permanent_le_exp_activity; frozen: none.
     permanent_le_exp_activity: bind-only; consumers: normalized_permanent_tendsto; frozen: none.
     one_le_permanent: bind-only; consumers: normalized_permanent_tendsto; frozen: none.
     determinant_error_le_permanent_error: bind-only; consumers: normalized_determinant_tendsto; frozen: none.
     cycleBound: definition; consumers: cycleBound_tendsto, cycle_activity_le, normalized_activity_tendsto; frozen: none.
     cycleBound_tendsto: bind-only; consumers: normalized_activity_tendsto; frozen: none.
     cycleRoot: definition; consumers: cycleRoot_moved, stepCode, cycleCode, cycleCode_injective, stepCode_ne_zero, sum_stepCode, displacementTotal_dvd, cycleWeight_eq_orbit_product, composition_code_injective, cycleWeight_le_total, cycle_activity_index_le; frozen: none.
     cycleRoot_moved: bind-only; consumers: cycleCode_injective, stepCode_ne_zero, cycleWeight_eq_orbit_product; frozen: none.
     stepCode: definition; consumers: cycleCode, cycleCode_injective, stepCode_ne_zero, sum_stepCode, displacementTotal, displacementTotal_dvd, sum_stepCode_val_ge, displacementTotal_le, displacementComposition, displacementComposition_length, total_eq_index_mul, composition_code_injective, cycleWeight_le_total; frozen: none.
     cycleCode: definition; consumers: cycleCode_injective, composition_code_injective; frozen: none.
     cycleCode_injective: content; consumers: composition_code_injective; frozen: none.
     stepCode_ne_zero: bind-only; consumers: sum_stepCode_val_ge, displacementComposition, cycleWeight_le_total; frozen: none.
     sum_stepCode: bind-only; consumers: displacementTotal_dvd; frozen: none.
     displacementTotal: definition; consumers: displacementTotal_dvd, displacementTotal_le, displacementComposition, displacementComposition_length, cycleIndex, cycleIndex_lt, total_eq_index_mul, composition_code_injective, cycleWeight_le_total, cycle_activity_index_le; frozen: none.
     displacementTotal_dvd: bind-only; consumers: sum_stepCode_val_ge, total_eq_index_mul; frozen: none.
     sum_stepCode_val_ge: bind-only; consumers: total_eq_index_mul; frozen: none.
     cycleWeight_eq_orbit_product: bind-only; consumers: cycleWeight_le_total; frozen: none.
     fixed_length_composition_count: bind-only; consumers: weighted_composition_sum; frozen: fixedLengthCompositionEquiv.
     weighted_composition_sum: bind-only; consumers: cycle_activity_index_le; frozen: fixedLengthCompositionEquiv.
     displacementTotal_le: bind-only; consumers: cycleIndex_lt; frozen: none.
     displacementComposition: definition; consumers: displacementComposition_length, composition_code_injective, cycle_activity_index_le; frozen: none.
     displacementComposition_length: bind-only; consumers: cycle_activity_index_le; frozen: none.
     cycleIndex: definition; consumers: cycleIndex_lt, total_eq_index_mul, cycle_activity_index_le, cycle_activity_le; frozen: none.
     cycleIndex_lt: bind-only; consumers: cycle_activity_le; frozen: none.
     total_eq_index_mul: bind-only; consumers: cycle_activity_index_le; frozen: none.
     composition_code_injective: content; consumers: cycle_activity_index_le; frozen: none.
     cycleWeight_le_total: bind-only; consumers: cycle_activity_index_le; frozen: none.
     activity: definition; consumers: cycle_activity_le, activity_nonneg, normalized_activity_tendsto, normalized_permanent_tendsto; frozen: none.
     cycle_activity_index_le: content; consumers: cycle_activity_le; frozen: fixedLengthCompositionEquiv.
     cycle_activity_le: content; consumers: normalized_activity_tendsto; frozen: fixedLengthCompositionEquiv.
     normalized: definition; consumers: normalized_nonneg, normalized_diagonal, normalized_entry, normalized_ratio, normalized_activity_tendsto, normalized_permanent_tendsto, normalized_determinant_tendsto, result; frozen: P.
     normalized_nonneg: bind-only; consumers: normalized_activity_tendsto, normalized_permanent_tendsto, normalized_determinant_tendsto; frozen: P.
     normalized_diagonal: bind-only; consumers: normalized_permanent_tendsto, normalized_determinant_tendsto; frozen: P, Q, companion_odd, pell_companion_step.
     normalized_entry: content; consumers: normalized_activity_tendsto; frozen: P, Q, companion_odd, pell_companion_step.
     normalized_ratio: bind-only; consumers: result; frozen: P, Q, companion_odd, pell_companion_step.
     activity_nonneg: bind-only; consumers: normalized_activity_tendsto; frozen: none.
     normalized_activity_tendsto: content; consumers: normalized_permanent_tendsto; frozen: P, Q, companion_odd, pell_companion_step, fixedLengthCompositionEquiv.
     normalized_permanent_tendsto: content; consumers: normalized_determinant_tendsto, result; frozen: P, Q, companion_odd, pell_companion_step, fixedLengthCompositionEquiv.
     normalized_determinant_tendsto: content; consumers: result; frozen: P, Q, companion_odd, pell_companion_step, fixedLengthCompositionEquiv.
     result: content; consumers: none; frozen: P, Q, companion_odd, pell_companion_step, fixedLengthCompositionEquiv.
   C uses the source vector literally; proofs reuse the existing Pell sequence P.
   The source quotient has the signed determinant, with no absolute value.
   The public definitions are precisely C, A392131, A392132 and claim.
   Escape audit unfinished: https://github.com/the-omega-institute/trureturing/issues/22411.
-/

noncomputable section
open scoped Classical

namespace D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio

/-- The OEIS matrix: its first row is P(n-1), P(0), ..., P(n-2).
Mathlib's circulant uses row i, column j equal to v(i-j). -/
noncomputable def C (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.circulant (fun k : Fin n =>
    (D5.S1.Recurrence.PellCompanionGcd.P (n - 1 - k.val) : ℝ))

/-- OEIS A392131, including the empty determinant at n = 0. -/
noncomputable def A392131 (n : ℕ) : ℝ := Matrix.det (C n)

/-- OEIS A392132, including the empty permanent at n = 0. -/
noncomputable def A392132 (n : ℕ) : ℝ := Matrix.permanent (C n)

/-- The source limit assertion in explicit epsilon-N form. -/
def claim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → |A392132 n / A392131 n - 1| < ε

end D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio

namespace D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio
open D5.S1.Recurrence.PellCompanionGcd

private theorem pell_strict : StrictMono P := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [(pell_companion_step n).1]
  exact Nat.lt_add_of_pos_right (companion_odd n).pos

private theorem pell_pos (n : ℕ) (hn : 0 < n) : 0 < P n := by
  simpa only [P] using pell_strict hn

private theorem pell_ratio_bounds (j : ℕ) (hj : 2 ≤ j) :
    12 * P j ≤ 5 * P (j + 1) ∧ 2 * P (j + 1) ≤ 5 * P j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => norm_num [P]
  | succ k ih =>
    have ih' := ih (by omega)
    change 12 * P (2+k+1) ≤ 5 * (2*P (2+k+1)+P (2+k)) ∧
      2 * (2*P (2+k+1)+P (2+k)) ≤ 5 * P (2+k+1)
    constructor <;> omega

private theorem pell_lower_step (j : ℕ) (hj : 2 ≤ j) :
    (12 / 5 : ℝ) * (P j : ℝ) ≤ (P (j + 1) : ℝ) := by
  have h := (pell_ratio_bounds j hj).1
  have h' : (12 : ℝ) * (P j : ℝ) ≤ 5 * (P (j + 1) : ℝ) := by exact_mod_cast h
  linarith

private theorem pell_growth (m d : ℕ) (hm : 2 ≤ m) :
    (P m : ℝ) * (12 / 5 : ℝ) ^ d ≤ (P (m + d) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := pell_lower_step (m+d) (by omega)
    calc
      (P m : ℝ) * (12 / 5 : ℝ) ^ (d+1) =
          (12/5:ℝ) * ((P m : ℝ) * (12/5:ℝ)^d) := by ring
      _ ≤ (12/5:ℝ) * (P (m+d):ℝ) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ (P (m+(d+1)):ℝ) := by simpa only [Nat.add_assoc] using hs

private theorem pell_entry_majorant (m N : ℕ) (hN : 2 ≤ N) (hm : m < N) :
    (P m : ℝ) / (P N : ℝ) ≤ (6/5:ℝ) / (12/5:ℝ) ^ (N-m) := by
  have hpN : (0:ℝ) < P N := by exact_mod_cast pell_pos N (by omega)
  have hpq : (0:ℝ) < (12/5:ℝ)^(N-m) := pow_pos (by norm_num) _
  apply (div_le_div_iff₀ hpN hpq).mpr
  by_cases hm0 : m = 0
  · simp [hm0, P]
  by_cases hm1 : m = 1
  · subst m
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hN
    have h := pell_growth 2 d (by omega)
    norm_num [P] at h ⊢
    rw [show 1+d=d+1 by omega, pow_succ]
    nlinarith
  · have h := pell_growth m (N-m) (by omega)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hm)] at h
    have hn : (0:ℝ) ≤ P N := Nat.cast_nonneg _
    nlinarith

end D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio

open scoped BigOperators
open Equiv Finset
namespace D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio
variable {α : Type*} [Fintype α] [DecidableEq α]

private def cycleWeight (A : Matrix α α ℝ) (σ : Perm α) : ℝ :=
  ∏ i ∈ σ.support, A (σ i) i

private theorem cycleWeight_nonneg (A : Matrix α α ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (σ : Perm α) : 0 ≤ cycleWeight A σ := by
  exact Finset.prod_nonneg (fun i _ => ha (σ i) i)

private theorem cycleWeight_eq_term (A : Matrix α α ℝ) (hd : ∀ i, A i i = 1)
    (σ : Perm α) : cycleWeight A σ = ∏ i, A (σ i) i := by
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Perm.notMem_support.mp hi, hd]

private theorem cycleWeight_disjoint (A : Matrix α α ℝ) (σ τ : Perm α)
    (h : σ.Disjoint τ) : cycleWeight A (σ*τ) = cycleWeight A σ * cycleWeight A τ := by
  unfold cycleWeight
  rw [h.support_mul, Finset.prod_union h.disjoint_support]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Perm.mul_apply, Perm.notMem_support.mp (h.mem_imp hi)]
  · apply Finset.prod_congr rfl
    intro i hi
    have hs : σ (τ i) = τ i := Perm.notMem_support.mp
      (h.symm.mem_imp ((Perm.apply_mem_support).mpr hi))
    rw [Perm.mul_apply, hs]

private theorem cycleWeight_factors (A : Matrix α α ℝ) (σ : Perm α) :
    cycleWeight A σ = ∏ c ∈ σ.cycleFactorsFinset, cycleWeight A c := by
  induction σ using Perm.cycle_induction_on with
  | base_one => simp [cycleWeight]
  | base_cycles σ hs => rw [hs.cycleFactorsFinset_eq_singleton]; simp
  | induction_disjoint σ τ hd hs ihσ ihτ =>
    rw [cycleWeight_disjoint A σ τ hd, hd.cycleFactorsFinset_mul_eq_union,
      Finset.prod_union hd.disjoint_cycleFactorsFinset, ihσ, ihτ]

private theorem permanent_le_cycle_product (A : Matrix α α ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hd : ∀ i, A i i = 1) :
    A.permanent ≤ ∏ c ∈ (Finset.univ.filter fun c : Perm α => c.IsCycle),
      (1 + cycleWeight A c) := by
  classical
  let cs : Finset (Perm α) := Finset.univ.filter fun c => c.IsCycle
  let image : Finset (Finset (Perm α)) := Finset.univ.image Perm.cycleFactorsFinset
  have hsub : image ⊆ cs.powerset := by
    intro s hs
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hs
    apply Finset.mem_powerset.mpr
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Perm.mem_cycleFactorsFinset_iff.mp hc).1⟩
  calc
    A.permanent = ∑ σ : Perm α, cycleWeight A σ := by
      simp_rw [cycleWeight_eq_term A hd]; rfl
    _ = ∑ σ : Perm α, ∏ c ∈ σ.cycleFactorsFinset, cycleWeight A c := by
      exact Finset.sum_congr rfl (fun σ _ => cycleWeight_factors A σ)
    _ = ∑ s ∈ image, ∏ c ∈ s, cycleWeight A c := by
      exact (Finset.sum_image (f := fun s : Finset (Perm α) => ∏ c ∈ s, cycleWeight A c)
        (fun _ _ _ _ h => Perm.cycleFactorsFinset_injective h)).symm
    _ ≤ ∑ s ∈ cs.powerset, ∏ c ∈ s, cycleWeight A c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro s _ _
      exact Finset.prod_nonneg (fun c _ => cycleWeight_nonneg A ha c)
    _ = ∏ c ∈ cs, (1+cycleWeight A c) := (Finset.prod_one_add cs).symm

private theorem permanent_le_exp_activity (A : Matrix α α ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hd : ∀ i, A i i = 1) :
    A.permanent ≤ Real.exp (∑ c ∈ Finset.univ.filter (fun c : Perm α => c.IsCycle),
      cycleWeight A c) := by
  apply (permanent_le_cycle_product A ha hd).trans
  exact Real.prod_one_add_le_exp_sum _ (fun c => cycleWeight_nonneg A ha c)

end D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio

open scoped BigOperators
open Equiv Finset Filter
namespace D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem one_le_permanent (A : Matrix α α ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hd : ∀ i, A i i = 1) :
    1 ≤ A.permanent := by
  classical
  have ht : (∏ i, A ((1 : Perm α) i) i) = 1 := by simp [hd]
  rw [Matrix.permanent, ← ht]
  exact Finset.single_le_sum (fun σ _ => Finset.prod_nonneg (fun i _ => ha (σ i) i))
    (Finset.mem_univ (1 : Perm α))

private theorem determinant_error_le_permanent_error (A : Matrix α α ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hd : ∀ i, A i i = 1) :
    |A.det - 1| ≤ A.permanent - 1 := by
  classical
  let t : Perm α → ℝ := fun σ => ∏ i, A (σ i) i
  have hi : t 1 = 1 := by simp [t, hd]
  have hper : A.permanent - 1 = ∑ σ ∈ Finset.univ.erase 1, t σ := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Perm α)) t (Finset.mem_univ 1)
    rw [hi] at h
    change (∑ σ ∈ Finset.univ.erase 1, t σ) + 1 = A.permanent at h
    linarith
  have hdet : A.det - 1 = ∑ σ ∈ Finset.univ.erase 1, (Perm.sign σ : ℝ) * t σ := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Perm α))
      (fun σ => (Perm.sign σ : ℝ) * t σ) (Finset.mem_univ 1)
    simp only [map_one, Units.val_one, Int.cast_one, one_mul, hi] at h
    rw [Matrix.det_apply']
    change (∑ σ : Perm α, (Perm.sign σ : ℝ) * t σ) - 1 = _
    linarith
  rw [hper,hdet]
  apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun i _ => ha (σ i) i))]
  have hs : |(Perm.sign σ : ℝ)| = 1 := by
    exact_mod_cast Perm.sign_abs σ
  rw [hs,one_mul]

private def cycleBound (n : ℕ) : ℝ :=
  (6*(n:ℝ)/11) * (11/12:ℝ)^n / (1-(11/12:ℝ)^n)

private theorem cycleBound_tendsto : Tendsto cycleBound atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ => (11/12:ℝ)^n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnpow := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 11/12)
    (by norm_num : (11/12:ℝ) < 1)
  have h := ((hnpow.const_mul (6/11:ℝ)).div (tendsto_const_nhds.sub hpow)
    (by norm_num : (1:ℝ)-0 ≠ 0))
  have hf : cycleBound = (fun n : ℕ => (6/11:ℝ)*((n:ℝ)*(11/12:ℝ)^n)/(1-(11/12:ℝ)^n)) := by
    funext n
    unfold cycleBound
    ring
  rw [hf]
  have h' : Tendsto (fun n : ℕ => (6/11:ℝ)*((n:ℝ)*(11/12:ℝ)^n)/(1-(11/12:ℝ)^n))
      atTop (nhds ((6/11:ℝ)*0/(1-0))) := by
    convert h using 1
    all_goals first | rfl | (funext x; rfl)
  norm_num at h'
  exact h'

end D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio

open scoped BigOperators
open Equiv Finset
namespace D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio
variable {n : ℕ} [NeZero n]

private def cycleRoot (σ : Perm (Fin n)) : Fin n :=
  if h : σ.IsCycle then Classical.choose h else 0

private theorem cycleRoot_moved (σ : Perm (Fin n)) (hσ : σ.IsCycle) :
    σ (cycleRoot σ) ≠ cycleRoot σ := by
  simp only [cycleRoot, dif_pos hσ]
  exact (Classical.choose_spec hσ).1

private def stepCode (σ : Perm (Fin n)) (k : ℕ) (j : Fin k) : Fin n :=
  σ ((σ^j.val) (cycleRoot σ)) - (σ^j.val) (cycleRoot σ)

private def cycleCode (σ : Perm (Fin n)) (k : ℕ) : Fin n × (Fin k → Fin n) :=
  (cycleRoot σ, stepCode σ k)

private theorem cycleCode_injective (k : ℕ) (σ τ : Perm (Fin n))
    (hσ : σ.IsCycle) (hτ : τ.IsCycle)
    (hσk : σ.support.card = k) (hτk : τ.support.card = k)
    (hc : cycleCode σ k = cycleCode τ k) : σ = τ := by
  have hr : cycleRoot σ = cycleRoot τ := congrArg Prod.fst hc
  have hd : stepCode σ k = stepCode τ k := congrArg Prod.snd hc
  have hp : ∀ t : ℕ, t ≤ k → (σ^t) (cycleRoot σ) = (τ^t) (cycleRoot τ) := by
    intro t
    induction t with
    | zero => simpa using hr
    | succ t ih =>
      intro ht
      have hi := ih (by omega)
      have he := congrFun hd (⟨t,by omega⟩ : Fin k)
      simp only [stepCode, hi] at he
      have he' := sub_left_inj.mp he
      simpa only [pow_succ', Perm.mul_apply, hi] using he'
  have hlσ : (σ.toList (cycleRoot σ)).length = k := by
    rw [Perm.length_toList, hσ.cycleOf_eq (cycleRoot_moved σ hσ), hσk]
  have hlτ : (τ.toList (cycleRoot τ)).length = k := by
    rw [Perm.length_toList, hτ.cycleOf_eq (cycleRoot_moved τ hτ), hτk]
  have hl : σ.toList (cycleRoot σ) = τ.toList (cycleRoot τ) := by
    apply List.ext_getElem (hlσ.trans hlτ.symm)
    intro i hi hj
    rw [Perm.getElem_toList, Perm.getElem_toList]
    exact hp i (by omega)
  calc
    σ = List.formPerm (σ.toList (cycleRoot σ)) := by
      rw [Perm.formPerm_toList, hσ.cycleOf_eq (cycleRoot_moved σ hσ)]
    _ = List.formPerm (τ.toList (cycleRoot τ)) := congrArg List.formPerm hl
    _ = τ := by rw [Perm.formPerm_toList, hτ.cycleOf_eq (cycleRoot_moved τ hτ)]

private theorem stepCode_ne_zero (σ : Perm (Fin n)) (hσ : σ.IsCycle)
    (k : ℕ) (j : Fin k) : stepCode σ k j ≠ 0 := by
  rw [stepCode, sub_ne_zero]
  have h := cycleRoot_moved σ hσ
  exact fun he => h ((σ^j.val).injective (by
    simpa only [← Perm.mul_apply, ← pow_succ, pow_succ'] using he))

private theorem sum_stepCode (σ : Perm (Fin n)) (k : ℕ) :
    ∑ j : Fin k, stepCode σ k j = (σ^k) (cycleRoot σ) - cycleRoot σ := by
  have h := Finset.sum_range_sub (fun t : ℕ => (σ^t) (cycleRoot σ)) k
  rw [Finset.sum_range] at h
  simpa only [stepCode, pow_succ', Perm.mul_apply, pow_zero, Perm.one_apply] using h

private def displacementTotal (σ : Perm (Fin n)) : ℕ :=
  ∑ j : Fin σ.support.card, (stepCode σ σ.support.card j).val

open scoped Fin.NatCast in
private theorem displacementTotal_dvd (σ : Perm (Fin n)) (hσ : σ.IsCycle) :
    n ∣ displacementTotal σ := by
  have hs : (∑ j : Fin σ.support.card, stepCode σ σ.support.card j) = 0 := by
    rw [sum_stepCode, ←hσ.orderOf, pow_orderOf_eq_one]
    simp
  apply Fin.natCast_eq_zero.mp
  change (↑(∑ j : Fin σ.support.card, (stepCode σ σ.support.card j).val) : Fin n) = 0
  change (Nat.castAddMonoidHom (Fin n)) (∑ j : Fin σ.support.card, (stepCode σ σ.support.card j).val) = 0
  rw [map_sum]
  simpa only [Nat.coe_castAddMonoidHom, Fin.cast_val_eq_self] using hs

open scoped Fin.NatCast in
private theorem sum_stepCode_val_ge (σ : Perm (Fin n)) (hσ : σ.IsCycle) :
    n ≤ ∑ j : Fin σ.support.card, (stepCode σ σ.support.card j).val := by
  have hn : 0 < σ.support.card := lt_of_lt_of_le (by decide : 0 < 2) hσ.two_le_card_support
  have hp : 0 < ∑ j : Fin σ.support.card, (stepCode σ σ.support.card j).val := by
    apply Finset.sum_pos
    · intro j hj
      exact Nat.pos_of_ne_zero (by
        intro hz
        apply stepCode_ne_zero σ hσ _ j
        exact Fin.ext (by simpa using hz))
    · exact ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  exact Nat.le_of_dvd hp (displacementTotal_dvd σ hσ)

end D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio

namespace D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio
open Equiv Finset
open scoped BigOperators
variable {n : ℕ} [NeZero n]

private theorem cycleWeight_eq_orbit_product (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Perm (Fin n)) (hσ : σ.IsCycle) (k : ℕ) (hk : σ.support.card = k) :
    cycleWeight A σ = ∏ j : Fin k,
      A (σ ((σ^j.val) (cycleRoot σ))) ((σ^j.val) (cycleRoot σ)) := by
  classical
  have hr := cycleRoot_moved σ hσ
  have hl : (σ.toList (cycleRoot σ)).length = k := by
    rw [Perm.length_toList,hσ.cycleOf_eq hr,hk]
  have hlist : List.ofFn (fun j : Fin k => (σ^j.val) (cycleRoot σ)) =
      σ.toList (cycleRoot σ) := by
    apply List.ext_getElem (by simp [hl])
    intro i hi hj
    simp only [List.getElem_ofFn, Perm.getElem_toList]
  have hset : (σ.toList (cycleRoot σ)).toFinset = σ.support := by
    ext x
    rw [List.mem_toFinset,Perm.mem_toList_iff,← Perm.mem_support_cycleOf_iff,
      hσ.cycleOf_eq hr]
  unfold cycleWeight
  rw [←hset, List.prod_toFinset _ (Perm.nodup_toList _ _), ←hlist,
    List.map_ofFn, List.prod_ofFn]
  rfl

end D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio

namespace D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio
open Equiv Finset
open scoped BigOperators
open D5.S3.Combinatorics.Geometry.CrownOrderPolytopeEnumeration

private theorem fixed_length_composition_count (m k : ℕ) (hm : 0 < m) :
    (Finset.univ.filter (fun d : Composition m => d.length = k+1)).card =
      (m-1).choose k := by
  classical
  have h := Fintype.card_congr (fixedLengthCompositionEquiv m (k+1) hm (by omega))
  rw [Fintype.card_finset_len,Fintype.card_fin] at h
  simpa only [Fintype.card_subtype, Nat.add_sub_cancel] using h

private theorem weighted_composition_sum (m : ℕ) (hm : 0 < m) (c : ℝ) :
    ∑ d : Composition m, c^d.length = c*(1+c)^(m-1) := by
  classical
  have hmap (d : Composition m) (hd : d ∈ (Finset.univ : Finset (Composition m))) :
      d.length-1 ∈ Finset.range m := by
    have h1 := d.length_le
    have h2 := d.length_pos_of_pos hm
    exact Finset.mem_range.mpr (by omega)
  have hterm (k : ℕ) :
      (∑ d ∈ (Finset.univ.filter fun d : Composition m => d.length-1=k), c^d.length) =
        ((m-1).choose k : ℝ)*c^(k+1) := by
    have hf : (Finset.univ.filter fun d : Composition m => d.length-1=k) =
        (Finset.univ.filter fun d : Composition m => d.length=k+1) := by
      ext d
      have h := d.length_pos_of_pos hm
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    rw [hf]
    calc
      (∑ d ∈ Finset.univ.filter (fun d : Composition m => d.length=k+1), c^d.length) =
          ∑ d ∈ Finset.univ.filter (fun d : Composition m => d.length=k+1), c^(k+1) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = ((m-1).choose k : ℝ)*c^(k+1) := by
        rw [Finset.sum_const, nsmul_eq_mul, fixed_length_composition_count m k hm]
  calc
    (∑ d : Composition m, c^d.length) =
        ∑ k ∈ Finset.range m, ∑ d ∈ (Finset.univ.filter fun d : Composition m => d.length-1=k),
          c^d.length := (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ k ∈ Finset.range m, ((m-1).choose k:ℝ)*c^(k+1) :=
      Finset.sum_congr rfl (fun k _ => hterm k)
    _ = c*(∑ k ∈ Finset.range m, ((m-1).choose k:ℝ)*c^k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_succ]
      ring
    _ = c*(1+c)^(m-1) := by
      congr 1
      rw [add_comm (1:ℝ) c, add_pow]
      have he : m-1+1=m := by exact Nat.sub_add_cancel hm
      simp only [he,one_pow,mul_one]
      apply Finset.sum_congr rfl
      intro k hk
      ring

end D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio

namespace D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio
open Equiv Finset
open scoped BigOperators
variable {n : ℕ} [NeZero n]

private theorem displacementTotal_le (σ : Perm (Fin n)) : displacementTotal σ ≤ n*(n-1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  calc
    displacementTotal σ ≤ ∑ j : Fin σ.support.card, (n-1) := by
      exact Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (stepCode σ _ j).isLt
    _ = σ.support.card*(n-1) := by simp
    _ ≤ n*(n-1) := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ σ.support)

private def displacementComposition (σ : Perm (Fin n)) (hσ : σ.IsCycle) :
    Composition (displacementTotal σ) where
  blocks := List.ofFn (fun j : Fin σ.support.card => (stepCode σ σ.support.card j).val)
  blocks_pos := by
    intro d hd
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
    exact Nat.pos_of_ne_zero (by
      intro hz
      apply stepCode_ne_zero σ hσ _ j
      exact Fin.ext (by simpa using hz))
  blocks_sum := List.sum_ofFn

private theorem displacementComposition_length (σ : Perm (Fin n)) (hσ : σ.IsCycle) :
    (displacementComposition σ hσ).length = σ.support.card := List.length_ofFn

private def cycleIndex (σ : Perm (Fin n)) : ℕ := displacementTotal σ / n - 1

private theorem cycleIndex_lt (σ : Perm (Fin n)) : cycleIndex σ < n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h := Nat.div_le_div_right (displacementTotal_le σ) (c := n)
  rw [Nat.mul_div_cancel_left _ hn] at h
  unfold cycleIndex
  omega

private theorem total_eq_index_mul (σ : Perm (Fin n)) (hσ : σ.IsCycle) :
    displacementTotal σ = (cycleIndex σ+1)*n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hg := sum_stepCode_val_ge σ hσ
  have hp : 0 < displacementTotal σ / n := Nat.div_pos hg hn
  have hd := Nat.div_mul_cancel (displacementTotal_dvd σ hσ)
  unfold cycleIndex
  rw [Nat.sub_add_cancel (by omega : 1 ≤ displacementTotal σ / n)]
  exact hd.symm

private theorem composition_code_injective (σ τ : Perm (Fin n)) (hσ : σ.IsCycle) (hτ : τ.IsCycle)
    (m : ℕ) (hσm : displacementTotal σ = m) (hτm : displacementTotal τ = m)
    (hr : cycleRoot σ = cycleRoot τ)
    (hc : (displacementComposition σ hσ).cast hσm =
      (displacementComposition τ hτ).cast hτm) : σ = τ := by
  have hb := congrArg Composition.blocks hc
  change List.ofFn (fun j : Fin σ.support.card => (stepCode σ σ.support.card j).val) =
    List.ofFn (fun j : Fin τ.support.card => (stepCode τ τ.support.card j).val) at hb
  have hk : σ.support.card = τ.support.card := by
    have h := congrArg List.length hb
    simpa only [List.length_ofFn] using h
  apply cycleCode_injective σ.support.card σ τ hσ hτ rfl hk.symm
  apply Prod.ext hr
  funext j
  apply Fin.ext
  have hh := congrArg (fun l : List ℕ => l[j.val]?) hb
  rw [List.getElem?_eq_getElem (by simpa using j.isLt),
      List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega)] at hh
  change (stepCode σ σ.support.card j).val = (stepCode τ σ.support.card j).val
  simpa only [List.getElem_ofFn,stepCode] using (Option.some.inj hh)

private theorem cycleWeight_le_total (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, 0 ≤ A i j)
    (he : ∀ i j, i ≠ j → A i j ≤ (6/5:ℝ)/(12/5:ℝ)^((i-j).val))
    (σ : Perm (Fin n)) (hσ : σ.IsCycle) :
    cycleWeight A σ ≤ (6/5:ℝ)^σ.support.card/(12/5:ℝ)^(displacementTotal σ) := by
  rw [cycleWeight_eq_orbit_product A σ hσ σ.support.card rfl]
  calc
    (∏ j : Fin σ.support.card, A (σ ((σ^j.val) (cycleRoot σ))) ((σ^j.val) (cycleRoot σ))) ≤
        ∏ j : Fin σ.support.card, (6/5:ℝ)/(12/5:ℝ)^(stepCode σ σ.support.card j).val := by
      apply Finset.prod_le_prod₀
      · intro j hj; exact ha _ _
      · intro j hj
        exact he _ _ (by
          have h := stepCode_ne_zero σ hσ σ.support.card j
          simpa only [stepCode,sub_ne_zero] using h)
    _ = (6/5:ℝ)^σ.support.card/(12/5:ℝ)^(displacementTotal σ) := by
      rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,displacementTotal]

end D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio

namespace D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio
open Equiv Finset
open scoped BigOperators
variable {n : ℕ} [NeZero n]

private def activity {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Perm α => σ.IsCycle), cycleWeight A σ

private theorem cycle_activity_index_le (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, 0 ≤ A i j)
    (he : ∀ i j, i ≠ j → A i j ≤ (6/5:ℝ)/(12/5:ℝ)^((i-j).val))
    (h : ℕ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) => σ.IsCycle ∧ cycleIndex σ = h),
      cycleWeight A σ ≤ (6*(n:ℝ)/11)*(11/12:ℝ)^((h+1)*n) := by
  classical
  let m := (h+1)*n
  have hm : 0 < m := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (NeZero.ne n))
  let cs := Finset.univ.filter (fun σ : Perm (Fin n) => σ.IsCycle ∧ cycleIndex σ = h)
  have hh (σ : cs) : σ.val.IsCycle ∧ cycleIndex σ.val = h :=
    (Finset.mem_filter.mp σ.property).2
  have ht (σ : cs) : displacementTotal σ.val = m := by
    rw [total_eq_index_mul σ.val (hh σ).1,(hh σ).2]
  let enc : cs → Fin n × Composition m := fun σ =>
    (cycleRoot σ.val,(displacementComposition σ.val (hh σ).1).cast (ht σ))
  let f : Fin n × Composition m → ℝ := fun p =>
    (6/5:ℝ)^p.2.length/(12/5:ℝ)^m
  have hi : Set.InjOn enc (Finset.univ : Finset cs) := by
    intro σ _ τ _ hc
    apply Subtype.ext
    exact composition_code_injective σ.val τ.val (hh σ).1 (hh τ).1 m (ht σ) (ht τ)
      (congrArg Prod.fst hc) (congrArg Prod.snd hc)
  have hb : (∑ σ ∈ cs, cycleWeight A σ) ≤ ∑ p : Fin n × Composition m, f p := by
    rw [← Finset.sum_attach cs (fun σ => cycleWeight A σ)]
    apply Finset.sum_le_sum_of_injOn enc hi (Finset.subset_univ _)
    · intro σ hσ
      have hf : f (enc σ) = (6/5:ℝ)^σ.val.support.card/(12/5:ℝ)^m := by
        change (6/5:ℝ)^(displacementComposition σ.val (hh σ).1).length/(12/5:ℝ)^m = _
        rw [displacementComposition_length]
      rw [hf,←ht σ]
      exact cycleWeight_le_total A ha he σ.val (hh σ).1
    · intro p hp hnot
      exact div_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
  calc
    (∑ σ ∈ cs, cycleWeight A σ) ≤ ∑ p : Fin n × Composition m, f p := hb
    _ = (n:ℝ) * ((6/5:ℝ)*(1+6/5:ℝ)^(m-1)/(12/5:ℝ)^m) := by
      simp only [f,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← Finset.sum_div,weighted_composition_sum m hm]
    _ = (6*(n:ℝ)/11)*(11/12:ℝ)^m := by
      have hq : (1+(6/5:ℝ)) = 11/5 := by norm_num
      rw [hq]
      have hm' : m-1+1=m := by exact Nat.sub_add_cancel hm
      have hqpow : (12/5:ℝ)^m = (12/5:ℝ)^(m-1)*(12/5:ℝ) := by
        rw [←pow_succ,hm']
      have hrpow : (11/12:ℝ)^m = (11/12:ℝ)^(m-1)*(11/12:ℝ) := by
        rw [←pow_succ,hm']
      have hpow : (11/5:ℝ)^(m-1) = (11/12:ℝ)^(m-1)*(12/5:ℝ)^(m-1) := by
        rw [←mul_pow]
        norm_num
      rw [hqpow,hrpow,hpow]
      field_simp
      <;> ring

private theorem cycle_activity_le (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, 0 ≤ A i j)
    (he : ∀ i j, i ≠ j → A i j ≤ (6/5:ℝ)/(12/5:ℝ)^((i-j).val)) :
    activity A ≤ cycleBound n := by
  classical
  let cs := Finset.univ.filter (fun σ : Perm (Fin n) => σ.IsCycle)
  have hc (σ : Perm (Fin n)) (hσ : σ ∈ cs) : cycleIndex σ ∈ Finset.range n :=
    Finset.mem_range.mpr (cycleIndex_lt σ)
  have hr0 : 0 ≤ (11/12:ℝ)^n := pow_nonneg (by norm_num) _
  have hr1 : (11/12:ℝ)^n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (NeZero.ne n)
  have hg : ∑ h ∈ Finset.range n, ((11/12:ℝ)^n)^h ≤ (1-(11/12:ℝ)^n)⁻¹ := by
    have hs := (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range n)
      (fun h _ => pow_nonneg hr0 h)
    simpa only [tsum_geometric_of_lt_one hr0 hr1] using hs
  calc
    activity A = ∑ h ∈ Finset.range n,
        ∑ σ ∈ cs.filter (fun σ => cycleIndex σ = h), cycleWeight A σ :=
      (Finset.sum_fiberwise_of_maps_to hc _).symm
    _ ≤ ∑ h ∈ Finset.range n, (6*(n:ℝ)/11)*(11/12:ℝ)^((h+1)*n) := by
      apply Finset.sum_le_sum
      intro h hh
      simpa only [cs,Finset.filter_filter,and_assoc] using cycle_activity_index_le A ha he h
    _ = (6*(n:ℝ)/11)*(11/12:ℝ)^n * ∑ h ∈ Finset.range n, ((11/12:ℝ)^n)^h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [pow_mul,pow_succ]
      ring
    _ ≤ (6*(n:ℝ)/11)*(11/12:ℝ)^n*(1-(11/12:ℝ)^n)⁻¹ :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = cycleBound n := by simp only [cycleBound,div_eq_mul_inv]

end D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio

namespace D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio
open D5.S1.Recurrence.PellCompanionGcd
open Equiv Finset Filter
open scoped BigOperators

private def normalized (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((P (n-1) : ℝ)⁻¹) • C n

private theorem normalized_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ normalized n i j := by
  unfold normalized C
  change 0 ≤ (P (n-1) : ℝ)⁻¹ * (P (n-1-(i-j).val) : ℝ)
  positivity

private theorem normalized_diagonal (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    normalized n i i = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have hp : (P (n-1):ℝ) ≠ 0 := by exact_mod_cast (pell_pos (n-1) (by omega)).ne'
  simp [normalized,C,Matrix.circulant_apply,hp]

private theorem normalized_entry (n : ℕ) (hn : 3 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    normalized n i j ≤ (6/5:ℝ)/(12/5:ℝ)^((i-j).val) := by
  haveI : NeZero n := ⟨by omega⟩
  have hd : 0 < (i-j).val := by
    apply Nat.pos_of_ne_zero
    intro hz
    apply sub_ne_zero.mpr hij
    exact Fin.ext (by simpa using hz)
  have hdn := (i-j).isLt
  have hm : n-1-(i-j).val < n-1 := by omega
  have h := pell_entry_majorant (n-1-(i-j).val) (n-1) (by omega) hm
  have he : n-1-(n-1-(i-j).val) = (i-j).val := by omega
  rw [he] at h
  simpa only [normalized,C,Matrix.smul_apply,smul_eq_mul,Matrix.circulant_apply,
    div_eq_mul_inv,mul_comm] using h

private theorem normalized_ratio (n : ℕ) (hn : 2 ≤ n) :
    (normalized n).permanent / (normalized n).det = A392132 n / A392131 n := by
  have hp : (P (n-1):ℝ) ≠ 0 := by exact_mod_cast (pell_pos (n-1) (by omega)).ne'
  simp only [normalized,Matrix.permanent_smul,Matrix.det_smul,Fintype.card_fin,
    A392131,A392132]
  exact mul_div_mul_left _ _ (pow_ne_zero n (inv_ne_zero hp))

private theorem activity_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (ha : ∀ i j, 0 ≤ A i j) : 0 ≤ activity A := by
  exact Finset.sum_nonneg (fun σ _ => cycleWeight_nonneg A ha σ)

private theorem normalized_activity_tendsto :
    Tendsto (fun n => activity (normalized n)) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => activity_nonneg _ (normalized_nonneg n)) _ cycleBound_tendsto
  filter_upwards [eventually_ge_atTop 3] with n hn
  haveI : NeZero n := ⟨by omega⟩
  exact cycle_activity_le (normalized n) (normalized_nonneg n) (normalized_entry n hn)

private theorem normalized_permanent_tendsto :
    Tendsto (fun n => (normalized n).permanent) atTop (nhds 1) := by
  have he : Tendsto (fun n => Real.exp (activity (normalized n))) atTop (nhds 1) := by
    simpa only [Function.comp_def,Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp normalized_activity_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact one_le_permanent _ (normalized_nonneg n) (normalized_diagonal n hn)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact permanent_le_exp_activity _ (normalized_nonneg n) (normalized_diagonal n hn)

private theorem normalized_determinant_tendsto :
    Tendsto (fun n => (normalized n).det) atTop (nhds 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hp : Tendsto (fun n => (normalized n).permanent-1) atTop (nhds 0) := by
    simpa using normalized_permanent_tendsto.sub (tendsto_const_nhds (x := (1:ℝ)))
  change Tendsto (fun n => |(normalized n).det-1|) atTop (nhds 0)
  apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ hp
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact determinant_error_le_permanent_error _ (normalized_nonneg n) (normalized_diagonal n hn)

theorem result : D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio.claim := by
  have hratio : Tendsto (fun n => A392132 n / A392131 n) atTop (nhds 1) := by
    have h := normalized_permanent_tendsto.div normalized_determinant_tendsto (by norm_num : (1:ℝ)≠0)
    simp only [div_self (by norm_num : (1:ℝ)≠0)] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact normalized_ratio n hn
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hratio ε hε
  refine ⟨max N 2,le_max_right _ _,?_⟩
  intro n hn
  simpa only [Real.dist_eq] using hN n (le_trans (le_max_left _ _) hn)

end D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio
end

end

namespace OMA.P_oeis_a392131

theorem pell_eq : ∀ n, OMA.S_oeis_a392131.pell n = D5.S1.Recurrence.PellCompanionGcd.P n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      rw [OMA.S_oeis_a392131.pell, D5.S1.Recurrence.PellCompanionGcd.P, pell_eq (n + 1), pell_eq n]

theorem C_eq (n : ℕ) :
    OMA.S_oeis_a392131.C n = D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio.C n := by
  unfold OMA.S_oeis_a392131.C D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio.C
  simp only [pell_eq]

end OMA.P_oeis_a392131

theorem OMA.solution : type_of% @OMA.S_oeis_a392131.main := by
  have h := D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio.result
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, -, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have := hN n hn
  simpa only [OMA.S_oeis_a392131.A392132, OMA.S_oeis_a392131.a, OMA.P_oeis_a392131.C_eq,
    D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio.A392132,
    D5.S3.Combinatorics.Permanental.SpeziaA392131PellCirculantRatio.A392131] using this
