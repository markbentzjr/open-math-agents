import OMAStatements.S_mo_313773
import Mathlib

-- Problem mo-313773: the matrices diag(2, 1/2) and the coordinate swap, as in the answer on
-- MathOverflow. The union of the two coordinate axes is invariant, but no line is.

open OMA.S_mo_313773

namespace OMA.P_mo_313773

noncomputable def M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![2, 0; 0, 1 / 2], !![0, 1; 1, 0]]

lemma M0_apply (v : Fin 2 → ℝ) : (M 0).mulVec v = ![2 * v 0, v 1 / 2] := by
  ext j
  fin_cases j <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma M1_apply (v : Fin 2 → ℝ) : (M 1).mulVec v = ![v 1, v 0] := by
  ext j
  fin_cases j <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma isUnit_M (i : Fin 2) : IsUnit (M i) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  fin_cases i <;> simp [M, Matrix.det_fin_two]

lemma vec_eq (w : Fin 2 → ℝ) : w = ![w 0, w 1] := by
  ext j
  fin_cases j <;> rfl

lemma irreducible : IsIrreducible M := by
  intro L hbot htop hinv
  have hmem : ∀ i v, v ∈ L → (M i).mulVec v ∈ L := by
    intro i v hv
    have : (M i).mulVec v ∈ (M i).mulVec '' (L : Set (Fin 2 → ℝ)) := ⟨v, hv, rfl⟩
    rw [hinv i] at this
    exact this
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hx : ![(3 / 2) * v 0, 0] ∈ L := by
    have h := L.sub_mem (hmem 0 v hv) (L.smul_mem (1 / 2 : ℝ) hv)
    convert h using 1
    rw [M0_apply]
    ext j
    fin_cases j <;> simp <;> ring
  have hy : ![0, (-3 / 2) * v 1] ∈ L := by
    have h := L.sub_mem (hmem 0 v hv) (L.smul_mem (2 : ℝ) hv)
    convert h using 1
    rw [M0_apply]
    ext j
    fin_cases j <;> simp <;> ring
  have hx' : ![0, (3 / 2) * v 0] ∈ L := by
    have h := hmem 1 _ hx
    rw [M1_apply] at h
    simpa using h
  have hy' : ![(-3 / 2) * v 1, 0] ∈ L := by
    have h := hmem 1 _ hy
    rw [M1_apply] at h
    simpa using h
  have he : ![(1 : ℝ), 0] ∈ L ∧ ![(0 : ℝ), 1] ∈ L := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hv0
        rw [vec_eq v, h0, h1]
        ext j
        fin_cases j <;> rfl
      constructor
      · convert L.smul_mem ((-3 / 2 * v 1)⁻¹) hy' using 1
        ext j
        fin_cases j <;> simp <;> field_simp
      · convert L.smul_mem ((-3 / 2 * v 1)⁻¹) hy using 1
        ext j
        fin_cases j <;> simp <;> field_simp
    · constructor
      · convert L.smul_mem ((3 / 2 * v 0)⁻¹) hx using 1
        ext j
        fin_cases j <;> simp <;> field_simp
      · convert L.smul_mem ((3 / 2 * v 0)⁻¹) hx' using 1
        ext j
        fin_cases j <;> simp <;> field_simp
  apply htop
  rw [Submodule.eq_top_iff']
  intro w
  have := L.add_mem (L.smul_mem (w 0) he.1) (L.smul_mem (w 1) he.2)
  convert this using 1
  ext j
  fin_cases j <;> simp

noncomputable def L0 : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj 0)
noncomputable def L1 : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj 1)

lemma mem_L0 (v : Fin 2 → ℝ) : v ∈ L0 ↔ v 0 = 0 := by
  simp [L0]

lemma mem_L1 (v : Fin 2 → ℝ) : v ∈ L1 ↔ v 1 = 0 := by
  simp [L1]

lemma L0_ne_bot : L0 ≠ ⊥ := by
  intro h
  have : ![(0 : ℝ), 1] ∈ L0 := (mem_L0 _).2 rfl
  rw [h, Submodule.mem_bot] at this
  have := congrFun this 1
  simp at this

lemma L0_ne_top : L0 ≠ ⊤ := by
  intro h
  have : ![(1 : ℝ), 0] ∈ L0 := h ▸ Submodule.mem_top
  rw [mem_L0] at this
  simp at this

lemma L1_ne_bot : L1 ≠ ⊥ := by
  intro h
  have : ![(1 : ℝ), 0] ∈ L1 := (mem_L1 _).2 rfl
  rw [h, Submodule.mem_bot] at this
  have := congrFun this 0
  simp at this

lemma L1_ne_top : L1 ≠ ⊤ := by
  intro h
  have : ![(0 : ℝ), 1] ∈ L1 := h ▸ Submodule.mem_top
  rw [mem_L1] at this
  simp at this

lemma L0_ne_L1 : L0 ≠ L1 := by
  intro h
  have : ![(0 : ℝ), 1] ∈ L0 := (mem_L0 _).2 rfl
  rw [h, mem_L1] at this
  simp at this

lemma union_eq :
    (⋃ L ∈ ({L0, L1} : Finset (Submodule ℝ (Fin 2 → ℝ))), (L : Set (Fin 2 → ℝ))) =
      {v | v 0 = 0 ∨ v 1 = 0} := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, SetLike.mem_coe,
    exists_prop, Set.mem_setOf_eq]
  constructor
  · rintro ⟨L, rfl | rfl, hv⟩
    · exact Or.inl ((mem_L0 v).1 hv)
    · exact Or.inr ((mem_L1 v).1 hv)
  · rintro (h | h)
    · exact ⟨L0, Or.inl rfl, (mem_L0 v).2 h⟩
    · exact ⟨L1, Or.inr rfl, (mem_L1 v).2 h⟩

lemma not_completely : ¬ IsCompletelyIrreducible M := by
  intro h
  apply h {L0, L1} ⟨L0, by simp⟩
  · intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · exact ⟨L0_ne_bot, L0_ne_top⟩
    · exact ⟨L1_ne_bot, L1_ne_top⟩
  · rw [union_eq]
    intro i
    ext w
    simp only [Set.mem_image, Set.mem_setOf_eq]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [M0_apply]
        rcases hv with hv | hv <;> simp [hv]
      · intro hw
        refine ⟨![w 0 / 2, 2 * w 1], ?_, ?_⟩
        · rcases hw with hw | hw <;> simp [hw]
        · rw [M0_apply]
          ext j
          fin_cases j <;> simp <;> ring
    · simp only [Fin.mk_one, Fin.isValue]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [M1_apply]
        rcases hv with hv | hv <;> simp [hv]
      · intro hw
        refine ⟨![w 1, w 0], ?_, ?_⟩
        · rcases hw with hw | hw <;> simp [hw]
        · rw [M1_apply]
          ext j
          fin_cases j <;> simp

end OMA.P_mo_313773

open OMA.P_mo_313773 in
theorem OMA.solution : type_of% @OMA.S_mo_313773.main :=
  ⟨2, 2, M, isUnit_M, irreducible, not_completely⟩
