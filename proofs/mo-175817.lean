import OMAStatements.S_mo_175817
import Mathlib

namespace Counter175817

open OMA.S_mo_175817

abbrev R := ZMod 4
abbrev M := R × R

def line (s : R) : Submodule R M where
  carrier := {x | x.2 = s * x.1}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change x.2 + y.2 = s * (x.1 + y.1); rw [mul_add, hx, hy]
  smul_mem' := by
    intro r x hx
    change r * x.2 = s * (r * x.1)
    rw [hx]; ring

def plane : Submodule R M where
  carrier := {x | 2 * x.2 = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change 2 * (x.2 + y.2) = 0; rw [mul_add, hx, hy, add_zero]
  smul_mem' := by
    intro r x hx
    change 2 * (r * x.2) = 0
    rw [mul_left_comm, hx, mul_zero]

lemma lines_span : line 0 ⊔ line 2 = plane := by
  ext x
  rw [Submodule.mem_sup]
  change (∃ u : M, u.2 = 0 * u.1 ∧ ∃ v : M, v.2 = 2 * v.1 ∧ u + v = x) ↔ 2 * x.2 = 0
  revert x
  decide

lemma line_colon (s : R) : (line s).colon Set.univ = ⊥ := by
  apply le_antisymm _ bot_le
  intro r hr
  have h := Submodule.mem_colon.mp hr ((0, 1) : M) (Set.mem_univ _)
  change r * 1 = s * (r * 0) at h
  simpa using h

lemma plane_prime : primeSubmodule plane := by
  constructor
  · intro h
    have hm : ((0, 1) : M) ∈ plane := h ▸ Submodule.mem_top
    exact (by decide : ¬ (2 : R) * 1 = 0) hm
  · intro r x
    simp only [Submodule.mem_colon, Set.mem_univ, forall_const]
    change 2 * (r * x.2) = 0 → (∀ y : M, 2 * (r * y.2) = 0) ∨ 2 * x.2 = 0
    revert r x
    decide

lemma plane_colon (r : R) : r ∈ plane.colon Set.univ ↔ 2 * r = 0 := by
  simp only [Submodule.mem_colon, Set.mem_univ, forall_const]
  change (∀ y : M, 2 * (r * y.2) = 0) ↔ 2 * r = 0
  revert r
  decide

end Counter175817

open Counter175817 OMA.S_mo_175817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175817.main) := by
  intro h
  letI : Nontrivial R := ⟨0, 1, by decide⟩
  have hr : primeRadical plane = plane :=
    le_antisymm (sInf_le ⟨le_rfl, plane_prime⟩) (le_sInf fun _ hP => hP.1)
  specialize h R M (line 0) (line 2)
  rw [lines_span, hr, line_colon, line_colon, sup_idem] at h
  have heq : plane.colon Set.univ = (⊥ : Ideal R).radical := by
    ext r
    rw [plane_colon, Ideal.mem_radical_iff]
    change 2 * r = 0 ↔ ∃ n : ℕ, r ^ n = 0
    constructor
    · intro h2
      refine ⟨2, ?_⟩
      revert h2
      revert r
      decide
    · intro hnil
      by_contra h2
      have hu : IsUnit r := by
        have hall : ∀ s : R, 2 * s ≠ 0 → ∃ t : R, s * t = 1 := by decide
        obtain ⟨t, ht⟩ := hall r h2
        exact isUnit_iff_exists_inv.mpr ⟨t, ht⟩
      exact hu.not_isNilpotent hnil
  have hm : (2 : R) ∈ plane.colon Set.univ := (plane_colon 2).mpr (by decide)
  rw [h heq] at hm
  exact (by decide : (2 : R) ≠ 0) hm
