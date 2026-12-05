import OMAStatements.S_mo_294475
import Mathlib

namespace MO294475
open OMA.S_mo_294475 AddMonoidAlgebra

abbrev R := AddMonoidAlgebra ℂ (ZMod 4)

noncomputable def s2 : R := single 2 1
noncomputable def a : R := s2 - 1
noncomputable def b : R := s2 + 1

lemma s2_sq : s2 * s2 = 1 := by
  rw [s2, single_mul_single, one_mul, show (2 : ZMod 4) + 2 = 0 by decide]
  rfl

lemma ab : a * b = 0 := by
  have h : a * b = s2 * s2 - 1 := by unfold a b; ring
  rw [h, s2_sq, sub_self]

lemma coeff_a (x : ZMod 4) : a.coeff x = (if x = 2 then 1 else 0) - (if x = 0 then 1 else 0) := by
  simp [a, s2, coeff_sub, coeff_single, one_def, Finsupp.single_apply, eq_comm]

lemma coeff_b (x : ZMod 4) : b.coeff x = (if x = 2 then 1 else 0) + (if x = 0 then 1 else 0) := by
  simp [b, s2, coeff_add, coeff_single, one_def, Finsupp.single_apply, eq_comm]

lemma supp_a : a.coeff.support ⊆ {0, 2} := by
  intro x hx
  rw [Finsupp.mem_support_iff, coeff_a] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra h
  push Not at h
  simp [h.1, h.2] at hx

lemma supp_b : b.coeff.support ⊆ {0, 2} := by
  intro x hx
  rw [Finsupp.mem_support_iff, coeff_b] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra h
  push Not at h
  simp [h.1, h.2] at hx

lemma a_ne : a ≠ 0 := by
  intro h
  have := coeff_a 2
  rw [h, if_neg (show (2 : ZMod 4) ≠ 0 by decide)] at this
  norm_num at this

lemma b_ne : b ≠ 0 := by
  intro h
  have := coeff_b 2
  rw [h, if_neg (show (2 : ZMod 4) ≠ 0 by decide)] at this
  norm_num at this

theorem disproof : ¬ (type_of% @OMA.S_mo_294475.main) := by
  intro h
  have h1 := h 4 (by norm_num) a b a_ne b_ne ab
  have c1 := Finset.card_le_card supp_a
  have c2 := Finset.card_le_card supp_b
  have : ({0, 2} : Finset (ZMod 4)).card = 2 := by decide
  omega

end MO294475

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294475.main) := MO294475.disproof
