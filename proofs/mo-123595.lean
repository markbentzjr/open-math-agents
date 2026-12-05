import OMAStatements.S_mo_123595
import Mathlib

open OMA.S_mo_123595
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_123595.main := by
  intro K _ _ n J f
  constructor
  · intro H
    choose h p q hx using H
    let g : zeroLocus K J → MvPolynomial (Fin n) K := fun x => h x * q x
    let I : Ideal (MvPolynomial (Fin n) K) := J ⊔ Ideal.span (Set.range g)
    have hempty : zeroLocus K I = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      have hyJ : y ∈ zeroLocus K J := zeroLocus_anti_mono le_sup_left hy
      let y' : zeroLocus K J := ⟨y, hyJ⟩
      have hg : g y' ∈ I := Ideal.mem_sup_right (Ideal.subset_span ⟨y', rfl⟩)
      have h0 := hy _ hg
      have h1 := (hx y').1
      have h2 := ((hx y').2 y' h1).1
      simp only [g, map_mul] at h0
      exact mul_ne_zero h1 h2 h0
    have hrad : I.radical = ⊤ := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I, hempty, vanishingIdeal_empty]
    have hI : (1 : MvPolynomial (Fin n) K) ∈ I := by
      rw [Ideal.radical_eq_top.mp hrad]; exact Submodule.mem_top
    obtain ⟨j, hj, z, hz, hjz⟩ := Submodule.mem_sup.mp hI
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hz
    refine ⟨c.sum (fun i a => a * h i * p i), ?_⟩
    intro y
    have key : ∀ i, aeval y.val (h i) * aeval y.val (p i) = aeval y.val (h i * q i) * f y := by
      intro i
      by_cases hh : aeval y.val (h i) = 0
      · rw [hh, zero_mul, map_mul, hh, zero_mul, zero_mul]
      · rw [map_mul, mul_assoc, ((hx i).2 y hh).2]
    have hj0 : aeval y.val j = 0 := y.2 j hj
    have h1 : aeval y.val z = 1 := by
      have := congrArg (aeval y.val) hjz
      rw [map_add, hj0, zero_add, map_one] at this
      exact this
    calc f y = aeval y.val z * f y := by rw [h1, one_mul]
      _ = aeval y.val (c.sum (fun i a => a * h i * p i)) := by
        rw [← hc]
        simp only [Finsupp.sum, map_sum, Finset.sum_mul, smul_eq_mul, map_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_assoc (aeval y.val (c i)) (aeval y.val (h i)), key i, mul_assoc]
  · rintro ⟨P, hP⟩ x
    refine ⟨1, P, 1, by simp, fun y _ => ⟨by simp, by simp [hP y]⟩⟩
