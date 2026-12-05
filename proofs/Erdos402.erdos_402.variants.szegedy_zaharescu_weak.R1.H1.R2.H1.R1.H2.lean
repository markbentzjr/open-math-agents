import OMAReductions.R_Erdos402_erdos_402_variants_szegedy_zaharescu_weak_R1_H1_R2_H1_R1
-- Step Erdos402.erdos_402.variants.szegedy_zaharescu_weak.R1.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos402.erdos_402.variants.szegedy_zaharescu_weak.R1.H1.R2.H1.R1
-- Credit: @ehsanmok
-- Same statement as step Erdos402.erdos_402.variants.szegedy_zaharescu_weak.R1.H2.R1.H1.R1.H2 (proved there by ivillar);
-- same route: psi - theta is O(sqrt x) (Mathlib), theta <= psi, and theta x - theta y sums log p <= log x over primes in (y, x].

open Finset in
theorem OMA.solution :
    OMA.R_Erdos402_erdos_402_variants_szegedy_zaharescu_weak_R1_H1_R2_H1_R1.H2 := by
  obtain ⟨C0, hC0⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C0 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro x y hyx
  have h1 := hC0 (x : ℝ)
  have h2 : Chebyshev.theta (y : ℝ) ≤ Chebyshev.psi (y : ℝ) := Chebyshev.theta_le_psi _
  have hsplit : Nat.primesLE x = Nat.primesLE y ∪ (Ioc y x).filter Nat.Prime := by
    ext p
    simp only [mem_union, Nat.mem_primesLE, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hpx, hp⟩
      by_cases hpy : p ≤ y
      · exact Or.inl ⟨hpy, hp⟩
      · exact Or.inr ⟨⟨by omega, hpx⟩, hp⟩
    · rintro (⟨hpy, hp⟩ | ⟨⟨_, hpx⟩, hp⟩)
      · exact ⟨hpy.trans hyx, hp⟩
      · exact ⟨hpx, hp⟩
  have hdisj : Disjoint (Nat.primesLE y) ((Ioc y x).filter Nat.Prime) := by
    rw [disjoint_left]
    intro p hp hq
    have a := (Nat.mem_primesLE.mp hp).1
    have b := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  have h3 : Chebyshev.theta (x : ℝ) - Chebyshev.theta (y : ℝ) ≤
      (((Ioc y x).filter Nat.Prime).card : ℝ) * Real.log x := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
      hsplit, sum_union hdisj, add_sub_cancel_left]
    calc (∑ p ∈ (Ioc y x).filter Nat.Prime, Real.log p)
        ≤ ∑ _p ∈ (Ioc y x).filter Nat.Prime, Real.log x := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
          exact Real.log_le_log (by exact_mod_cast hpp.pos)
            (by exact_mod_cast (mem_Ioc.mp hpI).2)
      _ = (((Ioc y x).filter Nat.Prime).card : ℝ) * Real.log x := by
          rw [sum_const, nsmul_eq_mul]
  have h4 : C0 * Real.sqrt x ≤ max C0 1 * Real.sqrt x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  linarith
