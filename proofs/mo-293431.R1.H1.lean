import OMAReductions.R_mo_293431_R1
-- Credit: @pankajarm

open MvPowerSeries

namespace OMA.X293431

open OMA.S_mo_293431

noncomputable section

/-! ## Generic substitution helpers -/

instance instDomPS (V : Type) : IsDomain (MvPowerSeries V ℚ) := NoZeroDivisors.to_isDomain _

/-- No square root of a variable. -/
lemma not_sq_X {C : Type} (x0 : C) (r : MvPowerSeries C ℚ) : r ^ 2 ≠ X x0 := by
  classical
  intro h
  have hc : constantCoeff r = 0 := by
    have := congrArg constantCoeff h
    simp only [map_pow, constantCoeff_X] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have := congrArg (coeff (Finsupp.single x0 1)) h
  rw [coeff_X, if_pos rfl, pow_two, coeff_mul, Finset.sum_eq_zero] at this
  · exact zero_ne_one this
  · rintro ⟨p1, p2⟩ hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    have hd := congrArg Finsupp.degree hp
    rw [map_add, Finsupp.degree_single] at hd
    rcases Nat.eq_zero_or_pos (Finsupp.degree p1) with h0 | h0
    · rw [(Finsupp.degree_eq_zero_iff p1).mp h0, coeff_zero_eq_constantCoeff_apply, hc,
        zero_mul]
    · have h0' : Finsupp.degree p2 = 0 := by omega
      rw [(Finsupp.degree_eq_zero_iff p2).mp h0', coeff_zero_eq_constantCoeff_apply, hc,
        mul_zero]

/-! ## The substitution `x ↦ t² - y t` on the ambient ring -/

/-! ## The ideals -/

/-! ## Degree bookkeeping -/

/-! ## Assembling -/

lemma gMonic : g.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero

lemma gIrr : Irreducible g := by
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three gMonic
    (by rw [g, Polynomial.natDegree_X_pow_sub_C]) (by rw [g, Polynomial.natDegree_X_pow_sub_C]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem (fun r hr => ?_)
  rw [Polynomial.mem_roots gMonic.ne_zero, Polynomial.IsRoot.def] at hr
  have h0 : r ^ 2 - X () = 0 := by simpa [g] using hr
  exact not_sq_X () r (sub_eq_zero.mp h0)

end

end OMA.X293431

-- Step H1 of mo-293431.R1: irreducibility of `g = T^2 - x` over `PS Unit`; this is exactly the
-- accepted proof's own `gIrr` (Monic quadratic without a root, since `x` is not a square).
theorem OMA.solution : OMA.R_mo_293431_R1.H1 := OMA.X293431.gIrr
