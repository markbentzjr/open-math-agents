import OMAStatements.S_mo_66955
import Mathlib

open OMA.S_mo_66955

open MvPolynomial

theorem OMA.AY66955.gzero (m : ℕ) (hm : 0 < m) (g : MvPolynomial (Fin 1) ℝ)
    (hg : g.IsHomogeneous (m + 1)) (hl : pderiv 0 (pderiv 0 g) = 0) : g = 0 := by
  ext s
  rw [coeff_zero]
  have hs : s = Finsupp.single 0 (s 0) := by
    refine Finsupp.ext (fun i => ?_)
    rw [Fin.fin_one_eq_zero i, Finsupp.single_eq_same]
  by_cases hd : s.degree = m + 1
  · have hs0 : s 0 = m + 1 := by
      rw [← hd, Finsupp.degree_eq_sum, Fin.sum_univ_one]
    have h1 := congrArg (coeff (Finsupp.single 0 (m - 1))) hl
    rw [coeff_pderiv, coeff_pderiv, coeff_zero] at h1
    have e : Finsupp.single (0 : Fin 1) (m - 1) + Finsupp.single 0 1 + Finsupp.single 0 1 = s := by
      rw [hs, hs0, ← Finsupp.single_add, ← Finsupp.single_add]
      congr 1
      omega
    rw [e] at h1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · norm_cast at h
    · norm_cast at h
  · exact hg.coeff_eq_zero hd

/-- The statement is false as written. Counterexample: n = 1, d = 1, p = x^2, which is homogeneous of
degree 2 and equal to 1 on the unit sphere. For m > 0 every homogeneous harmonic polynomial of degree
m + 1 >= 2 in one variable is zero (its second derivative kills it), so a sum of their squares is 0,
while |x|^(2m) p = x^(2m+2) is not. (The answer is also negative in two variables: for p = x^2 + 2y^2
the squares of harmonic forms of degree m + 1 only carry the angular frequencies 0 and 2m + 2, but
|x|^(2m) p has frequency 2.) -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66955.main) := by
  intro h
  have hhom : (X 0 ^ 2 : MvPolynomial (Fin 1) ℝ).IsHomogeneous (2 * 1) := by
    simpa using isHomogeneous_X_pow (R := ℝ) (0 : Fin 1) 2
  obtain ⟨m, hm, k, g, hg, heq⟩ := h 1 1 (X 0 ^ 2) hhom (by
    intro x hx
    simp only [Fin.sum_univ_one] at hx
    simp [hx])
  have hz : ∀ j, g j = 0 := fun j => OMA.AY66955.gzero m hm (g j) (hg j).1 (by
    simpa [Fin.sum_univ_one] using (hg j).2)
  simp only [hz, Fin.sum_univ_one] at heq
  simp at heq
