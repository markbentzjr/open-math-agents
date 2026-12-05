import OMAReductions.R_Erdos101_erdos_101_R20_H2_R1
import Mathlib.Tactic

/-!
# Proof of Erdos101.erdos_101.R20.H2.R1.H1

We exhibit the six global quadratic basis functions `{1, x, y, x², x y, y²}` on `ℝ²`. Each is
represented globally by a bivariate polynomial of total degree `≤ 2`, and any nontrivial linear
combination `P = ∑ j : Fin 6, C (a j) * M j` (`a ≠ 0`) is a nonzero polynomial (verified by
evaluation at `(0, 0), (±1, 0), (0, ±1), (1, 1)`) of total degree `≤ 2`. By Bézout conic exclusion
(`four_lines_le_deg_of_deg_le_three` at `k = 2`), `P` can vanish on all four `T`-points of at most
`2` four-point lines, contradicting `3 ≤ A.card`.
-/

namespace ProofErdos101R20H2R1H1

open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R20_H2_R1
open scoped Classical

private noncomputable def quadMon (j : Fin 6) : MvPolynomial (Fin 2) ℝ :=
  match j with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X 0
  | ⟨2, _⟩ => X 1
  | ⟨3, _⟩ => X 0 ^ 2
  | ⟨4, _⟩ => X 0 * X 1
  | ⟨5, _⟩ => X 1 ^ 2

private lemma quadMon_deg_le_two (j : Fin 6) : (quadMon j).totalDegree ≤ 2 := by
  fin_cases j
  · simp [quadMon]
  · simp [quadMon]
  · simp [quadMon]
  · dsimp [quadMon]
    exact (MvPolynomial.totalDegree_pow (X (0 : Fin 2)) 2).trans (by simp)
  · dsimp [quadMon]
    exact (MvPolynomial.totalDegree_mul (X (0 : Fin 2)) (X 1)).trans (by simp)
  · dsimp [quadMon]
    exact (MvPolynomial.totalDegree_pow (X (1 : Fin 2)) 2).trans (by simp)

private lemma quadLinComb_deg_le_two (a : Fin 6 → ℝ) :
    (∑ j : Fin 6, MvPolynomial.C (a j) * quadMon j).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact quadMon_deg_le_two j)

private lemma coeff_zero_of_quadLinComb_eq_zero {a : Fin 6 → ℝ}
    (h0 : (∑ j : Fin 6, MvPolynomial.C (a j) * quadMon j) = 0) : a = 0 := by
  have hev : ∀ x y : ℝ,
      a 0 + a 1 * x + a 2 * y + a 3 * x ^ 2 + a 4 * (x * y) + a 5 * y ^ 2 = 0 := by
    intro x y
    have h := congrArg (MvPolynomial.eval ![x, y]) h0
    rw [map_zero, map_sum, Fin.sum_univ_six] at h
    simp only [quadMon, map_mul, map_pow, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  have e00 := hev 0 0
  have e10 := hev 1 0
  have em10 := hev (-1) 0
  have e01 := hev 0 1
  have em01 := hev 0 (-1)
  have e11 := hev 1 1
  have ha0 : a 0 = 0 := by linarith
  have ha1 : a 1 = 0 := by linarith
  have ha3 : a 3 = 0 := by linarith
  have ha2 : a 2 = 0 := by linarith
  have ha5 : a 5 = 0 := by linarith
  have ha4 : a 4 = 0 := by linarith
  funext j
  fin_cases j
  · exact ha0
  · exact ha1
  · exact ha2
  · exact ha3
  · exact ha4
  · exact ha5

theorem prove_h1 : OMA.R_Erdos101_erdos_101_R20_H2_R1.H1 := by
  let F₀ : Fin 6 → ℝ² → ℝ := fun j p => MvPolynomial.eval (fun i => p i) (quadMon j)
  refine ⟨F₀, ?_, ?_⟩
  · intro T j L _
    exact ⟨quadMon j, quadMon_deg_le_two j, fun _ _ _ => rfl⟩
  · intro T A hA3 hA_mem a ha_sum
    by_contra ha_nz
    let P : MvPolynomial (Fin 2) ℝ := ∑ j : Fin 6, MvPolynomial.C (a j) * quadMon j
    have hP_nz : P ≠ 0 := fun hP0 => ha_nz (coeff_zero_of_quadLinComb_eq_zero hP0)
    have hP_deg : P.totalDegree ≤ 2 := quadLinComb_deg_le_two a
    have hvan_T : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) P = 0 := by
      intro p hp
      dsimp [P]
      rw [map_sum]
      simpa [F₀] using ha_sum p hp
    have hle2 := four_lines_le_deg_of_deg_le_three hA_mem hP_nz (by decide : 2 ≤ 3) hP_deg
    have hflt_eq : A.filter (fun L => ∀ p ∈ T, p ∈ L →
        MvPolynomial.eval (fun i => p i) P = 0) = A := by
      ext L
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun _ p hp _ => hvan_T p hp
    rw [hflt_eq] at hle2
    omega

end ProofErdos101R20H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R1.H1 :=
  ProofErdos101R20H2R1H1.prove_h1
