import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem subst_natDegree (F : MvPolynomial (Fin 2) ℝ) (u : Fin 2 → Polynomial ℝ)
    (hu : ∀ i, (u i).natDegree ≤ 1) :
    (MvPolynomial.eval₂ Polynomial.C u F).natDegree ≤ F.totalDegree := by
  rw [MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (MvPolynomial.le_totalDegree hm)
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m i) (hu i))

theorem line_eval (F : MvPolynomial (Fin 2) ℝ) (p₀ v : ℝ²) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i)) F) =
    MvPolynomial.eval (fun i => p₀ i + t * v i) F := by
  have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext x
    simp
  rw [MvPolynomial.polynomial_eval_eval₂, he, MvPolynomial.eval₂_id]
  refine congrArg (fun f => MvPolynomial.eval f F) ?_
  funext i
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]

theorem line_roots (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree ≤ d)
    (p₀ v : ℝ²) (t₀ : ℝ) (h0 : MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0)
    (R : Finset ℝ)
    [DecidablePred fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0] :
    (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d := by
  have hG : MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i)) F ≠ 0 := by
    intro hz
    apply h0
    rw [← line_eval, hz, Polynomial.eval_zero]
  have hu : ∀ i : Fin 2,
      (Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i) : Polynomial ℝ).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]
      exact Nat.zero_le 1
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C]
      exact Polynomial.natDegree_X_le
  have hdeg := subst_natDegree F
    (fun i => Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i)) hu
  have hsub : (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).val ⊆
      (MvPolynomial.eval₂ Polynomial.C
        (fun i => Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i)) F).roots := by
    intro t ht
    rw [Finset.mem_val, Finset.mem_filter] at ht
    rw [Polynomial.mem_roots hG, Polynomial.IsRoot.def, line_eval]
    exact ht.2
  exact (Polynomial.card_le_degree_of_subset_roots hsub).trans (hdeg.trans hF)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3.H2 := by
  intro d F hF p₀ v t₀ h0 R
  exact OMA.Fable.line_roots d F hF p₀ v t₀ h0 R
