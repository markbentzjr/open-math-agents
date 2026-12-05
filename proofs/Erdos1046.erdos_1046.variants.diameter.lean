import FormalConjectures.ErdosProblems.«1046»

/-!
# Erdős Problem 1046 — Lemniscate diameter

Replace `f` by `g = f ^ 2` (same closed unit lemniscate, even degree `N = 2 deg f`). For
`P(X) = ∏ (X - w_i v) - 1 ∈ (ℂ[v])[X]`, the power sum `b(v) = ∑_{i, j} (x_i(v) - x_j(v)) ^ m`
(`m = 2 N k`) is a polynomial in `v` by the fundamental theorem of symmetric polynomials.
On `‖v‖ = 1` we have `‖b(v)‖ ≤ N^2 D^m`, while at `v = 0` the roots are the `N`-th roots of unity
(containing `±1`), every summand has nonnegative real part, and `(1 - (-1))^m = 2^m ≤ (b 0).re`.
The maximum modulus principle forces `2 ≤ D`.
-/

open Polynomial Finset Metric

theorem OMA.solution : type_of% @Erdos1046.erdos_1046.variants.diameter := by
  classical
  intro f hf _
  by_cases h0 : f.natDegree = 0
  · simp [eq_one_of_monic_natDegree_zero hf h0, Erdos1046.closedLemniscate, ediam_univ_of_noncompact]
  set E := Erdos1046.closedLemniscate f
  by_contra! hdiam
  have hfin := ne_top_of_lt hdiam
  let D := (ediam E).toReal
  have hD : D < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hfin (by norm_num)).2 hdiam
  have hdist {z z'} (hz : z ∈ E) (hz' : z' ∈ E) : ‖z - z'‖ ≤ D := by
    simpa [D, edist_dist, dist_eq_norm] using ENNReal.toReal_mono hfin (edist_le_ediam_of_mem hz hz')
  let g := f ^ 2
  set N := 2 * f.natDegree
  have hN : g.natDegree = N := by simp [g, N, hf.natDegree_pow]
  have hNpos : 0 < N := by omega
  have hneg : (-1 : ℂ) ^ N = 1 := by simp [N, pow_mul]
  have enum (q : ℂ[X]) (hq : q.natDegree = N) : ∃ a : Fin N → ℂ, univ.val.map a = q.roots := by
    rw [← (splits_iff_card_roots.mp (IsAlgClosed.splits q)).trans hq]
    obtain ⟨l, hl⟩ := Quot.exists_rep q.roots
    rw [← (show (l : Multiset ℂ) = q.roots from hl)]
    exact ⟨l.get, by change Multiset.map l.get univ.val = ↑l; simp⟩
  obtain ⟨w, hw⟩ := enum g hN
  have hgeval (z : ℂ) : g.eval z = ∏ i, (z - w i) := by
    rw [(IsAlgClosed.splits g).eval_eq_prod_roots_of_monic (hf.pow 2), ← hw,
      Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (N : ℝ) ^ 2)
    (by linarith : D / 2 < 1)
  let m := 2 * N * k
  have hm : (N : ℝ) ^ 2 * D ^ m < (2 : ℝ) ^ m := by
    have hs := (pow_le_pow_of_le_one (by positivity) (by linarith)
      (show k ≤ m by dsimp [m]; nlinarith)).trans_lt hk
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hs; linarith
  let Q : (ℂ[X])[X] := ∏ i : Fin N, (X - C (C (w i) * X))
  let P := Q - 1
  have hQ : Q.natDegree = N := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp only [natDegree_X_sub_C]; simp
  have hPlt : (1 : (ℂ[X])[X]).natDegree < Q.natDegree := by simpa [hQ] using hNpos
  have hP : P.Monic := (monic_prod_X_sub_C _ univ).sub_of_left (degree_lt_degree hPlt)
  have hPN : P.natDegree = N := (natDegree_sub_eq_left_of_natDegree_lt hPlt).trans hQ
  let S : MvPolynomial (Fin N) ℂ := ∑ i, ∑ j, (MvPolynomial.X i - MvPolynomial.X j) ^ m
  have hS : S.IsSymmetric := fun σ => by
    simp only [S, map_sum, map_pow, map_sub, MvPolynomial.rename_X]
    exact Fintype.sum_equiv σ _ _ fun _ => Fintype.sum_equiv σ _ _ fun _ => rfl
  obtain ⟨p, hp⟩ :=
    MvPolynomial.esymmAlgHom_surjective (σ := Fin N) (R := ℂ) (n := N) (by simp) ⟨S, hS⟩
  let coeffs : Fin N → ℂ[X] := fun i => (-1) ^ (i.1 + 1) * P.coeff (N - (i.1 + 1))
  let b : ℂ[X] := MvPolynomial.aeval coeffs p
  have hb (v : ℂ) (x : Fin N → ℂ) (hx : univ.val.map x = (P.map (evalRingHom v)).roots) :
      b.eval v = ∑ i, ∑ j, (x i - x j) ^ m := by
    set G := P.map (evalRingHom v)
    have hGd : G.natDegree = N := (hP.natDegree_map _).trans hPN
    have hc (i : Fin N) :
        (coeffs i).eval v = MvPolynomial.aeval x (MvPolynomial.esymm (Fin N) ℂ (i.1 + 1)) := by
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hx]
      have hsc :=
        coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits G) (Nat.sub_le G.natDegree (i.1 + 1))
      rw [(hP.map _).leadingCoeff, Nat.sub_sub_self (hGd.symm ▸ i.2), one_mul] at hsc
      simp only [coeffs, eval_mul, eval_pow, eval_neg, eval_one, ← coe_evalRingHom, ← coeff_map,
        ← hGd]
      rw [hsc, ← mul_assoc, ← mul_pow]; norm_num
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    simp only [Polynomial.coe_aeval_eq_eval, hc]
    rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.esymmAlgHom_apply, hp]
    simp [S]
  have en (v : ℂ) : ∃ x : Fin N → ℂ, univ.val.map x = (P.map (evalRingHom v)).roots :=
    enum _ ((hP.natDegree_map _).trans hPN)
  have horigin : ‖b.eval 0‖ ≤ (N : ℝ) ^ 2 * D ^ m := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := 1)) b.differentiable.diffContOnCl (fun v hv => ?_)
      (subset_closure (by simp))
    have hv1 : ‖v‖ = 1 := by simpa [mem_sphere] using frontier_ball_subset_sphere hv
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv1
    obtain ⟨x, hx⟩ := en v
    have hfx (i : Fin N) : x i / v ∈ E := by
      have hz := (mem_roots (hP.map _).ne_zero).1 (hx ▸ Multiset.mem_map.2 ⟨i, mem_univ i, rfl⟩)
      simp [P, Q, Polynomial.map_prod, IsRoot.def, eval_prod, sub_eq_zero] at hz
      have hpr : v ^ N * g.eval (x i / v) = 1 := by
        rw [hgeval, show v ^ N * ∏ j, (x i / v - w j) = ∏ j, (x i / v - w j) * v by
          simp [prod_mul_distrib, mul_comm]]
        simpa [sub_mul, div_mul_cancel₀ _ hv0] using hz
      have : ‖f.eval (x i / v)‖ ^ 2 = 1 := by
        simpa [g, norm_mul, norm_pow, hv1] using congrArg norm hpr
      show ‖f.eval (x i / v)‖ ≤ 1; nlinarith [norm_nonneg (f.eval (x i / v))]
    rw [hb v x hx]
    refine ((norm_sum_le _ _).trans <| sum_le_sum fun i _ => (norm_sum_le _ _).trans <|
      sum_le_sum fun j _ => show ‖(x i - x j) ^ m‖ ≤ D ^ m by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [← sub_div, norm_div, hv1] using hdist (hfx i) (hfx j)) _).trans_eq
      (by simp [pow_two, mul_assoc])
  obtain ⟨x, hx⟩ := en 0
  have hroot0 (u : ℂ) : u ^ N = 1 ↔ ∃ i, x i = u := by
    rw [show P.map (evalRingHom 0) = X ^ N - 1 by simp [P, Q, Polynomial.map_prod]] at hx
    simpa [mem_roots (map_one (C (R := ℂ)) ▸ X_pow_sub_C_ne_zero hNpos 1), IsRoot.def,
      sub_eq_zero] using (congrArg (u ∈ ·) hx).symm
  obtain ⟨ix, hix⟩ := (hroot0 1).1 (one_pow _)
  obtain ⟨iy, hiy⟩ := (hroot0 (-1)).1 hneg
  have hnon (i j : Fin N) : 0 ≤ ((x i - x j) ^ m).re := by
    have hconj {z : ℂ} (hz : z ^ N = 1) : z * starRingEnd ℂ z = 1 := by
      have hz1 : ‖z‖ = 1 := (pow_left_inj₀ (norm_nonneg z) zero_le_one hNpos.ne').1
        (by simpa [norm_pow] using congrArg norm hz)
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]
    have hxN : x i ^ N = 1 := (hroot0 _).2 ⟨i, rfl⟩
    have hyN : x j ^ N = 1 := (hroot0 _).2 ⟨j, rfl⟩
    have hsq : (x i - x j) ^ 2 = -(x i * x j) * (Complex.normSq (x i - x j) : ℂ) := by
      rw [← Complex.mul_conj, map_sub]
      linear_combination (x i - x j) * x j * hconj hxN - (x i - x j) * x i * hconj hyN
    have hpN : ((x i - x j) ^ 2) ^ N = (Complex.normSq (x i - x j) : ℂ) ^ N := by
      simp [hsq, mul_pow, neg_pow, hxN, hyN, hneg]
    rw [pow_mul, pow_mul, hpN, ← pow_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact pow_nonneg (Complex.normSq_nonneg _) _
  refine (not_lt_of_ge <| le_trans ?_ <| (Complex.re_le_norm _).trans horigin) hm
  rw [hb 0 x hx]; simp only [Complex.re_sum]
  exact le_trans (le_of_eq <| by
    rw [hix, hiy, show (1 : ℂ) - -1 = (2 : ℝ) by norm_num,
      ← Complex.ofReal_pow, Complex.ofReal_re]) <|
    (single_le_sum (fun j _ => hnon ix j) (mem_univ iy)).trans <|
    single_le_sum (fun i _ => sum_nonneg fun j _ => hnon i j) (mem_univ ix)
