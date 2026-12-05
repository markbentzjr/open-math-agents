import OMAStatements.S_mo_364174
import Mathlib

open OMA.S_mo_364174

private lemma stretch {u v U V t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hU : U^2 = u^2-t) (hV : V^2 = v^2-t) (hUn : 0 ≤ U) (hVn : 0 ≤ V)
    (ht : 0 ≤ t) : (u-v)^2 ≤ (U-V)^2 := by
  have hn : 0 ≤ u*v-t := by
    rcases le_total u v with h | h
    · nlinarith [mul_nonneg hu.le (sub_nonneg.mpr h), sq_nonneg U]
    · nlinarith [mul_nonneg hv.le (sub_nonneg.mpr h), sq_nonneg V]
  have hh : (U*V)^2 ≤ (u*v-t)^2 := by
    rw [mul_pow, hU, hV]
    nlinarith [mul_nonneg ht (sq_nonneg (u-v))]
  have := (sq_le_sq₀ (mul_nonneg hUn hVn) hn).mp hh
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_364174.main := by
  intro n k p ⟨hpos, hunit⟩ hsep
  classical
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_min_image
    (fun z : Fin (k+3) × Fin (n+3) => (p z.1 z.2)^2) Finset.univ_nonempty
  let t := (p m.1 m.2)^2 / 2
  have ht : 0 < t := half_pos (sq_pos_of_pos (hpos ..))
  have htj (i j) : t < (p i j)^2 :=
    lt_of_lt_of_le (by dsimp [t]; linarith [sq_pos_of_pos (hpos m.1 m.2)])
      (hm (i,j) (Finset.mem_univ _))
  let A i j := Real.sqrt ((p i j)^2-t)
  have hA i j : (A i j)^2 = (p i j)^2-t := Real.sq_sqrt (sub_nonneg.mpr (htj i j).le)
  let D := 1 - ((n+3 : ℕ) : ℝ)*t
  have hsum i : ∑ j, (A i j)^2 = D := by
    simp only [hA, Finset.sum_sub_distrib, hunit, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, D]
  have hD : 0 < D := by
    rw [← hsum 0]
    exact Finset.sum_pos (fun j _ => sq_pos_of_pos (Real.sqrt_pos.2 (sub_pos.mpr (htj 0 j))))
      Finset.univ_nonempty
  have hD1 : D < 1 := by dsimp [D]; linarith [mul_pos (show (0:ℝ) < (n+3:ℕ) by positivity) ht]
  let q i j := A i j / Real.sqrt D
  have hr := Real.sq_sqrt hD.le
  refine ⟨q, ⟨fun i j => div_pos (Real.sqrt_pos.2 (sub_pos.mpr (htj i j))) (Real.sqrt_pos.2 hD),
    fun i => ?_⟩, ?_⟩
  · simp only [q, div_pow, hr, ← Finset.sum_div, hsum, div_self hD.ne']
  · unfold separation
    apply (Finset.lt_inf'_iff ..).2
    intro z hz
    have h1 : separation p ≤ sqDist (p z.1) (p z.2) := Finset.inf'_le _ hz
    have hs : sqDist (p z.1) (p z.2) ≤ ∑ j, (A z.1 j - A z.2 j)^2 := by
      apply Finset.sum_le_sum
      intro j _
      exact stretch (hpos ..) (hpos ..) (hA ..) (hA ..) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ht.le
    have he : sqDist (q z.1) (q z.2) = (∑ j, (A z.1 j-A z.2 j)^2)/D := by
      simp only [sqDist, q, ← sub_div, div_pow, hr, Finset.sum_div]
    change separation p < sqDist (q z.1) (q z.2)
    rw [he, lt_div_iff₀ hD]
    exact (mul_lt_of_lt_one_right hsep hD1).trans_le (h1.trans hs)
