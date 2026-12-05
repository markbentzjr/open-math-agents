import FormalConjectures.ErdosProblems.«91»

-- Problem: Erdős Problem 91 — unitSquare optimal
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/91.lean:120 (declaration Erdos91.erdos_91.test.unitSquare_optimal)
-- Credit: @rorcores (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# The unit square is an optimal four-point configuration

The unit square has four points and its distances are `1` and `√2`, so it determines at most two
distinct distances. Conversely, four points of the plane never determine a single distance: if all
six distances were equal, the three difference vectors from one of the points would have a
nonsingular Gram matrix, which is impossible for three vectors in dimension two. Hence the minimum
number of distinct distances over four-point sets is two, and the unit square attains it.
-/

open EuclideanGeometry

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.unitSquare_optimal := by
  have d (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have g (u1 u2 v1 v2 w1 w2 D : ℝ) (a : u1 ^ 2 + u2 ^ 2 = D) (b : v1 ^ 2 + v2 ^ 2 = D)
      (c : w1 ^ 2 + w2 ^ 2 = D) (e : u1 * v1 + u2 * v2 = D / 2) (f : u1 * w1 + u2 * w2 = D / 2)
      (h : v1 * w1 + v2 * w2 = D / 2) : D = 0 := by
    have k : (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) * (w1 ^ 2 + w2 ^ 2)
        + 2 * (u1 * v1 + u2 * v2) * (u1 * w1 + u2 * w2) * (v1 * w1 + v2 * w2)
        - (u1 ^ 2 + u2 ^ 2) * (v1 * w1 + v2 * w2) ^ 2
        - (v1 ^ 2 + v2 ^ 2) * (u1 * w1 + u2 * w2) ^ 2
        - (w1 ^ 2 + w2 ^ 2) * (u1 * v1 + u2 * v2) ^ 2 = 0 := by ring
    rw [a, b, c, e, f, h] at k
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination 2 * k)
  have L (S : Finset ℝ²) (hS : S.card = 4) : 2 ≤ distinctDistances S := by
    by_contra! h
    have hc : (distanceSet S).card ≤ 1 := Nat.le_of_lt_succ h
    let e := (S.equivFinOfCardEq hS).symm
    let p (i : Fin 4) : ℝ² := (e i).1
    have hi : Function.Injective p := Subtype.val_injective.comp e.injective
    have he (i j : Fin 4) (hne : i ≠ j := by decide) :
        (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 = dist (p 0) (p 1) ^ 2 := by
      rw [← d]
      have hd (i j : Fin 4) (hne : i ≠ j) : dist (p i) (p j) ∈ distanceSet S :=
        Finset.mem_image.2 ⟨(p i, p j), Finset.mem_offDiag.2 ⟨(e i).2, (e j).2, hi.ne hne⟩, rfl⟩
      exact congrArg (· ^ 2) (Finset.card_le_one.1 hc _ (hd i j hne) _ (hd 0 1 (by decide)))
    have := he 0 1
    have := he 0 2
    have := he 0 3
    have := he 1 2
    have := he 1 3
    have := he 2 3
    exact (pow_pos (dist_pos.2 (hi.ne (by decide : (0 : Fin 4) ≠ 1))) 2).ne' <|
      g (p 1 0 - p 0 0) (p 1 1 - p 0 1) (p 2 0 - p 0 0) (p 2 1 - p 0 1)
        (p 3 0 - p 0 0) (p 3 1 - p 0 1) _
        (by linear_combination he 0 1) (by linear_combination he 0 2) (by linear_combination he 0 3)
        (by linear_combination (he 0 1 + he 0 2 - he 1 2) / 2)
        (by linear_combination (he 0 1 + he 0 3 - he 1 3) / 2)
        (by linear_combination (he 0 2 + he 0 3 - he 2 3) / 2)
  have hc : Erdos91.unitSquare.card = 4 := by simp [Erdos91.unitSquare]
  have hs : distanceSet Erdos91.unitSquare ⊆ ({1, Real.sqrt 2} : Finset ℝ) := fun r hr => by
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 hr
    simp only [Erdos91.unitSquare, Finset.mem_offDiag, Finset.mem_insert,
      Finset.mem_singleton] at hpq
    obtain ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl, hne⟩ := hpq
    all_goals first
      | exact absurd rfl hne
      | (rw [← Real.sqrt_sq dist_nonneg, d]; norm_num)
  have h2 : distinctDistances Erdos91.unitSquare = 2 :=
    le_antisymm ((Finset.card_le_card hs).trans Finset.card_le_two) (L _ hc)
  refine ⟨hc, ?_⟩
  rw [h2]
  refine le_antisymm (le_csInf ⟨_, Erdos91.unitSquare, hc, rfl⟩ ?_) (Nat.sInf_le ⟨_, hc, h2⟩)
  rintro m ⟨S, hS, rfl⟩
  exact L S hS
