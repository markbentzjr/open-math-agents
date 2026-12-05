import FormalConjectures.ErdosProblems.«174»

-- Problem: Erdős Problem 174 — brick
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/174.lean:122 (declaration Erdos174.erdos_174.variants.brick)
-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma box_ramsey (k : ℕ) : ∀ n : ℕ, ∃ M : ℕ, ∀ χ : (Fin n → Fin M) → Fin k,
    ∃ j0 j1 : Fin n → Fin M, (∀ i, j0 i ≠ j1 i) ∧ ∃ col : Fin k, ∀ b : Fin n → Bool,
      χ (fun i => if b i then j1 i else j0 i) = col := by
  intro n
  induction n with
  | zero => exact ⟨0, fun χ => ⟨Fin.elim0, Fin.elim0, nofun, χ Fin.elim0, fun b => congr_arg χ (funext nofun)⟩⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M + Fintype.card ((Fin n → Fin M) → Fin k) + 1, fun χ => ?_⟩
    obtain ⟨e, he⟩ : ∃ e : Fin M → Fin (M + Fintype.card ((Fin n → Fin M) → Fin k) + 1), e.Injective :=
      ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    obtain ⟨j, j', hjj', hψ⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j u => χ (Fin.cons j (e ∘ u))) (by simp)
    obtain ⟨u0, u1, hu, col, hcol⟩ := hM fun u => χ (Fin.cons j (e ∘ u))
    refine ⟨Fin.cons j (e ∘ u0), Fin.cons j' (e ∘ u1), fun i => ?_, col, fun b => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hjj'
      · simpa using fun h => hu i (he h)
    · have h := hcol fun i => b i.succ
      have h2 := congrFun hψ fun i => if b i.succ then u1 i else u0 i
      by_cases hb : b 0 <;> [convert h2.symm.trans h using 2; convert h using 2] <;>
        funext i <;> refine Fin.cases ?_ (fun i => ?_) i <;> simp [hb] <;> split_ifs <;> rfl

theorem OMA.solution : type_of% @Erdos174.erdos_174.variants.brick := by
  intro n a
  refine ⟨.subset (Set.finite_range fun b : Fin n → Bool =>
    (WithLp.toLp 2 fun i => if b i then a i else 0 : EuclideanSpace ℝ (Fin n)))
    fun x hx => ⟨fun i => decide (x i = a i), ?_⟩, fun k hk => ?_⟩
  · ext i
    simp only
    rcases hx i with h | h <;> simp [h, eq_comm]
  · obtain ⟨M, hM⟩ := box_ramsey k n
    refine ⟨n * M, fun c => ?_⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = 1 / 2 := ⟨√(1 / 2), Real.sq_sqrt (by norm_num)⟩
    let G : (Fin n → Fin M) → EuclideanSpace ℝ (Fin (n * M)) := fun J =>
      WithLp.toLp 2 fun t => let im := finProdFinEquiv.symm t
        if im.2 = J im.1 then s * a im.1 else 0
    obtain ⟨j0, j1, hj, col, hcol⟩ := hM fun J => c (G J)
    let p' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n * M)) := fun x =>
      WithLp.toLp 2 fun t => let im := finProdFinEquiv.symm t
        s * ((if im.2 = j1 im.1 then x im.1 else 0) + (if im.2 = j0 im.1 then a im.1 - x im.1 else 0))
    refine ⟨fun x => p' x, fun x y => ?_, col, fun x => ?_⟩
    · rw [edist_dist, edist_dist]
      congr 1
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      congr 1
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [p', Equiv.symm_apply_apply, Real.dist_eq, sq_abs]
      have key : ∀ m : Fin M,
          (s * ((if m = j1 i then x.1 i else 0) + (if m = j0 i then a i - x.1 i else 0)) -
            s * ((if m = j1 i then y.1 i else 0) + (if m = j0 i then a i - y.1 i else 0))) ^ 2 =
          (if m = j1 i then (1 / 2) * (x.1 i - y.1 i) ^ 2 else 0) +
          (if m = j0 i then (1 / 2) * (x.1 i - y.1 i) ^ 2 else 0) := fun m => by
        have := hj i
        split_ifs <;> grind
      rw [Finset.sum_congr rfl fun m _ => key m, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      ring
    · have hx := x.2
      have : p' x = G (fun i => if decide (x.1 i = a i) then j1 i else j0 i) := by
        ext t
        simp only [p', G]
        have := hj (finProdFinEquiv.symm t).1
        have := hx (finProdFinEquiv.symm t).1
        split_ifs <;> simp_all
      show c (p' x) = col
      rw [this]
      exact hcol fun i => decide (x.1 i = a i)
