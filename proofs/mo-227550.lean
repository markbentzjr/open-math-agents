import OMAStatements.S_mo_227550

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_227550.main := by
  classical
  intro G _ _ K a ha _ hinv σ
  let A := MvPolynomial G ℚ
  let e (g : G) : A →* K := (aeval (fun i => a (g * i)) : A →ₐ[ℚ] K).toRingHom.toMonoidHom
  let v (g : G) : A →* K := σ.toRingEquiv.toRingHom.toMonoidHom.comp (e g)
  have eval_X (g i : G) : e g (X i) = a (g * i) := MvPolynomial.aeval_X (fun j : G => a (g * j)) i
  have twist_X (g i : G) : v g (X i) = σ (a (g * i)) := by simpa [v] using congrArg σ (eval_X g i)
  have hv : Function.Injective v := by
    intro g h hgh
    apply ha
    apply σ.injective
    simpa [twist_X] using DFunLike.congr_fun hgh (X (1 : G))
  have traces (P : A) : ∑ g, e g P = ∑ g, v g P := by
    let S : A := ∑ g : G, rename (g * ·) P
    have hS (k : G) : rename (k * ·) S = S := by
      simp only [S, map_sum, rename_rename]
      simpa [Function.comp_def, mul_assoc] using
        Equiv.sum_comp (Equiv.mulLeft k) (fun g : G => rename (g * ·) P)
    obtain ⟨q, hq⟩ := hinv S hS
    have hsum : ∑ g, e g P = algebraMap ℚ K q := by
      simpa [S, map_sum, aeval_rename, e, Function.comp_def] using hq
    change ∑ g, e g P = ∑ g, σ (e g P)
    rw [← map_sum, hsum, σ.commutes]
  let counts (u : G → (A →* K)) : (A →* K) →₀ K := ∑ g, Finsupp.single (u g) 1
  have heq : counts e = counts v := by
    apply (linearIndependent_monoidHom A K)
    funext P
    simpa [counts, Finsupp.linearCombination_single, Finset.sum_apply] using traces P
  have found : ∃ g, e g = v 1 := by
    by_contra! h
    have hz : counts e (v 1) = 0 := by
      simp [counts, Finsupp.finset_sum_apply, Finsupp.single_apply, h]
    have ho : counts v (v 1) = 1 := by
      simp [counts, Finsupp.finset_sum_apply, Finsupp.single_apply, hv.eq_iff]
    rw [heq, ho] at hz
    exact one_ne_zero hz
  obtain ⟨g, hg⟩ := found
  refine ⟨g, fun i => ?_⟩
  simpa only [eval_X, twist_X, one_mul] using (DFunLike.congr_fun hg (X i)).symm
