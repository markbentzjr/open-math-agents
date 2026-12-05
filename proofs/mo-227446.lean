import OMAStatements.S_mo_227446

open OMA.S_mo_227446 SimpleGraph

private noncomputable def enc (x : ℝ) : ℝ := if x = 0 then 0 else Real.exp x

private lemma enc_inj : Function.Injective enc := by
  intro x y h
  by_cases hx : x = 0
  · subst x
    by_contra hn
    have : Real.exp y = 0 := by simpa [enc, Ne.symm hn] using h.symm
    exact Real.exp_ne_zero _ this
  · by_cases hy : y = 0
    · subst y
      have : Real.exp x = 0 := by simpa [enc, hx] using h
      exact (Real.exp_ne_zero _ this).elim
    · exact Real.exp_injective (by simpa [enc, hx, hy] using h)


private lemma enc_nonneg (x : ℝ) : 0 ≤ enc x := by
  unfold enc
  split <;> positivity

private lemma enc_zero (x : ℝ) : enc x = 0 ↔ x = 0 := by
  simp [enc, Real.exp_ne_zero]

theorem OMA.solution : type_of% @OMA.S_mo_227446.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro V W G H f
    have one : (∀ u v, G.Reachable u v → H.Reachable (f u) (f v)) ↔
        ∃ g, onComponents G H f g := by
      constructor
      · intro h
        exact ⟨ConnectedComponent.lift (fun u => H.connectedComponentMk (f u))
          (fun u v p _ => ConnectedComponent.sound (h u v p.reachable)), fun _ => rfl⟩
      · rintro ⟨g, hg⟩ u v h
        apply ConnectedComponent.exact
        rw [← hg u, ← hg v, ConnectedComponent.sound h]
    refine ⟨one, ?_⟩
    constructor
    · intro h
      obtain ⟨g,hg⟩ := one.mp fun u v => (h u v).mp
      refine ⟨g,hg,fun a b => ConnectedComponent.ind₂ (G := G) ?_ a b⟩
      intro u v huv
      rw [hg u, hg v] at huv
      exact ConnectedComponent.sound ((h u v).mpr (ConnectedComponent.exact huv))
    · rintro ⟨g,hg,hinj⟩ u v
      refine ⟨one.mpr ⟨g,hg⟩ u v, fun h => ConnectedComponent.exact (hinj ?_)⟩
      rw [hg u, hg v]
      exact ConnectedComponent.sound h
  · intro n
    refine ⟨fun v i => enc (v i), fun a b h => funext fun i => enc_inj (congrFun h i), ?_⟩
    intro u v
    simp only [dotProduct]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (enc_nonneg _) (enc_nonneg _)),
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    simp [enc_zero, or_comm]
  · intro n
    constructor
    · rintro ⟨T,h⟩
      let a : Fin n → ℝ := fun _ => 1
      let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        ((dotProductBilin ℝ ℝ (T a))).comp T
      have hi : Function.Injective L := by
        apply (injective_iff_map_eq_zero L).2
        intro v hv
        change dotProduct (T a) (T v) = 0 at hv
        have hs := (h v a).mp hv
        have hv0 : ∑ i, |v i| = 0 := by simpa [a] using hs
        ext i
        exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => abs_nonneg (v j))).mp hv0 i
          (Finset.mem_univ i))
      simpa using LinearMap.finrank_le_finrank_of_injective hi
    · intro hn
      refine ⟨LinearMap.id, ?_⟩
      interval_cases n
      · intro u v
        simp [dotProduct]
      · intro u v
        simp [dotProduct, mul_eq_zero, or_comm]
