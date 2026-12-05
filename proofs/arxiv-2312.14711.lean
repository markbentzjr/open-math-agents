import OMAStatements.S_arxiv_2312_14711

namespace OMA.P_arxiv_2312_14711
open OMA.S_arxiv_2312_14711

universe u

private theorem inclusion {X A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (a : X → A →L[ℝ] ℝ) (b : X → B →L[ℝ] ℝ) (hb : Function.Injective (values b))
    (h : Set.range (values a) ⊆ Set.range (values b)) :
    ∃ T : A →L[ℝ] B, ∀ v, values b (T v) = values a v := by
  classical
  have lift (v : A) : ∃ w, values b w = values a v := h ⟨v,rfl⟩
  choose t ht using lift
  have ev (v : A) (x : X) : b x (t v) = a x v := congrFun (ht v) x
  let L : A →ₗ[ℝ] B :=
    { toFun := t
      map_add' := fun x y => hb (by funext j; simp [values,ev])
      map_smul' := fun c x => hb (by funext j; simp [values,ev]) }
  refine ⟨⟨L,L.continuous_of_seq_closed_graph ?_⟩,ht⟩
  intro s x y hs hLs
  apply hb
  funext j
  have h1 := ((b j).continuous.tendsto y).comp hLs
  have h2 := ((a j).continuous.tendsto x).comp hs
  change Filter.Tendsto (fun n => b j (t (s n))) _ _ at h1
  simp only [ev] at h1
  exact (tendsto_nhds_unique h1 h2).trans (ev x j).symm

theorem main :
    ∀ (X E F : Type u) [Nonempty X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (e : X → E →L[ℝ] ℝ) (f : X → F →L[ℝ] ℝ) (i : E →L[ℝ] F),
      Function.Injective (values e) → Function.Injective (values f) →
      (∀ a, values f (i a) = values e a) →
      ((∃ (G : Hilb.{u}) (U : E →L[ℝ] G.carrier) (V : G.carrier →L[ℝ] F), V.comp U = i) ↔
       ∃ (H : Hilb.{u}) (h : X → H.carrier →L[ℝ] ℝ), Function.Injective (values h) ∧
         Set.range (values e) ⊆ Set.range (values h) ∧ Set.range (values h) ⊆ Set.range (values f) ∧
         ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖h x‖ ≤ C * ‖f x‖) := by
  intro X E F _ _ _ _ _ _ _ e f i he hf hi
  constructor
  · rintro ⟨G,U,V,hVU⟩
    let K := V.ker
    letI : CompleteSpace K := V.isClosed_ker.completeSpace_coe
    let M := Kᗮ
    letI : CompleteSpace M := K.isClosed_orthogonal.completeSpace_coe
    let H : OMA.S_arxiv_2312_14711.Hilb.{u} := {carrier := M}
    let W : M →L[ℝ] F := V.comp M.subtypeL
    let h (x : X) := (f x).comp W
    have eqW (v : M) : values h v = values f (W v) := rfl
    have hvw : Function.Injective W := by
      intro x y hxy
      apply Subtype.ext
      apply sub_eq_zero.mp
      have hk : x.val - y.val ∈ K := by change V (x.val-y.val) = 0; rw [map_sub]; exact sub_eq_zero.mpr hxy
      have hm : x.val - y.val ∈ M := M.sub_mem x.2 y.2
      exact (Submodule.disjoint_def.mp K.orthogonal_disjoint) _ hk hm
    refine ⟨H,h,fun x y hx => hvw (hf hx),?_,?_,‖W‖,(show 0 ≤ ‖W‖ from norm_nonneg W),?_⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨M.orthogonalProjectionOnto (U v),?_⟩
      rw [eqW,← hi]
      congr 1
      have hker := M.sub_starProjection_mem_orthogonal (U v)
      change _ ∈ Kᗮᗮ at hker
      rw [K.orthogonal_orthogonal] at hker
      change V (U v - M.starProjection (U v)) = 0 at hker
      rw [map_sub, sub_eq_zero] at hker
      exact hker.symm.trans (DFunLike.congr_fun hVU v)
    · rintro _ ⟨v,rfl⟩
      exact ⟨W v,rfl⟩
    · intro x
      simpa [mul_comm] using (f x).opNorm_comp_le W
  · rintro ⟨H,h,hh,eh,hf',_⟩
    obtain ⟨U,hU⟩ := inclusion e h hh eh
    obtain ⟨V,hV⟩ := inclusion h f hf hf'
    refine ⟨H,U,V,?_⟩
    ext v
    apply hf
    exact (hV (U v)).trans ((hU v).trans (hi v).symm)

end OMA.P_arxiv_2312_14711

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14711.main := OMA.P_arxiv_2312_14711.main
