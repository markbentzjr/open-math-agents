import OMAStatements.S_arxiv_2402_16974

private theorem exists_sub_of_mem_span {V : Type} [AddCommGroup V] [Module ℝ V]
    (F : ConvexCone ℝ V) (hF : (F : Set V).Nonempty) {x : V}
    (hx : x ∈ Submodule.span ℝ (F : Set V)) :
    ∃ u ∈ F, ∃ v ∈ F, x = u - v := by
  obtain ⟨w, hw⟩ := hF
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact ⟨x + w, F.add_mem hx hw, w, hw, (add_sub_cancel_right x w).symm⟩
  | zero => exact ⟨w, hw, w, hw, (sub_self w).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨s, hs, t, ht, rfl⟩ := hy
    exact ⟨u + s, F.add_mem hu hs, v + t, F.add_mem hv ht, by abel⟩
  | smul r x _ hx =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rcases lt_trichotomy r 0 with hn | rfl | hp
    · refine ⟨(-r) • v, F.smul_mem (neg_pos.mpr hn) hv,
        (-r) • u, F.smul_mem (neg_pos.mpr hn) hu, ?_⟩
      rw [neg_smul, neg_smul, neg_sub_neg, smul_sub]
    · exact ⟨w, hw, w, hw, by simp⟩
    · exact ⟨r • u, F.smul_mem hp hu, r • v, F.smul_mem hp hv, smul_sub r u v⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_16974.main := by
  intro V _ _ _ C F _ hF hFC hext
  let W := Submodule.span ℝ (F : Set V)
  have hspan (z : V) (hz : z ∈ C) (hw : z ∈ W) : z ∈ F := by
    obtain ⟨u, hu, v, hv, rfl⟩ := exists_sub_of_mem_span F hF hw
    exact (hext (u - v) hz v (hFC hv) (by simpa using hu)).1
  intro z hz hne hnz
  obtain ⟨x, hx, hxz⟩ := ConvexCone.mem_map.mp hz
  obtain ⟨y, hy, hyz⟩ := ConvexCone.mem_map.mp hnz
  have hsum : x + y ∈ W := by
    have hzero : W.mkQ (x + y) = 0 := by rw [map_add, hxz, hyz, add_neg_cancel]
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hzero
  have hxy := hspan (x + y) (C.add_mem hx hy) hsum
  have hxF := (hext x hx y hy hxy).1
  have hxW : x ∈ W := Submodule.subset_span hxF
  have hx0 : W.mkQ x = 0 := by simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hxW
  exact hne (hxz.symm.trans hx0)
