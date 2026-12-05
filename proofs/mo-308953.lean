import OMAStatements.S_mo_308953

namespace OMA.P_mo_308953

open OMA.S_mo_308953

theorem main :
    ∀ (X : Type) [TopologicalSpace X] (A : Set X),
      (∀ (x : X) (f : X → ℝ), Continuous f →
        (∀ y ∈ A ∩ connectedComponent x, f y = 0 ∨ f y = 1) →
        ∀ y ∈ A ∩ connectedComponent x, ∀ z ∈ A ∩ connectedComponent x, f y = f z) ↔
      (∀ (x : X) (U V : Set X), ZeroSet U → ZeroSet V → Disjoint U V →
        A ∩ connectedComponent x ⊆ U ∪ V →
        A ∩ connectedComponent x ⊆ U ∨ A ∩ connectedComponent x ⊆ V) := by
  intro X _ A
  constructor
  · rintro h x U V ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hdis hcov
    have sep (y : X) : u y ≠ 0 ∨ v y ≠ 0 := by
      have hd : u y = 0 → v y = 0 → False := fun ha hb => Set.disjoint_left.mp hdis ha hb
      tauto
    let f (y : X) := (u y)^2 / ((u y)^2 + (v y)^2)
    have hf : Continuous f := by
      apply (hu.pow 2).div ((hu.pow 2).add (hv.pow 2))
      intro y
      change (u y)^2 + (v y)^2 ≠ 0
      rcases sep y with hy | hy
      · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _))
      · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy))
    have left (y : X) (hy : u y = 0) : f y = 0 := by simp [f,hy]
    have right (y : X) (hy : v y = 0) : f y = 1 := by
      have hne := (sep y).resolve_right (not_not_intro hy)
      simp [f,hy,hne]
    have binary : ∀ y ∈ A ∩ connectedComponent x, f y = 0 ∨ f y = 1 := by
      intro y hy
      exact (hcov hy).elim (fun h => Or.inl (left y h)) (fun h => Or.inr (right y h))
    by_contra hn
    obtain ⟨hn1, hn2⟩ := not_or.mp hn
    obtain ⟨y, hy, hyu⟩ := Set.not_subset.mp hn1
    obtain ⟨z, hz, hzv⟩ := Set.not_subset.mp hn2
    have e := h x f hf binary y hy z hz
    rw [right y ((hcov hy).resolve_left hyu), left z ((hcov hz).resolve_right hzv)] at e
    norm_num at e
  · intro h x f hf h01 y hy z hz
    let U : Set X := {w | f w = 0}
    let V : Set X := {w | f w = 1}
    have hU : ZeroSet U := ⟨f, hf, rfl⟩
    have hV : ZeroSet V := by
      refine ⟨fun w => f w - 1, hf.sub continuous_const, ?_⟩
      ext w
      exact sub_eq_zero.symm
    have hd : Disjoint U V := by
      apply Set.disjoint_left.mpr
      intro w h0 h1
      change f w = 0 at h0
      change f w = 1 at h1
      linarith
    rcases h x U V hU hV hd (fun w hw => h01 w hw) with h0 | h1
    · exact (h0 hy : f y = 0).trans (h0 hz).symm
    · exact (h1 hy : f y = 1).trans (h1 hz).symm

end OMA.P_mo_308953

theorem OMA.solution : type_of% @OMA.S_mo_308953.main := OMA.P_mo_308953.main
