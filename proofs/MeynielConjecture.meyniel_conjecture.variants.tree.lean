import FormalConjectures.Wikipedia.MeynielConjecture
open SimpleGraph

theorem OMA.solution : type_of% @MeynielConjecture.meyniel_conjecture.variants.tree := by
  classical
  intro V _ instN G hc ha
  obtain ⟨c0⟩ := instN
  have plen : ∀ {u v : V} (p : G.Walk u v), p.IsPath → p.length = G.dist u v := fun p hp => by
    obtain ⟨q, hq, hql⟩ := hc.exists_path_of_dist _ _
    have h' : p = q := congrArg Subtype.val ((ha.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)
    rw [h', hql]
  have dadj : ∀ (x : V) {y z : V}, G.Adj y z → G.dist x z = G.dist x y + 1 ∨ G.dist x y = G.dist x z + 1 := fun x {y z} h => by
    obtain ⟨p, hp, hpl⟩ := hc.exists_path_of_dist x y
    by_cases hz : z ∈ p.support
    · right
      have := plen _ (hp.takeUntil hz); have := plen _ (hp.dropUntil hz)
      have h3 := congrArg Walk.length (p.take_spec hz); rw [Walk.length_append] at h3
      have : G.dist z y = 1 := dist_eq_one_iff_adj.mpr h.symm; omega
    · left; have := plen _ (hp.concat hz h); rw [Walk.length_concat] at this; omega
  have step : ∀ {c r : V}, c ≠ r → ∃ c', G.Adj c c' ∧ G.dist c' r + 1 = G.dist c r := fun {c r} hne => by
    obtain ⟨p, hpl⟩ := hc.exists_walk_length_eq_dist c r
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ c' _ h q =>
      rw [Walk.length_cons] at hpl
      have := dist_le q; have := hc.dist_triangle (u := c) (v := c') (w := r)
      have : G.dist c c' = 1 := dist_eq_one_iff_adj.mpr h
      exact ⟨c', h, by omega⟩
  have puniq : ∀ (x : V) {y1 y2 z : V}, G.Adj y1 z → G.Adj y2 z →
      G.dist x y1 + 1 = G.dist x z → G.dist x y2 + 1 = G.dist x z → y1 = y2 := fun x {y1 y2 z} h1 h2 d1 d2 => by
    obtain ⟨p1, hp1⟩ := hc.exists_walk_length_eq_dist x y1
    obtain ⟨p2, hp2⟩ := hc.exists_walk_length_eq_dist x y2
    have e1 := Walk.isPath_of_length_eq_dist (p1.concat h1) (by rw [Walk.length_concat]; omega)
    have e2 := Walk.isPath_of_length_eq_dist (p2.concat h2) (by rw [Walk.length_concat]; omega)
    exact (Walk.concat_inj (congrArg Subtype.val ((ha.subsingleton_path x z).elim ⟨_, e1⟩ ⟨_, e2⟩))).1
  let B := Finset.univ.sup fun x => G.dist c0 x
  have hwins : ∀ n c r, G.dist c0 r = G.dist c0 c + G.dist c r → B ≤ n + G.dist c0 c →
      MeynielConjecture.CopsCatchWithin G 1 n (fun _ => c) r := by
    intro n; induction n with
    | zero => intro c r hI hn; have : G.dist c0 r ≤ B := Finset.le_sup (Finset.mem_univ r)
              exact ⟨0, hc.dist_eq_zero_iff.mp (show G.dist c r = 0 by omega)⟩
    | succ n ih =>
      intro c r hI hn
      by_cases hcr : c = r; · exact .inl ⟨0, hcr⟩
      obtain ⟨c', hadj, hd⟩ := step hcr
      have := hc.dist_triangle (u := c0) (v := c') (w := r)
      have := hc.dist_triangle (u := c0) (v := c) (w := c')
      have : G.dist c c' = 1 := dist_eq_one_iff_adj.mpr hadj
      have hI' : G.dist c0 r = G.dist c0 c' + G.dist c' r := by omega
      refine .inr ⟨fun _ => c', fun _ => .inr hadj, ?_⟩
      by_cases hc'r : c' = r; · exact .inl ⟨0, hc'r⟩
      refine .inr fun r' hs => ih c' r' ?_ (by omega)
      rcases hs with rfl | hrr; · exact hI'
      have := hc.dist_triangle (u := c0) (v := c') (w := r')
      rcases dadj c0 hrr with a | a <;> rcases dadj c' hrr with b | b
      · omega
      · omega
      · exfalso
        obtain ⟨s, hs', hsd⟩ := step (Ne.symm hc'r)
        have := dist_comm (G := G) (u := s) (v := c'); have := dist_comm (G := G) (u := r) (v := c')
        have := hc.dist_triangle (u := c0) (v := c') (w := s)
        rcases dadj c0 hs' with e | e; · omega
        have := puniq c0 hs'.symm hrr.symm (by omega) (by omega); subst this; omega
      · omega
  haveI : Nonempty V := ⟨c0⟩
  exact le_antisymm (Nat.sInf_le ⟨fun _ => c0, fun r => ⟨B, hwins B c0 r (by simp) (Nat.le_add_right _ _)⟩⟩)
    (MeynielConjecture.one_le_copNumber G)
