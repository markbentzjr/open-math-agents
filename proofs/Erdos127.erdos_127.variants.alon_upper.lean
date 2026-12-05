import FormalConjectures.ErdosProblems.«127»

open SimpleGraph

private lemma ncard_sum {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr edgeSetSumEquiv, Nat.card_sum]

private lemma key {n : ℕ} {W : Type} [Finite W] {G : SimpleGraph W} {H : SimpleGraph (Fin n ⊕ W)}
    (hH : H ≤ ⊤ ⊕g G) (hb : H.IsBipartite) :
    ∃ H' ≤ G, H'.IsBipartite ∧ 4 * H.edgeSet.ncard ≤ n ^ 2 + 4 * H'.edgeSet.ncard := by
  refine ⟨H.comap Sum.inr, fun _ _ h => by simpa [sum_adj] using hH h,
    Colorable.of_hom (Hom.comap _ _) hb, ?_⟩
  have h := IsBipartite.four_mul_encard_edgeSet_le (Colorable.of_hom (Hom.comap Sum.inl H) hb)
  have : H.edgeSet.ncard ≤ (H.comap Sum.inl ⊕g H.comap Sum.inr).edgeSet.ncard :=
    Set.ncard_le_ncard (edgeSet_mono fun x y _ => by
      have := hH ‹_›; cases x <;> cases y <;> simp_all [sum_adj])
  rw [ncard_sum] at this
  simp at h; rw [← (Set.toFinite _).cast_ncard_eq] at h; norm_cast at h; omega

theorem OMA.solution : type_of% @Erdos127.erdos_127.variants.alon_upper := by
  classical
  refine ⟨2, fun m => ?_⟩
  have htop (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  have hcb (r : ℕ) : (completeBipartiteGraph (Fin 1) (Fin r)).edgeSet.ncard = r := by
    simp [Set.ncard, encard_edgeSet_completeBipartiteGraph]
  have hc (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
    induction n <;> simp_all [Nat.choose_succ_succ']; linarith
  have hdec (r : ℕ) : ∃ s, s.choose 2 ≤ r ∧ r < s.choose 2 + s := by
    induction r with
    | zero => exact ⟨1, by simp⟩
    | succ r ih =>
      obtain ⟨s, h1, h2⟩ := ih
      exact if h : r + 1 < s.choose 2 + s then ⟨s, by omega, h⟩
        else ⟨s + 1, by simp [Nat.choose_succ_succ']; omega⟩
  obtain ⟨n, hn1, hn2⟩ := hdec m
  obtain ⟨s, hs1, hs2⟩ := hdec (m - n.choose 2)
  have := hc n
  have := hc s
  have hk : Erdos127.f m + 1 ≤ s := Nat.add_one_le_of_lt <| Nat.lt_of_le_sub_one (by omega) <|
    csSup_le' fun k hk => by
    obtain ⟨H, hHG, hHb, hHk⟩ := hk _ ((⊤ : SimpleGraph (Fin n)) ⊕g ((⊤ : SimpleGraph (Fin s)) ⊕g
      completeBipartiteGraph (Fin 1) (Fin (m - n.choose 2 - s.choose 2))))
      (by simp only [ncard_sum, htop, hcb]; omega)
    obtain ⟨H1, h1, h2, h3⟩ := key hHG hHb
    obtain ⟨H2, h4, -, h5⟩ := key h1 h2
    have := (Set.ncard_le_ncard (edgeSet_mono h4)).trans (hcb _).le
    have : (n.choose 2 : ℝ) ≤ m := by exact_mod_cast hn1
    rw [Nat.cast_choose_two] at this
    have := Real.le_sqrt_of_sq_le (show (2 * n - 1 : ℝ) ^ 2 ≤ 8 * m + 1 by nlinarith)
    have : 4 * m + 2 * n + 8 * k ≤ 8 * H.edgeSet.ncard + 2 := by
      exact_mod_cast (show (4 * m + 2 * n + 8 * k : ℝ) ≤ 8 * H.edgeSet.ncard + 2 by linarith)
    omega
  have h1 : Erdos127.f m ^ 2 + 2 ≤ 2 * n := by nlinarith [show s.choose 2 + 1 ≤ n by omega]
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact_mod_cast (show Erdos127.f m ^ 4 ≤ 16 * m by nlinarith [Nat.mul_le_mul h1 h1])
