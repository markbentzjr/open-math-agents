import FormalConjectures.ErdosProblems.«1111»

-- Problem: Erdős Problem 1111 — three three
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1111.lean:99 (declaration Erdos1111.erdos_1111.variants.three_three)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA

open SimpleGraph

/-- A segment of a walk, as a walk. -/
lemma seg {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), q.length = j - i := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨Walk.nil, by simp⟩
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · obtain ⟨q, hq⟩ := ih (by omega) (by omega)
      refine ⟨q.concat (p.adj_getVert_succ (by omega)), ?_⟩
      rw [Walk.length_concat, hq]; omega
    · obtain rfl : i = j + 1 := by omega
      exact ⟨Walk.nil, by simp⟩

/-- The colour of position `i` on a closed walk of length `k`. -/
def g (k i : ℕ) : ℕ := if i + 3 < k then i % 2 else i + 5 - k

lemma g_lt (k i : ℕ) (hi : i < k) : g k i < 5 := by
  unfold g; split_ifs <;> omega

lemma g_eq {k i j : ℕ} (hij : i < j) (hj : j < k) (h : g k i = g k j) :
    j + 3 < k ∧ (j - i) % 2 = 0 := by
  unfold g at h; split_ifs at h <;> omega

end OMA

open SimpleGraph in
theorem OMA.solution : type_of% @Erdos1111.erdos_1111.variants.three_three := by
  classical
  intro V _ G hG hT
  have h2 : ¬ G.Colorable 2 := fun h => absurd (hG.trans h.chromaticNumber_le) (by decide)
  have hex : ∃ k, ∃ u, ∃ w : G.Walk u u, w.length = k ∧ Odd k := by
    simpa [two_colorable_iff_forall_loop_even] using h2
  obtain ⟨x, p, hpk, hodd⟩ := Nat.find_spec hex
  have hmin : ∀ u (w : G.Walk u u), Odd w.length → Nat.find hex ≤ w.length :=
    fun u w hw => Nat.find_min' hex ⟨u, w, rfl, hw⟩
  generalize Nat.find hex = k at hpk hodd hmin
  have hk0 : 0 < k := hodd.pos
  have hc : ∀ n, ∃ i < k, p.getVert n = p.getVert i := fun n =>
    if h : n < k then ⟨n, h, rfl⟩ else
      ⟨0, hk0, by rw [Walk.getVert_of_length_le p (by omega), Walk.getVert_zero]⟩
  set N : Set V := {v | ∃ i < k, G.Adj v (p.getVert i)}
  have hAN : Set.range p.getVert ⊆ N := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨i, hi, e⟩ := hc n
    obtain ⟨j, hj, e'⟩ := hc (i + 1)
    exact ⟨j, hj, e ▸ e' ▸ p.adj_getVert_succ (by omega)⟩
  refine ⟨Set.range p.getVert, Nᶜ, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun v hv hv' => hv' (hAN hv)
  · rintro _ ⟨n, rfl⟩ b hb hab
    obtain ⟨i, hi, e⟩ := hc n
    exact hb ⟨i, hi, e ▸ hab.symm⟩
  · exact (p.induce _ fun v hv => by
      obtain ⟨n, hn, -⟩ := p.mem_support_iff_exists_getVert.1 hv
      exact ⟨n, hn⟩).three_le_chromaticNumber_of_odd_loop
      (by rw [← Walk.length_map (Embedding.induce (Set.range p.getVert)).toHom, Walk.map_induce]
          exact hpk ▸ hodd)
  · by_contra hcon
    obtain ⟨C2⟩ : (G.induce Nᶜ).Colorable 2 := by
      rw [← chromaticNumber_le_iff_colorable]
      exact Order.le_of_lt_add_one (not_le.mp hcon)
    have hkey : ∀ i j u w, i < j → j < k → G.Adj u (p.getVert i) → G.Adj w (p.getVert j) →
        G.Adj u w → OMA.g k i ≠ OMA.g k j := by
      intro i j u w hij hj hu hw huw heq
      obtain ⟨h1, h2⟩ := OMA.g_eq hij hj heq
      obtain ⟨q, hq⟩ := OMA.seg p i j hij.le (by omega)
      have := hmin _ (Walk.cons hu.symm (Walk.cons huw (Walk.cons hw q.reverse))) (by
        simp only [Walk.length_cons, Walk.length_reverse, hq]
        rw [Nat.odd_iff]; omega)
      simp only [Walk.length_cons, Walk.length_reverse, hq] at this
      omega
    have hgl : ∀ v (h : v ∈ N), OMA.g k (Classical.choose h) < 5 := fun v h =>
      OMA.g_lt k _ (Classical.choose_spec h).1
    have hG7 : G.Colorable 7 := by
      rw [colorable_iff_exists_bdd_nat_coloring]
      refine ⟨Coloring.mk (fun v => if h : v ∈ N then OMA.g k (Classical.choose h)
        else 5 + (C2 ⟨v, h⟩ : ℕ)) ?_, fun v => ?_⟩
      · intro v w hvw
        by_cases hv : v ∈ N <;> by_cases hw : w ∈ N
        · simp only [dif_pos hv, dif_pos hw]
          obtain ⟨hi, hvi⟩ := Classical.choose_spec hv
          obtain ⟨hj, hwj⟩ := Classical.choose_spec hw
          rcases Nat.lt_trichotomy (Classical.choose hv) (Classical.choose hw) with h | h | h
          · exact hkey _ _ v w h hj hvi hwj hvw
          · intro _
            rw [← h] at hwj
            exact hT _ (is3Clique_triple_iff.mpr ⟨hvw, hvi, hwj⟩)
          · exact (hkey _ _ w v h hi hwj hvi hvw.symm).symm
        · simp only [dif_pos hv, dif_neg hw]
          have := hgl v hv
          omega
        · simp only [dif_neg hv, dif_pos hw]
          have := hgl w hw
          omega
        · simp only [dif_neg hv, dif_neg hw]
          intro h
          exact C2.valid (by simpa using hvw : (G.induce Nᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩) (Fin.ext (by omega))
      · show (if h : v ∈ N then OMA.g k (Classical.choose h) else 5 + (C2 ⟨v, h⟩ : ℕ)) < 7
        split_ifs with h
        · have := hgl v h
          omega
        · omega
    exact absurd (hG.trans hG7.chromaticNumber_le) (by decide)
