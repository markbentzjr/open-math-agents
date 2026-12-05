import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1_H2_R2
import Mathlib

/-!
# Accidental Tripartite Flags from Disjoint Matchings via Triangle Removal (`R4.H2.R1.H2.R2.H1`)

Given a family of pairwise disjoint large matchings `M w ⊆ V × V` indexed by `w ∈ W ⊆ V`,
we form the tripartite graph `G` on `Fin 3 × V` where each matching edge `(a, b) ∈ M w`
contributes an edge-disjoint triangle `{(0, w), (1, a), (2, b)}`. By Mathlib's Triangle Removal
Lemma (`SimpleGraph.farFromTriangleFree_of_disjoint_triangles` and
`SimpleGraph.FarFromTriangleFree.le_card_cliqueFinset`), `G` contains `Ω(|V|^3)` triangles.
Discarding the at most `|V|^2` original matching triangles yields `Ω(|V|^3)` accidental flags.
-/

open scoped Classical

private lemma fin3_triple_perm {γ : Type*} [DecidableEq γ]
    (R : Fin 3 × γ → Fin 3 × γ → Prop)
    (hsym : ∀ a b, R a b → R b a)
    (hne : ∀ a b, R a b → a.1 ≠ b.1)
    {u v w : Fin 3 × γ} (huv : R u v) (huw : R u w) (hvw : R v w) :
    ∃ x0 x1 x2 : γ, ({u, v, w} : Finset (Fin 3 × γ)) = {(0, x0), (1, x1), (2, x2)} ∧
      R (0, x0) (1, x1) ∧ R (0, x0) (2, x2) ∧ R (1, x1) (2, x2) := by
  have h1 := hne u v huv
  have h2 := hne u w huw
  have h3 := hne v w hvw
  have heq : ∀ a b c : Fin 3 × γ,
      ({a, b, c} : Finset (Fin 3 × γ)) = {a, c, b} ∧
      ({a, b, c} : Finset (Fin 3 × γ)) = {b, a, c} ∧
      ({a, b, c} : Finset (Fin 3 × γ)) = {b, c, a} ∧
      ({a, b, c} : Finset (Fin 3 × γ)) = {c, a, b} ∧
      ({a, b, c} : Finset (Fin 3 × γ)) = {c, b, a} := by
    intro a b c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  rcases u with ⟨⟨i, hi⟩, xu⟩
  rcases v with ⟨⟨j, hj⟩, xv⟩
  rcases w with ⟨⟨k, hk⟩, xw⟩
  have h1' : i ≠ j := fun h => h1 (Fin.ext h)
  have h2' : i ≠ k := fun h => h2 (Fin.ext h)
  have h3' : j ≠ k := fun h => h3 (Fin.ext h)
  interval_cases i <;> interval_cases j <;> interval_cases k
  all_goals first
    | omega
    | exact ⟨xu, xv, xw, rfl, huv, huw, hvw⟩
    | exact ⟨xu, xw, xv, (heq _ _ _).1, huw, huv, hsym _ _ hvw⟩
    | exact ⟨xv, xu, xw, (heq _ _ _).2.1, hsym _ _ huv, hvw, huw⟩
    | exact ⟨xw, xu, xv, (heq _ _ _).2.2.2.1, hsym _ _ huw, hsym _ _ hvw, huv⟩
    | exact ⟨xv, xw, xu, (heq _ _ _).2.2.1, hvw, hsym _ _ huv, hsym _ _ huw⟩
    | exact ⟨xw, xv, xu, (heq _ _ _).2.2.2.2, hsym _ _ hvw, hsym _ _ huw, hsym _ _ huv⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R2.H1 := by
  intro c hc
  let ε : ℝ := c ^ 2 / 9
  have hε : 0 < ε := by positivity
  let B : ℝ := SimpleGraph.triangleRemovalBound ε
  have hB : 0 < B := SimpleGraph.triangleRemovalBound_pos hε
  let δ : ℝ := 27 / 2 * B
  have hδ : 0 < δ := by positivity
  let N : ℕ := Nat.ceil (1 / δ) + 1
  refine ⟨δ, hδ, N, ?_⟩
  intro α V W M hVN hWV hWcard hM hmatch hdis
  let β := Fin 3 × {x : α // x ∈ V}
  have hcardβ : Fintype.card β = 3 * V.card := by
    simp [β, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  let rel (u v : β) : Prop :=
    (u.1 = 0 ∧ v.1 = 1 ∧ u.2.1 ∈ W ∧ ∃ e ∈ M u.2.1, e.1 = v.2.1) ∨
    (u.1 = 0 ∧ v.1 = 2 ∧ u.2.1 ∈ W ∧ ∃ f ∈ M u.2.1, f.2 = v.2.1) ∨
    (u.1 = 1 ∧ v.1 = 2 ∧ ∃ z ∈ W, (u.2.1, v.2.1) ∈ M z)
  let G : SimpleGraph β :=
    { Adj := fun u v => rel u v ∨ rel v u
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨by
        intro u h
        rcases h with h | h <;>
          rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;>
          simp [h0] at h1⟩ }
  have hadj01 : ∀ (w a : {x : α // x ∈ V}),
      G.Adj (0, w) (1, a) ↔ w.1 ∈ W ∧ ∃ e ∈ M w.1, e.1 = a.1 := fun w a => by
    simp [G, rel]
  have hadj02 : ∀ (w b : {x : α // x ∈ V}),
      G.Adj (0, w) (2, b) ↔ w.1 ∈ W ∧ ∃ f ∈ M w.1, f.2 = b.1 := fun w b => by
    simp [G, rel]
  have hadj12 : ∀ (a b : {x : α // x ∈ V}),
      G.Adj (1, a) (2, b) ↔ ∃ z ∈ W, (a.1, b.1) ∈ M z := fun a b => by
    simp [G, rel]
  have hno_same : ∀ {u v : β}, G.Adj u v → u.1 ≠ v.1 := by
    intro u v h
    rcases h with h | h <;>
      rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;>
      simp [h0, h1]
  let S : Finset (α × (α × α)) := W.biUnion fun w => (M w).image fun e => (w, e)
  have hmemS : ∀ {p : α × (α × α)}, p ∈ S ↔ p.1 ∈ W ∧ p.2 ∈ M p.1 := by
    intro p
    simp only [S, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, e, he, hpe⟩
      cases hpe
      exact ⟨hw, he⟩
    · rintro ⟨hw, he⟩
      exact ⟨p.1, hw, p.2, he, rfl⟩
  let mkTri (p : α × (α × α)) : Finset β :=
    if h : p.1 ∈ V ∧ p.2.1 ∈ V ∧ p.2.2 ∈ V then
      {(0, ⟨p.1, h.1⟩), (1, ⟨p.2.1, h.2.1⟩), (2, ⟨p.2.2, h.2.2⟩)}
    else ∅
  have hS_inV : ∀ {p : α × (α × α)}, p ∈ S → p.1 ∈ V ∧ p.2.1 ∈ V ∧ p.2.2 ∈ V := by
    intro p hp
    obtain ⟨hw, he⟩ := hmemS.mp hp
    have hprod := Finset.mem_product.mp ((hM p.1 hw).1 he)
    exact ⟨hWV hw, hprod.1, hprod.2⟩
  have hmkTri_S : ∀ {p : α × (α × α)} (hp : p ∈ S),
      mkTri p = {(0, ⟨p.1, (hS_inV hp).1⟩), (1, ⟨p.2.1, (hS_inV hp).2.1⟩),
        (2, ⟨p.2.2, (hS_inV hp).2.2⟩)} := fun hp => dif_pos (hS_inV hp)
  have hmkTri_inj : ∀ {p q : α × (α × α)}, p ∈ S → q ∈ S → mkTri p = mkTri q → p = q := by
    intro p q hp hq heq
    rw [hmkTri_S hp, hmkTri_S hq] at heq
    have h0 : (0, ⟨p.1, (hS_inV hp).1⟩) ∈
        ({(0, ⟨q.1, (hS_inV hq).1⟩), (1, ⟨q.2.1, (hS_inV hq).2.1⟩),
          (2, ⟨q.2.2, (hS_inV hq).2.2⟩)} : Finset β) := heq ▸ by simp
    have h1 : (1, ⟨p.2.1, (hS_inV hp).2.1⟩) ∈
        ({(0, ⟨q.1, (hS_inV hq).1⟩), (1, ⟨q.2.1, (hS_inV hq).2.1⟩),
          (2, ⟨q.2.2, (hS_inV hq).2.2⟩)} : Finset β) := heq ▸ by simp
    have h2 : (2, ⟨p.2.2, (hS_inV hp).2.2⟩) ∈
        ({(0, ⟨q.1, (hS_inV hq).1⟩), (1, ⟨q.2.1, (hS_inV hq).2.1⟩),
          (2, ⟨q.2.2, (hS_inV hq).2.2⟩)} : Finset β) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Subtype.mk.injEq] at h0 h1 h2
    have hp1 : p.1 = q.1 := by
      rcases h0 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    have hp21 : p.2.1 = q.2.1 := by
      rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact h
      · exact absurd h (by decide)
    have hp22 : p.2.2 = q.2.2 := by
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
    exact Prod.ext hp1 (Prod.ext hp21 hp22)
  let tris : Finset (Finset β) := S.image mkTri
  have htris_sub : tris ⊆ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hw, he⟩ := hmemS.mp hp
    rw [hmkTri_S hp, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact ⟨(hadj01 _ _).mpr ⟨hw, p.2, he, rfl⟩,
      (hadj02 _ _).mpr ⟨hw, p.2, he, rfl⟩,
      (hadj12 _ _).mpr ⟨p.1, hw, he⟩⟩
  have htris_card : tris.card = S.card :=
    Finset.card_image_of_injOn fun p hp q hq heq => hmkTri_inj hp hq heq
  have hScard : S.card = ∑ w ∈ W, (M w).card := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro w _
      exact Finset.card_image_of_injective _ fun e f hef => (Prod.mk.inj hef).2
    · intro w1 _ w2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨e2, _, h2⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
  have htris_big : ε * (Fintype.card β ^ 2 : ℕ) ≤ (tris.card : ℝ) := by
    have hsum_ge : c ^ 2 * (V.card : ℝ) ^ 2 ≤ (S.card : ℝ) := by
      rw [hScard, Nat.cast_sum]
      calc
        c ^ 2 * (V.card : ℝ) ^ 2 = (c * (V.card : ℝ)) * (c * (V.card : ℝ)) := by ring
        _ ≤ (W.card : ℝ) * (c * (V.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hWcard (by positivity)
        _ = ∑ _w ∈ W, c * (V.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ W, ((M w).card : ℝ) := Finset.sum_le_sum fun w hw => (hM w hw).2
    rw [htris_card, hcardβ]
    push_cast
    dsimp [ε]
    linarith
  have htris_le : tris.card ≤ V.card ^ 2 := by
    have hMw_le : ∀ w ∈ W, (M w).card ≤ V.card := by
      intro w hw
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro e he
        exact (Finset.mem_product.mp ((hM w hw).1 he)).1
      · intro e he f hf hef
        exact hmatch w hw e he f hf (Or.inl hef)
    rw [htris_card, hScard]
    calc
      ∑ w ∈ W, (M w).card ≤ ∑ _w ∈ W, V.card := Finset.sum_le_sum hMw_le
      _ = W.card * V.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ V.card * V.card := Nat.mul_le_mul_right V.card (Finset.card_le_card hWV)
      _ = V.card ^ 2 := by ring
  have hpd : (tris : Set (Finset β)).Pairwise fun x y => (x ∩ y : Set β).Subsingleton := by
    intro t1 ht1 t2 ht2 hne u hu v hv
    by_contra huv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht1)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht2)
    have hpq : p ≠ q := fun h => hne (congrArg mkTri h)
    obtain ⟨hpW, hpM⟩ := hmemS.mp hp
    obtain ⟨hqW, hqM⟩ := hmemS.mp hq
    have hu1 : u ∈ mkTri p := Finset.mem_coe.mp hu.1
    have hu2 : u ∈ mkTri q := Finset.mem_coe.mp hu.2
    have hv1 : v ∈ mkTri p := Finset.mem_coe.mp hv.1
    have hv2 : v ∈ mkTri q := Finset.mem_coe.mp hv.2
    rw [hmkTri_S hp] at hu1 hv1
    rw [hmkTri_S hq] at hu2 hv2
    have hmatch_coord : ∀ x : β,
        x ∈ ({(0, ⟨p.1, (hS_inV hp).1⟩), (1, ⟨p.2.1, (hS_inV hp).2.1⟩),
          (2, ⟨p.2.2, (hS_inV hp).2.2⟩)} : Finset β) →
        x ∈ ({(0, ⟨q.1, (hS_inV hq).1⟩), (1, ⟨q.2.1, (hS_inV hq).2.1⟩),
          (2, ⟨q.2.2, (hS_inV hq).2.2⟩)} : Finset β) →
        (x.1 = 0 ∧ p.1 = q.1) ∨ (x.1 = 1 ∧ p.2.1 = q.2.1) ∨ (x.1 = 2 ∧ p.2.2 = q.2.2) := by
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        rcases hx2 with h | h | h
        · exact Subtype.mk.inj (Prod.mk.inj h).2
        · exact absurd (Prod.mk.inj h).1 (by decide)
        · exact absurd (Prod.mk.inj h).1 (by decide)
      · right; left; refine ⟨rfl, ?_⟩
        rcases hx2 with h | h | h
        · exact absurd (Prod.mk.inj h).1 (by decide)
        · exact Subtype.mk.inj (Prod.mk.inj h).2
        · exact absurd (Prod.mk.inj h).1 (by decide)
      · right; right; refine ⟨rfl, ?_⟩
        rcases hx2 with h | h | h
        · exact absurd (Prod.mk.inj h).1 (by decide)
        · exact absurd (Prod.mk.inj h).1 (by decide)
        · exact Subtype.mk.inj (Prod.mk.inj h).2
    have hux := hmatch_coord u hu1 hu2
    have hvx := hmatch_coord v hv1 hv2
    have huv1 : u.1 ≠ v.1 := by
      intro h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
      rcases hu1 with rfl | rfl | rfl <;> rcases hv1 with rfl | rfl | rfl <;>
        (dsimp at h1; first | exact huv rfl | exact absurd h1 (by decide))
    have hcontra : (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨
        (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) := by
      rcases hux with ⟨hu0, h1⟩ | ⟨hu0, h1⟩ | ⟨hu0, h1⟩ <;>
        rcases hvx with ⟨hv0, h2⟩ | ⟨hv0, h2⟩ | ⟨hv0, h2⟩ <;>
        first
        | exact absurd (hu0.trans hv0.symm) huv1
        | exact Or.inl ⟨h1, h2⟩
        | exact Or.inl ⟨h2, h1⟩
        | exact Or.inr (Or.inl ⟨h1, h2⟩)
        | exact Or.inr (Or.inl ⟨h2, h1⟩)
        | exact Or.inr (Or.inr ⟨h1, h2⟩)
        | exact Or.inr (Or.inr ⟨h2, h1⟩)
    rcases hcontra with ⟨h1, h21⟩ | ⟨h1, h22⟩ | ⟨h21, h22⟩
    · have hp2 : p.2 = q.2 := hmatch p.1 hpW p.2 hpM q.2 (h1 ▸ hqM) (Or.inl h21)
      exact hpq (Prod.ext h1 hp2)
    · have hp2 : p.2 = q.2 := hmatch p.1 hpW p.2 hpM q.2 (h1 ▸ hqM) (Or.inr h22)
      exact hpq (Prod.ext h1 hp2)
    · have hp2 : p.2 = q.2 := Prod.ext h21 h22
      have hp1 : p.1 = q.1 := by
        by_contra hne1
        exact Finset.disjoint_left.mp (hdis p.1 hpW q.1 hqW hne1) hpM (hp2 ▸ hqM)
      exact hpq (Prod.ext hp1 hp2)
  have hfar : G.FarFromTriangleFree ε :=
    SimpleGraph.farFromTriangleFree_of_disjoint_triangles tris htris_sub hpd htris_big
  have hcliq : B * (Fintype.card β : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) :=
    hfar.le_card_cliqueFinset
  let F : Finset (α × (α × α)) :=
    (W ×ˢ (V ×ˢ V)).filter fun p =>
      (∃ z ∈ W, z ≠ p.1 ∧ p.2 ∈ M z) ∧
      (∃ e ∈ M p.1, e.1 = p.2.1) ∧
      (∃ f ∈ M p.1, f.2 = p.2.2)
  have htri_decomp : ∀ t ∈ G.cliqueFinset 3,
      ∃ (x0 x1 x2 : {x : α // x ∈ V}),
        t = {(0, x0), (1, x1), (2, x2)} ∧
        G.Adj (0, x0) (1, x1) ∧ G.Adj (0, x0) (2, x2) ∧ G.Adj (1, x1) (2, x2) := by
    intro t ht
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp ht)
    exact fin3_triple_perm G.Adj (fun _ _ h => h.symm) (fun _ _ h => hno_same h) huv huw hvw
  have hacc_sub : G.cliqueFinset 3 \ tris ⊆ F.image mkTri := by
    intro t ht
    obtain ⟨htC, htT⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨x0, x1, x2, rfl, h01, h02, h12⟩ := htri_decomp t htC
    obtain ⟨hx0W, he⟩ := (hadj01 x0 x1).mp h01
    obtain ⟨_, hf⟩ := (hadj02 x0 x2).mp h02
    obtain ⟨z, hzW, hzM⟩ := (hadj12 x1 x2).mp h12
    have hzx0 : z ≠ x0.1 := by
      intro hzeq
      apply htT
      have hpS : (x0.1, (x1.1, x2.1)) ∈ S := hmemS.mpr ⟨hx0W, hzeq ▸ hzM⟩
      refine Finset.mem_image.mpr ⟨(x0.1, (x1.1, x2.1)), hpS, ?_⟩
      exact hmkTri_S hpS
    have hpF : (x0.1, (x1.1, x2.1)) ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx0W, Finset.mem_product.mpr ⟨x1.2, x2.2⟩⟩,
        ⟨z, hzW, hzx0, hzM⟩, he, hf⟩
    refine Finset.mem_image.mpr ⟨(x0.1, (x1.1, x2.1)), hpF, ?_⟩
    exact dif_pos ⟨x0.2, x1.2, x2.2⟩
  have hFcard : δ * (V.card : ℝ) ^ 3 ≤ (F.card : ℝ) := by
    have hdiff_le : (G.cliqueFinset 3).card - tris.card ≤ F.card := by
      rw [← Finset.card_sdiff_of_subset htris_sub]
      exact (Finset.card_le_card hacc_sub).trans Finset.card_image_le
    have hdiffR : ((G.cliqueFinset 3).card : ℝ) - (tris.card : ℝ) ≤ (F.card : ℝ) := by
      have hle := Finset.card_le_card htris_sub
      have hcast : (((G.cliqueFinset 3).card - tris.card : ℕ) : ℝ) ≤ (F.card : ℝ) := by
        exact_mod_cast hdiff_le
      rwa [Nat.cast_sub hle] at hcast
    have hcliq' : 2 * δ * (V.card : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
      rw [hcardβ] at hcliq
      push_cast at hcliq
      dsimp [δ]
      linarith
    have htris_leR : (tris.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by exact_mod_cast htris_le
    have hV_ge : 1 / δ ≤ (V.card : ℝ) := by
      have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / δ) : ℝ) ≤ (V.card : ℝ) := by
        have : Nat.ceil (1 / δ) ≤ V.card := by omega
        exact_mod_cast this
      exact h1.trans h2
    have hV_sq_le : (V.card : ℝ) ^ 2 ≤ δ * (V.card : ℝ) ^ 3 := by
      have h1 : 1 ≤ δ * (V.card : ℝ) := by
        have := (div_le_iff₀ hδ).mp hV_ge
        linarith
      nlinarith [sq_nonneg (V.card : ℝ)]
    linarith
  refine ⟨F, hFcard, ?_⟩
  intro p hp
  have h := Finset.mem_filter.mp hp
  exact ⟨(Finset.mem_product.mp h.1).1, h.2.1, h.2.2.1, h.2.2.2⟩
