import FormalConjectures.GreensOpenProblems.«18»
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-! # BMZ corners in finite groups

Following Solymosi's proof of Theorem 2.1, each pair in `A` supplies a triangle `(x, y, x * y)`.
-/

open Finset SimpleGraph TripartiteFromTriangles

variable {G : Type*} [Group G]

private def seeds (A : Finset (G × G)) : Finset (G × G × G) :=
  A.map ⟨fun p ↦ (p.1, p.2, p.1 * p.2),
    fun _ _ h ↦ congrArg (fun t : G × G × G ↦ (t.1, t.2.1)) h⟩

private lemma mem_seeds {A : Finset (G × G)} {x y z : G} :
    (x, y, z) ∈ seeds A ↔ (x, y) ∈ A ∧ x * y = z := by
  simp [seeds, DFunLike.coe]

private instance (A : Finset (G × G)) : ExplicitDisjoint (seeds A) where
  inj₀ _ _ _ _ h k := mul_right_cancel ((mem_seeds.1 h).2.trans (mem_seeds.1 k).2.symm)
  inj₁ _ _ _ _ h k := mul_left_cancel ((mem_seeds.1 h).2.trans (mem_seeds.1 k).2.symm)
  inj₂ _ _ _ _ h k := (mem_seeds.1 h).2.symm.trans (mem_seeds.1 k).2

variable [Fintype G] [DecidableEq G]

private lemma triangle_count (A : Finset (G × G)) :
    ((graph (seeds A)).cliqueFinset 3).card = A.card + Green18.numBmzCorners A := by
  -- Include the identity step until all triangles have been counted.
  let C := univ.filter fun (x, y, g) ↦ (x, y) ∈ A ∧ (x * g, y) ∈ A ∧ (x, g * y) ∈ A
  let T : G × G × G → Finset (G ⊕ G ⊕ G) := fun (x, y, g) ↦ toTriangle (x, y, x * g * y)
  have hT (x y g : G) : T (x, y, g) ∈ (graph (seeds A)).cliqueFinset 3 ↔ (x, y, g) ∈ C := by
    simp [T, C, toTriangle_apply, is3Clique_triple_iff, mem_seeds]
    simp [mul_assoc, and_comm]
  have hcount : C.card = ((graph (seeds A)).cliqueFinset 3).card := by
    refine card_nbij T (fun _ h ↦ (hT ..).2 h) ?_ ?_
    · rintro ⟨x, y, g⟩ - ⟨x', y', g'⟩ - h
      have := toTriangle.injective h
      aesop
    · intro s hs
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_cliqueFinset_iff.1 hs)
      obtain ⟨x, y, z, heq, _⟩ := graph_triple huv huw hvw
      have h : T (x, y, x⁻¹ * z * y⁻¹) = {u, v, w} := by simpa [T, mul_assoc] using heq
      exact ⟨_, (hT ..).1 (h ▸ hs), h⟩
  rw [← hcount, ← card_filter_add_card_filter_not (fun p : G × G × G ↦ p.2.2 = 1)]
  congr 1
  · apply card_nbij' (fun t ↦ (t.1, t.2.1)) (fun p ↦ (p.1, p.2, 1)) <;>
      simp [C, Set.MapsTo, Set.LeftInvOn, Set.RightInvOn] <;> aesop
  · simp [C, Green18.numBmzCorners, filter_filter, and_comm]

private def parts (G : Type*) : G ⊕ G ⊕ G ≃ Fin 3 × G where
  toFun := Sum.elim (Prod.mk 0) (Sum.elim (Prod.mk 1) (Prod.mk 2))
  invFun := fun ⟨i, x⟩ ↦ ![Sum3.in₀ x, Sum3.in₁ x, Sum3.in₂ x] i
  left_inv := by rintro (x | x | x) <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl

private lemma removal {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {t : Finset (G × G × G)} {ε : ℝ} (h : (graph t).FarFromTriangleFree ε) :
    triangleRemovalBound ε * (3 * (Fintype.card G : ℝ)) ^ 3 ≤ ((graph t).cliqueFinset 3).card := by
  let e := parts G
  have hf : ((graph t).map e.toEmbedding).FarFromTriangleFree ε := by
    apply farFromTriangleFree_iff.2
    intro H _ hH hfree
    -- Pull the triangle-free subgraph back to the original vertex labels.
    have hsub : H.map e.symm.toEmbedding ≤ graph t := by
      simpa only [map_le_iff_le_comap, comap_symm] using hH
    have h' := h.le_card_sub_card hsub (cliqueFree_map_iff.mpr hfree)
    simpa only [← Fintype.card_congr e, edgeFinset_map, card_map] using h'
  simpa [Fintype.card_prod, cliqueFinset_map] using hf.le_card_cliqueFinset

theorem OMA.solution :
    type_of% @Green18.green_18.bmz_corners := by
  intro α hα
  let c := 27 * triangleRemovalBound (α / 9) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ⌈1 / c⌉₊, fun G _ _ _ A hm hA ↦ ?_⟩
  have htri := removal (farFromTriangleFree (t := seeds A) (ε := α / 9) (by simp [seeds]; linarith))
  rw [triangle_count, Nat.cast_add] at htri
  have hcard : (A.card : ℝ) ≤ Fintype.card G ^ 2 := by
    exact_mod_cast A.card_le_univ.trans_eq (by simp [sq])
  have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 (Nat.ceil_le.1 hm)) (sq_nonneg (Fintype.card G : ℝ))
  dsimp only [c] at *
  linarith
