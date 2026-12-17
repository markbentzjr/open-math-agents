import OMAStatements.S_mo_503252

namespace Mathoverflow503252

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-! ## Public definitions -/

/-- Standard Euclidean inner product on `Fin n -> R`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, x k * y k

/-- Random halfspace polyhedron `P(X) = {x in R^n : x . X_i <= 1 for all i < N}`. -/
def halfspacePolytope {n N : ℕ} (X : Fin N → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin N, dot x (X i) ≤ 1}

/-- Intrinsic 0-dimensional face (extreme point / vertex) of a polyhedron `P`. -/
def IsPolytopeVertex {n : ℕ} (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) : Prop :=
  v ∈ P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 →
    t • x + (1 - t) • y = v → x = v ∧ y = v

/-- Intrinsic 1-dimensional face edge of a polyhedron `P`: distinct vertices `u, v` whose
closed segment `[u, v]` is an extreme subset of `P`. -/
def IsPolytopeEdge {n : ℕ} (P : Set (Fin n → ℝ)) (u v : Fin n → ℝ) : Prop :=
  IsPolytopeVertex P u ∧ IsPolytopeVertex P v ∧ u ≠ v ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 →
      t • x + (1 - t) • y ∈ segment ℝ u v → x ∈ segment ℝ u v ∧ y ∈ segment ℝ u v

/-- The vertex set `V(P)` of a polyhedron `P`. -/
def polytopeVertices {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {v | IsPolytopeVertex P v}

/-- The intrinsic 1-skeleton simple graph `G(P)` on `polytopeVertices P`. -/
def polytopeSkeleton {n : ℕ} (P : Set (Fin n → ℝ)) : SimpleGraph (polytopeVertices P) where
  Adj u v := IsPolytopeEdge P u.1 v.1
  symm := ⟨fun u v h =>
    ⟨h.2.1, h.1, h.2.2.1.symm, fun x hx y hy t ht0 ht1 hm =>
      ⟨segment_symm ℝ u.1 v.1 ▸ (h.2.2.2 x hx y hy t ht0 ht1 (segment_symm ℝ v.1 u.1 ▸ hm)).1,
       segment_symm ℝ u.1 v.1 ▸ (h.2.2.2 x hx y hy t ht0 ht1 (segment_symm ℝ v.1 u.1 ▸ hm)).2⟩⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- Outer vertex boundary `{w in V \ S : exists u in S, G.Adj u w}` of `S` in a finite graph. -/
noncomputable def vertexBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset V :=
  (Set.toFinite {w : V | w ∉ S ∧ ∃ u ∈ S, G.Adj u w}).toFinset

/-- Open neighborhood `N(S) = {w in V : exists u in S, G.Adj u w}` of `S` in a finite graph. -/
noncomputable def openNeighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset V :=
  (Set.toFinite {w : V | ∃ u ∈ S, G.Adj u w}).toFinset

/-- Directed crossing edge boundary `{(u, w) in S x (V \ S) : G.Adj u w}` of `S`. -/
noncomputable def edgeBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset (V × V) :=
  (Set.toFinite {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2}).toFinset

/-- Outer-boundary `(eps, c)`-vertex expansion: every nonempty `S` with `|S| <= eps |V|` has
`|vertexBoundary G S| >= c |S|`. -/
def IsVertexExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (ε c : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
    c * (S.card : ℝ) ≤ ((vertexBoundary G S).card : ℝ)

/-- Open-neighborhood `(eps, d)`-vertex expansion (`|N(S)| >= d |S|` for nonempty
`|S| <= eps |V|`, as formulated by Andrades and Brayden on MathOverflow 503252). -/
def IsOpenNbhdExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (ε d : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
    d * (S.card : ℝ) ≤ ((openNeighborhood G S).card : ℝ)

/-- Small-set `(eps, c)`-edge expansion (for `eps = 1/2`, Cheeger constant `h_E(G) >= c`). -/
def IsEdgeExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (ε c : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
    c * (S.card : ℝ) ≤ ((edgeBoundary G S).card : ℝ)

/-- A finite graph `G` is `d`-regular: every vertex has exactly `d` neighbors. -/
def IsRegularGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ u : V, (Set.toFinite {w : V | G.Adj u w}).toFinset.card = d

/-- Predicate asserting that `P` has a finite vertex set with `eps |V(P)| >= 1` and its
1-skeleton `G(P)` is an `(eps, c)`-vertex expander. -/
def IsPolytopeVertexExpander {n : ℕ} (P : Set (Fin n → ℝ)) (ε c : ℝ) : Prop :=
  ∃ hfin : (polytopeVertices P).Finite,
    (1 : ℝ) ≤ ε * (@Fintype.card (polytopeVertices P) hfin.fintype : ℝ) ∧
      @IsVertexExpander (polytopeVertices P) hfin.fintype (polytopeSkeleton P) ε c

/-- Predicate asserting that `P` has a finite vertex set with `eps |V(P)| >= 1` and its
1-skeleton `G(P)` is an `(eps, d)`-open-neighborhood expander. -/
def IsPolytopeOpenNbhdExpander {n : ℕ} (P : Set (Fin n → ℝ)) (ε d : ℝ) : Prop :=
  ∃ hfin : (polytopeVertices P).Finite,
    (1 : ℝ) ≤ ε * (@Fintype.card (polytopeVertices P) hfin.fintype : ℝ) ∧
      @IsOpenNbhdExpander (polytopeVertices P) hfin.fintype (polytopeSkeleton P) ε d

/-- Predicate asserting that `P` has a finite vertex set with `eps |V(P)| >= 1` and its
1-skeleton `G(P)` is an `(eps, c)`-edge expander. -/
def IsPolytopeEdgeExpander {n : ℕ} (P : Set (Fin n → ℝ)) (ε c : ℝ) : Prop :=
  ∃ hfin : (polytopeVertices P).Finite,
    (1 : ℝ) ≤ ε * (@Fintype.card (polytopeVertices P) hfin.fintype : ℝ) ∧
      @IsEdgeExpander (polytopeVertices P) hfin.fintype (polytopeSkeleton P) ε c

/-- Product measure of `N` i.i.d. standard Gaussian vectors `N(0, I_n)` on `Fin N -> Fin n -> R`. -/
noncomputable def gaussianHalfspaceMeasure (n N : ℕ) : Measure (Fin N → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin n => gaussianReal 0 1))

/-- Standard normal cumulative distribution function `Phi(h) = P(Z <= h)` for `Z ~ N(0, 1)`. -/
noncomputable def stdNormalCDF (h : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Iic h)

/-- Number of vertices `|V(P(X))|` of `halfspacePolytope X` (as `Nat.card`). -/
noncomputable def vertexCount {n N : ℕ} (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card (polytopeVertices (halfspacePolytope X))

section Helpers

open Real
open Set (Ioi Ioc Iic Ici Ioo Icc mem_Ioi mem_Ioc mem_Iic mem_Ici mem_Ioo mem_Icc range
  mem_range mem_preimage mem_iUnion mem_iInter mem_singleton_iff toFinite mem_toFinset
  Ioc_disjoint_Ioi_same Ioc_disjoint_Ioc_of_le Iic_disjoint_Ioc Ioc_union_Ioi_eq_Ioi
  Ioc_union_Ioc_eq_Ioc Iic_union_Ioc_eq_Iic Ioc_subset_Ioi_self eq_univ_of_forall)
open Finset (sum_congr sum_le_sum card_le_card card_pos mem_insert mem_erase
  mem_singleton mem_filter mem_powersetCard sum_range_succ sum_range_zero sum_sub_distrib
  sum_add_distrib mul_sum sum_mul smul_sum card_insert_of_notMem card_erase_of_mem card_fin
  card_singleton subset_inter inter_subset_left inter_subset_right single_le_sum prod_const
  sum_const equivFinOfCardEq add_sum_erase mul_prod_erase sum_coe_sort prod_coe_sort
  exists_subset_card_eq eq_of_subset_of_card_le card_lt_card powersetCard)

private noncomputable abbrev gMeas := gaussianHalfspaceMeasure
private abbrev hPoly {n N : ℕ} := @halfspacePolytope n N

private lemma mem_vertexBoundary {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {w : V} : w ∈ vertexBoundary G S ↔ w ∉ S ∧ ∃ u ∈ S, G.Adj u w := by
  simp [vertexBoundary]

private lemma mem_openNeighborhood {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {w : V} : w ∈ openNeighborhood G S ↔ ∃ u ∈ S, G.Adj u w := by
  simp [openNeighborhood]

private lemma mem_edgeBoundary {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {p : V × V} : p ∈ edgeBoundary G S ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 := by
  simp [edgeBoundary]

private lemma openNeighborhood_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (openNeighborhood G S).card ≤ S.card + (vertexBoundary G S).card := by
  have := Classical.decEq V
  have hsub : openNeighborhood G S ⊆ S ∪ vertexBoundary G S := by
    intro w hw
    rw [mem_openNeighborhood] at hw; rw [Finset.mem_union, mem_vertexBoundary]
    by_cases hws : w ∈ S
    · exact Or.inl hws
    · exact Or.inr ⟨hws, hw⟩
  exact (card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma isVertexExpander_of_isOpenNbhdExpander {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ε c : ℝ} (h : IsOpenNbhdExpander G ε (1 + c)) :
    IsVertexExpander G ε c := by
  intro S hS hcard
  have h1 := h S hS hcard
  have h2 : ((openNeighborhood G S).card : ℝ) ≤ (S.card : ℝ) + ((vertexBoundary G S).card : ℝ) := by
    exact_mod_cast openNeighborhood_card_le G S
  linarith

private lemma edgeBoundary_card_le_mul_vertexBoundary {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hreg : IsRegularGraph G d) (S : Finset V) :
    (edgeBoundary G S).card ≤ d * (vertexBoundary G S).card := by
  have := Classical.decEq V
  let E : Finset (V × V) := (vertexBoundary G S).biUnion (fun w =>
    (toFinite {u : V | G.Adj w u}).toFinset.image (fun u => (u, w)))
  have hsub : edgeBoundary G S ⊆ E := by
    intro p hp
    rcases p with ⟨u, w⟩
    rcases mem_edgeBoundary.mp hp with ⟨hu, hws, hadj⟩
    refine Finset.mem_biUnion.mpr ⟨w, mem_vertexBoundary.mpr ⟨hws, u, hu, hadj⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨u, by simpa using hadj.symm, rfl⟩
  have hcard : E.card ≤ (vertexBoundary G S).card * d := by
    refine Finset.card_biUnion_le.trans ?_
    have hle : ∀ w ∈ vertexBoundary G S,
        ((toFinite {u : V | G.Adj w u}).toFinset.image (fun u => (u, w))).card ≤ d := by
      intro w _
      exact Finset.card_image_le.trans (hreg w).le
    exact (sum_le_sum hle).trans (by simp)
  linarith [(card_le_card hsub).trans hcard]

private lemma isVertexExpander_of_isEdgeExpander_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hd : 0 < d) (hreg : IsRegularGraph G d)
    {ε c : ℝ} (he : IsEdgeExpander G ε c) :
    IsVertexExpander G ε (c / (d : ℝ)) := by
  intro S hS hcard
  have h1 := he S hS hcard
  have h2 : ((edgeBoundary G S).card : ℝ) ≤ (d : ℝ) * ((vertexBoundary G S).card : ℝ) := by
    exact_mod_cast edgeBoundary_card_le_mul_vertexBoundary hreg S
  have hdp : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_mul_eq_mul_div, div_le_iff₀ hdp]; linarith

private noncomputable def graphBall {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  (toFinite {w : V | G.edist v w ≤ (r : ℕ∞)}).toFinset

private lemma mem_graphBall {V : Type*} [Fintype V] {G : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ graphBall G v r ↔ G.edist v w ≤ (r : ℕ∞) := by
  simp [graphBall]

private lemma graphBall_step_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    graphBall G v r ⊆ graphBall G v (r + 1) ∧
      vertexBoundary G (graphBall G v r) ⊆ graphBall G v (r + 1) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [mem_graphBall] at hw ⊢
    exact hw.trans (by exact_mod_cast Nat.le_succ r)
  · rcases mem_vertexBoundary.mp hw with ⟨_, u, hu, hadj⟩
    rw [mem_graphBall] at hu ⊢
    calc G.edist v w ≤ G.edist v u + G.edist u w := G.edist_triangle
      _ ≤ (r : ℕ∞) + 1 := add_le_add hu (by simpa using G.edist_le hadj.toWalk)
      _ = ((r + 1 : ℕ) : ℕ∞) := by norm_cast

private lemma graphBall_growth {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ε c : ℝ} (hc : 0 < c) (hexp : IsVertexExpander G ε c) (v : V) :
    ∀ r : ℕ, ε * (Fintype.card V : ℝ) < ((graphBall G v r).card : ℝ) ∨
      (1 + c) ^ r ≤ ((graphBall G v r).card : ℝ) := by
  have := Classical.decEq V
  intro r
  induction r with
  | zero =>
    right
    have hv : v ∈ graphBall G v 0 := by simp [mem_graphBall]
    have hpos : 1 ≤ (graphBall G v 0).card := Finset.one_le_card.mpr ⟨v, hv⟩
    simpa using (show (1 : ℝ) ≤ ((graphBall G v 0).card : ℝ) by exact_mod_cast hpos)
  | succ r ih =>
    have hsub := graphBall_step_subset G v r
    by_cases hbig : ε * (Fintype.card V : ℝ) < ((graphBall G v r).card : ℝ)
    · left
      exact hbig.trans_le (by exact_mod_cast card_le_card hsub.1)
    · have hle : ((graphBall G v r).card : ℝ) ≤ ε * (Fintype.card V : ℝ) := le_of_not_gt hbig
      have hgr : (1 + c) ^ r ≤ ((graphBall G v r).card : ℝ) := ih.resolve_left hbig
      have hne : (graphBall G v r).Nonempty := ⟨v, mem_graphBall.mpr (by simp)⟩
      have hbnd := hexp (graphBall G v r) hne hle
      have hdisj : Disjoint (graphBall G v r) (vertexBoundary G (graphBall G v r)) :=
        Finset.disjoint_left.mpr (fun _ h1 h2 => (mem_vertexBoundary.mp h2).1 h1)
      have hunion : (graphBall G v r).card + (vertexBoundary G (graphBall G v r)).card ≤
          (graphBall G v (r + 1)).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact card_le_card (Finset.union_subset hsub.1 hsub.2)
      right
      have hunionR : ((graphBall G v r).card : ℝ) +
          ((vertexBoundary G (graphBall G v r)).card : ℝ) ≤
          ((graphBall G v (r + 1)).card : ℝ) := by exact_mod_cast hunion
      calc (1 + c) ^ (r + 1) = (1 + c) * (1 + c) ^ r := by ring
        _ ≤ (1 + c) * ((graphBall G v r).card : ℝ) := mul_le_mul_of_nonneg_left hgr (by linarith)
        _ = ((graphBall G v r).card : ℝ) + c * ((graphBall G v r).card : ℝ) := by ring
        _ ≤ ((graphBall G v (r + 1)).card : ℝ) := by linarith

private lemma walk_edist_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (m : ℕ), m ≤ p.length → G.edist u (p.getVert m) ≤ (m : ℕ∞) ∧
        G.edist (p.getVert m) v ≤ ((p.length - m : ℕ) : ℕ∞)
  | _, _, .nil, 0, _ => by simp
  | _, _, .cons hadj q, 0, _ => by
    refine ⟨by simp, ?_⟩
    simpa using G.edist_le (.cons hadj q)
  | _, _, .cons hadj q, m + 1, hm => by
    have hmq : m ≤ q.length := Nat.le_of_succ_le_succ hm
    rcases walk_edist_getVert q m hmq with ⟨h1, h2⟩
    refine ⟨?_, by simpa using h2⟩
    calc G.edist _ (q.getVert m)
        ≤ G.edist _ _ + G.edist _ (q.getVert m) := G.edist_triangle
      _ ≤ 1 + (m : ℕ∞) := add_le_add (by simpa using G.edist_le hadj.toWalk) h1
      _ = ((m + 1 : ℕ) : ℕ∞) := by norm_cast; ring

private lemma half_le_log_one_add {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c / 2 ≤ log (1 + c) := by
  have hsq : exp (c / 2) ≤ 1 + c := by
    by_cases h0 : c = 0
    · simp [h0]
    · have hsub : 1 - c / 2 ≤ exp (-(c / 2)) := by
        linarith [add_one_le_exp (-(c / 2))]
      have hinv : exp (c / 2) * exp (-(c / 2)) = 1 := by rw [← exp_add]; simp
      have h1mc : 1 / (1 + c) ≤ 1 - c / 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg c]
      have hmul : exp (c / 2) * (1 / (1 + c)) ≤ 1 := by
        calc exp (c / 2) * (1 / (1 + c))
            ≤ exp (c / 2) * (1 - c / 2) := mul_le_mul_of_nonneg_left h1mc (exp_pos _).le
          _ ≤ exp (c / 2) * exp (-(c / 2)) :=
              mul_le_mul_of_nonneg_left hsub (exp_pos _).le
          _ = 1 := hinv
      rw [mul_one_div, div_le_one (by linarith)] at hmul; exact hmul
  calc c / 2 = log (exp (c / 2)) := (log_exp _).symm
    _ ≤ log (1 + c) := log_le_log (exp_pos _) hsq

private lemma vertexExpander_le_of_dist {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {D : ℕ} (hreach : G.Reachable u v) (hdist : G.dist u v = D)
    {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hD : 6 / ε ≤ (D : ℝ)) (hexp : IsVertexExpander G ε c) :
    c < 8 * log (Fintype.card V : ℝ) / (ε * (D : ℝ)) := by
  have := Classical.decEq V
  have hDpos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hε0) hD
  have hVcard_ge : 2 ≤ Fintype.card V := by
    have hne : u ≠ v := by
      intro heq; subst heq
      rw [SimpleGraph.dist_self] at hdist; subst hdist; norm_num at hDpos
    exact Fintype.one_lt_card_iff.mpr ⟨u, v, hne⟩
  have hVpos : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVcard_ge
  have hlogc : 0 < log (1 + c) := log_pos (by linarith)
  let r : ℕ := if ε * (Fintype.card V : ℝ) < 1 then 0
    else Nat.floor (log (ε * (Fintype.card V : ℝ)) / log (1 + c)) + 1
  have hball_big : ∀ x : V, ε * (Fintype.card V : ℝ) < ((graphBall G x r).card : ℝ) := by
    intro x
    rcases graphBall_growth hc0 hexp x r with hlt | hge
    · exact hlt
    · by_cases hsmall : ε * (Fintype.card V : ℝ) < 1
      · have hr0 : r = 0 := if_pos hsmall
        rw [hr0] at hge ⊢
        have hge1 : (1 : ℝ) ≤ ((graphBall G x 0).card : ℝ) := by simpa using hge
        linarith
      · have hr1 : r = Nat.floor (log (ε * (Fintype.card V : ℝ)) / log (1 + c)) + 1 :=
          if_neg hsmall
        have h1le : 1 ≤ ε * (Fintype.card V : ℝ) := le_of_not_gt hsmall
        have hgt : log (ε * (Fintype.card V : ℝ)) / log (1 + c) < (r : ℝ) := by
          rw [hr1]; push_cast; exact Nat.lt_floor_add_one _
        rw [div_lt_iff₀ hlogc] at hgt
        have hexplt : ε * (Fintype.card V : ℝ) < (1 + c) ^ r := by
          rw [← exp_log (show (0 : ℝ) < ε * Fintype.card V by linarith),
            ← rpow_natCast, rpow_def_of_pos (by linarith)]
          exact exp_lt_exp.mpr (by linarith)
        linarith
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [hdist] at hp
  let step : ℕ := 2 * r + 1
  let K : ℕ := D / step + 1
  let center : Fin K → V := fun j => p.getVert (j.1 * step)
  have hle_D : ∀ j : Fin K, j.1 * step ≤ D := by
    intro j
    have hj : j.1 ≤ D / step := Nat.lt_succ_iff.mp j.2
    exact (Nat.mul_le_mul_right step hj).trans (Nat.div_mul_le_self D step)
  have hcenter_dist : ∀ i j : Fin K, i.1 < j.1 →
      ((2 * r + 1 : ℕ) : ℕ∞) ≤ G.edist (center i) (center j) := by
    intro i j hij
    by_contra hlt
    have hlt' : G.edist (center i) (center j) < ((step : ℕ) : ℕ∞) := lt_of_not_ge hlt
    have h1 : G.edist u (center i) ≤ ((i.1 * step : ℕ) : ℕ∞) :=
      (walk_edist_getVert p (i.1 * step) (hp.symm ▸ hle_D i)).1
    have h2 : G.edist (center j) v ≤ ((D - j.1 * step : ℕ) : ℕ∞) := by
      simpa [hp] using (walk_edist_getVert p (j.1 * step) (hp.symm ▸ hle_D j)).2
    have htri : G.edist u v < ((D : ℕ) : ℕ∞) := by
      have hji : i.1 * step + step ≤ j.1 * step := by
        have : i.1 + 1 ≤ j.1 := hij
        calc i.1 * step + step = (i.1 + 1) * step := by ring
          _ ≤ j.1 * step := Nat.mul_le_mul_right step this
      have hjD := hle_D j
      obtain ⟨m, hm⟩ :=
        WithTop.ne_top_iff_exists.mp (ne_of_lt (hlt'.trans (WithTop.coe_lt_top step)))
      have hmlt : m < step := WithTop.coe_lt_coe.mp (hm.symm ▸ hlt')
      have hsum_le' : G.edist u v ≤ ((i.1 * step + m + (D - j.1 * step) : ℕ) : ℕ∞) := by
        calc G.edist u v
            ≤ G.edist u (center j) + G.edist (center j) v := G.edist_triangle
          _ ≤ (G.edist u (center i) + G.edist (center i) (center j)) + G.edist (center j) v :=
              add_le_add_left G.edist_triangle _
          _ ≤ (((i.1 * step : ℕ) : ℕ∞) + (m : ℕ∞)) + ((D - j.1 * step : ℕ) : ℕ∞) :=
              add_le_add (add_le_add h1 hm.symm.le) h2
          _ = ((i.1 * step + m + (D - j.1 * step) : ℕ) : ℕ∞) := by norm_cast
      exact lt_of_le_of_lt hsum_le'
        (by exact_mod_cast (show i.1 * step + m + (D - j.1 * step) < D by omega))
    have heq : G.edist u v = ((D : ℕ) : ℕ∞) := by
      rw [← hdist, SimpleGraph.Reachable.coe_dist_eq_edist hreach]
    exact (lt_irrefl _) (heq ▸ htri)
  have hdisj : ∀ i j : Fin K, i ≠ j →
      Disjoint (graphBall G (center i) r) (graphBall G (center j) r) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hwi hwj
    rw [mem_graphBall] at hwi hwj
    have hsum : G.edist (center i) (center j) ≤ ((2 * r : ℕ) : ℕ∞) := by
      have hwj' : G.edist w (center j) ≤ (r : ℕ∞) := by
        have : G.edist w (center j) = G.edist (center j) w := SimpleGraph.edist_comm
        exact this ▸ hwj
      calc G.edist (center i) (center j)
          ≤ G.edist (center i) w + G.edist w (center j) := G.edist_triangle
        _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add hwi hwj'
        _ = ((2 * r : ℕ) : ℕ∞) := by norm_cast; ring
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hge := hcenter_dist i j hlt
      exact absurd (hge.trans hsum) (by norm_cast; omega)
    · have hge := hcenter_dist j i hgt
      rw [SimpleGraph.edist_comm] at hge; exact absurd (hge.trans hsum) (by norm_cast; omega)
  have hpack : ∑ j : Fin K, (graphBall G (center j) r).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    exact Finset.card_le_univ _
  have hpackR : (K : ℝ) * (ε * (Fintype.card V : ℝ)) < (Fintype.card V : ℝ) := by
    have hKpos : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
    have h1 : ∑ _j : Fin K, ε * (Fintype.card V : ℝ) <
        ∑ j : Fin K, ((graphBall G (center j) r).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hKpos (fun j _ => hball_big (center j))
    have h2 : ∑ j : Fin K, ((graphBall G (center j) r).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hpack
    simpa using h1.trans_le h2
  have hKlt : (K : ℝ) * ε < 1 := by
    have hvp : (0 : ℝ) < Fintype.card V := by linarith
    nlinarith
  have hDstep : (D : ℝ) < (K : ℝ) * (step : ℝ) := by
    have hnat : D < (D / step + 1) * step := by
      have h1 := Nat.lt_div_mul_add (a := D) (b := step) (Nat.succ_pos _)
      linarith
    exact_mod_cast hnat
  have hDbound : ε * (D : ℝ) < (2 * (r : ℝ) + 1) := by
    have hsp : (0 : ℝ) < (step : ℝ) := by positivity
    have h1 : ε * (D : ℝ) < (K : ℝ) * ε * (step : ℝ) := by nlinarith
    have h2 : (K : ℝ) * ε * (step : ℝ) < 1 * (step : ℝ) := mul_lt_mul_of_pos_right hKlt hsp
    have hst : (step : ℝ) = 2 * (r : ℝ) + 1 := by simp [step]
    linarith
  have hr_le : (r : ℝ) ≤ log (Fintype.card V : ℝ) / log (1 + c) + 1 := by
    have hlogV : 0 < log (Fintype.card V : ℝ) := log_pos hVpos
    by_cases hsmall : ε * (Fintype.card V : ℝ) < 1
    · have hr0 : r = 0 := if_pos hsmall
      rw [hr0, Nat.cast_zero]; positivity
    · have hr1 : r = Nat.floor (log (ε * (Fintype.card V : ℝ)) / log (1 + c)) + 1 :=
        if_neg hsmall
      have h1le : 1 ≤ ε * (Fintype.card V : ℝ) := le_of_not_gt hsmall
      have hnn : 0 ≤ log (ε * (Fintype.card V : ℝ)) / log (1 + c) :=
        div_nonneg (log_nonneg h1le) hlogc.le
      have hfl := Nat.floor_le hnn
      have hleV : log (ε * (Fintype.card V : ℝ)) ≤ log (Fintype.card V : ℝ) :=
        log_le_log (by linarith) (by nlinarith)
      have hdiv : log (ε * (Fintype.card V : ℝ)) / log (1 + c) ≤
          log (Fintype.card V : ℝ) / log (1 + c) :=
        div_le_div_of_nonneg_right hleV hlogc.le
      rw [hr1]; push_cast; linarith
  have hepsD6 : 6 ≤ ε * (D : ℝ) := by
    have := (div_le_iff₀ hε0).mp hD; linarith
  have hepsD_half : ε * (D : ℝ) / 2 < 2 * (log (Fintype.card V : ℝ) / log (1 + c)) := by
    linarith
  have hcl : c / 2 ≤ log (1 + c) := half_le_log_one_add hc0.le hc1
  have hlogV : 0 < log (Fintype.card V : ℝ) := log_pos hVpos
  have hdiv2 : log (Fintype.card V : ℝ) / log (1 + c) ≤
      log (Fintype.card V : ℝ) / (c / 2) :=
    div_le_div_of_nonneg_left hlogV.le (by linarith) hcl
  have hlt2 : ε * (D : ℝ) / 2 < 4 * log (Fintype.card V : ℝ) / c := by
    have heq : 2 * (log (Fintype.card V : ℝ) / (c / 2)) =
        4 * log (Fintype.card V : ℝ) / c := by ring
    linarith
  have hmulc : c * (ε * (D : ℝ)) < 8 * log (Fintype.card V : ℝ) := by
    have := (lt_div_iff₀ hc0).mp hlt2; linarith
  exact (lt_div_iff₀ (mul_pos hε0 hDpos)).mpr hmulc

private lemma dot_comm {n : ℕ} (x y : Fin n → ℝ) : dot x y = dot y x :=
  sum_congr rfl (fun _ _ => mul_comm _ _)

private lemma dot_add_left {n : ℕ} (x y z : Fin n → ℝ) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

private lemma dot_sub_left {n : ℕ} (x y z : Fin n → ℝ) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

private lemma dot_smul_left {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

private lemma dot_zero_left {n : ℕ} (y : Fin n → ℝ) : dot 0 y = 0 := by simp [dot]

private lemma dot_neg_left {n : ℕ} (x y : Fin n → ℝ) : dot (-x) y = -dot x y := by
  simpa using dot_smul_left (-1) x y

private lemma dot_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ dot x x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

private lemma dot_self_eq_zero {n : ℕ} {x : Fin n → ℝ} : dot x x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun k => ?_, fun h => by subst h; simp [dot]⟩
  have hk : x k * x k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).mp h k (Finset.mem_univ k)
  exact mul_self_eq_zero.mp hk

private noncomputable def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ k : Fin n, x k ^ 2

private noncomputable def eNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := sqrt (normSq x)

private lemma euclidNormSq_eq_dot {n : ℕ} (x : Fin n → ℝ) : normSq x = dot x x :=
  sum_congr rfl (fun _ _ => sq _)

private lemma euclidNormSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x := by
  rw [euclidNormSq_eq_dot]; exact dot_self_nonneg x

private lemma euclidNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ eNorm x := sqrt_nonneg _

private lemma euclidNorm_sq {n : ℕ} (x : Fin n → ℝ) : eNorm x ^ 2 = normSq x :=
  sq_sqrt (euclidNormSq_nonneg x)

private lemma dot_le_euclidNorm_mul {n : ℕ} (x y : Fin n → ℝ) :
    dot x y ≤ eNorm x * eNorm y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) x y
  have hnn : 0 ≤ eNorm x * eNorm y :=
    mul_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y)
  by_cases hneg : dot x y ≤ 0
  · exact hneg.trans hnn
  · have hpos : 0 < dot x y := lt_of_not_ge hneg
    have hsq : dot x y ^ 2 ≤ (eNorm x * eNorm y) ^ 2 := by
      rw [mul_pow, euclidNorm_sq, euclidNorm_sq]; exact hcs
    nlinarith

private lemma abs_dot_le_euclidNorm_mul {n : ℕ} (x y : Fin n → ℝ) :
    |dot x y| ≤ eNorm x * eNorm y := by
  refine abs_le.mpr ⟨?_, dot_le_euclidNorm_mul x y⟩
  have h := dot_le_euclidNorm_mul (-x) y
  have hn : eNorm (-x) = eNorm x := by simp [eNorm, normSq]
  rw [dot_neg_left, hn] at h; linarith

private lemma euclidNormSq_parallelogram {n : ℕ} (u v : Fin n → ℝ) :
    normSq (u - v) + 4 * normSq ((1 / 2 : ℝ) • (u + v)) =
      2 * normSq u + 2 * normSq v := by
  simp only [normSq, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl (fun k _ => by ring)

private lemma euclidNorm_sub_le {n : ℕ} (x y z : Fin n → ℝ) :
    eNorm (x - z) ≤ eNorm (x - y) + eNorm (y - z) := by
  have ha := euclidNorm_nonneg (x - y)
  have hb := euclidNorm_nonneg (y - z)
  have h1 : normSq (x - z) =
      normSq (x - y) + 2 * dot (x - y) (y - z) + normSq (y - z) := by
    simp only [normSq, dot, Pi.sub_apply, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have h2 := dot_le_euclidNorm_mul (x - y) (y - z)
  have h3 : normSq (x - z) ≤ (eNorm (x - y) + eNorm (y - z)) ^ 2 := by
    rw [add_sq, euclidNorm_sq, euclidNorm_sq]; linarith
  exact sqrt_le_iff.mpr ⟨by positivity, h3⟩

private noncomputable def activeSet {n N : ℕ} (X : Fin N → Fin n → ℝ)
    (x : Fin n → ℝ) : Finset (Fin N) :=
  (toFinite {i : Fin N | dot x (X i) = 1}).toFinset

private lemma mem_activeSet {n N : ℕ} {X : Fin N → Fin n → ℝ} {x : Fin n → ℝ} {i : Fin N} :
    i ∈ activeSet X x ↔ dot x (X i) = 1 := by
  simp [activeSet]

private def HyperplaneGP {n N : ℕ} (X : Fin N → Fin n → ℝ) : Prop :=
  ∀ I : Finset (Fin N), I.card ≤ n → LinearIndependent ℝ (fun i : I => X i.1)

private def PolytopeGP {n N : ℕ} (X : Fin N → Fin n → ℝ) : Prop := HyperplaneGP X ∧
    (∀ v : Fin n → ℝ, (activeSet X v).card ≤ n) ∧
    (∀ v : Fin n → ℝ, (activeSet X v).card = n → ∀ k : Fin n, v k ≠ 0)

private def evalActiveLM {n N : ℕ} (X : Fin N → Fin n → ℝ) (I : Finset (Fin N)) :
    (Fin n → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x i := dot x (X i.1)
  map_add' x y := funext fun i => dot_add_left x y (X i.1)
  map_smul' c x := funext fun i => dot_smul_left c x (X i.1)

private lemma evalActiveLM_surjective {n N : ℕ} {X : Fin N → Fin n → ℝ} {I : Finset (Fin N)}
    (hli : LinearIndependent ℝ (fun i : I => X i.1)) :
    Function.Surjective (evalActiveLM X I) := by
  let T : (I → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun a => ∑ i : I, a i • X i.1
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    have h0 : ∑ i : I, a i • X i.1 = 0 := ha
    exact funext (Fintype.linearIndependent_iff.mp hli a h0)
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
  intro b
  by_contra hb
  let R : Submodule ℝ (I → ℝ) := LinearMap.range (evalActiveLM X I)
  let iso : (I → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ I := (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm
  let RE : Submodule ℝ (EuclideanSpace ℝ I) := R.map iso.toLinearMap
  have hnot : iso b ∉ RE := by
    intro hmem
    rcases hmem with ⟨y, hy, hyb⟩
    exact hb (iso.injective hyb ▸ hy)
  have hne_top : RE ≠ ⊤ := fun h => hnot (h ▸ Submodule.mem_top)
  have horth_ne : REᗮ ≠ ⊥ := by
    intro hbot
    have := Submodule.orthogonal_orthogonal RE
    rw [hbot, Submodule.bot_orthogonal_eq_top] at this; exact hne_top this.symm
  rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨w, hw, hw0⟩
  let a : I → ℝ := iso.symm w
  have ha0 : a ≠ 0 := fun h => hw0 (by simpa [a] using congr_arg iso h)
  have hTa : T a = 0 := by
    apply dot_self_eq_zero.mp
    have hmem : iso (evalActiveLM X I (T a)) ∈ RE := ⟨_, ⟨T a, rfl⟩, rfl⟩
    have hinner : @inner ℝ (EuclideanSpace ℝ I) _ (iso (evalActiveLM X I (T a))) w = 0 :=
      (Submodule.mem_orthogonal RE w).mp hw _ hmem
    have hexp : @inner ℝ (EuclideanSpace ℝ I) _ (iso (evalActiveLM X I (T a))) w =
        ∑ i : I, evalActiveLM X I (T a) i * a i := by
      rw [PiLp.inner_apply]
      exact sum_congr rfl fun i _ => mul_comm _ _
    have hsum : ∑ i : I, evalActiveLM X I (T a) i * a i = dot (T a) (T a) := by
      simp only [evalActiveLM, LinearMap.coe_mk, AddHom.coe_mk, T, dot, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      simp_rw [sum_mul, mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun k _ =>
        sum_congr rfl fun i _ =>
          sum_congr rfl fun j _ => by ring
    linarith
  exact ha0 (hinj (hTa.trans T.map_zero.symm))

private lemma finrank_ker_evalActiveLM {n N : ℕ} {X : Fin N → Fin n → ℝ} {I : Finset (Fin N)}
    (hcard : I.card ≤ n) (hli : LinearIndependent ℝ (fun i : I => X i.1)) :
    Module.finrank ℝ (LinearMap.ker (evalActiveLM X I)) = n - I.card := by
  have hrr := LinearMap.finrank_range_add_finrank_ker (evalActiveLM X I)
  have hsurj : LinearMap.range (evalActiveLM X I) = ⊤ :=
    LinearMap.range_eq_top.mpr (evalActiveLM_surjective hli)
  rw [hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe,
    Fintype.card_fin] at hrr
  omega

private lemma evalActiveLM_bijective {n N : ℕ} {X : Fin N → Fin n → ℝ} {I : Finset (Fin N)}
    (hcard : I.card = n) (hli : LinearIndependent ℝ (fun i : I => X i.1)) :
    Function.Bijective (evalActiveLM X I) := by
  refine ⟨?_, evalActiveLM_surjective hli⟩
  rw [← LinearMap.ker_eq_bot]
  refine Submodule.finrank_eq_zero.mp ?_
  rw [finrank_ker_evalActiveLM hcard.le hli, hcard, Nat.sub_self]

private lemma exists_pos_step_in_polytope {n N : ℕ} {X : Fin N → Fin n → ℝ}
    {x d : Fin n → ℝ} (hx : x ∈ hPoly X)
    (hact : ∀ i ∈ activeSet X x, dot d (X i) ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ x + δ • d ∈ hPoly X := by
  let bad : Finset (Fin N) := Finset.univ.filter (fun j => j ∉ activeSet X x ∧ 0 < dot d (X j))
  by_cases hne : bad.Nonempty
  · let gap : Fin N → ℝ := fun j => (1 - dot x (X j)) / (2 * dot d (X j))
    have hgap_pos : ∀ j ∈ bad, 0 < gap j := by
      intro j hj
      rcases (mem_filter.mp hj).2 with ⟨hnact, hdpos⟩
      have hlt : dot x (X j) < 1 := lt_of_le_of_ne (hx j) (fun heq => hnact (mem_activeSet.mpr heq))
      exact div_pos (by linarith) (by linarith)
    obtain ⟨j₀, hj₀, hmin⟩ := bad.exists_min_image gap hne
    refine ⟨gap j₀, hgap_pos j₀ hj₀, fun i => ?_⟩
    rw [dot_add_left, dot_smul_left]
    by_cases hi : i ∈ activeSet X x
    · have h1 := mem_activeSet.mp hi
      have h2 := hact i hi
      have h3 : gap j₀ * dot d (X i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hgap_pos j₀ hj₀).le h2
      linarith
    · by_cases hdi : 0 < dot d (X i)
      · have hib : i ∈ bad := mem_filter.mpr ⟨Finset.mem_univ i, hi, hdi⟩
        have hle : gap j₀ ≤ gap i := hmin i hib
        have hmul : gap j₀ * dot d (X i) ≤ (1 - dot x (X i)) / 2 := by
          calc gap j₀ * dot d (X i) ≤ gap i * dot d (X i) := mul_le_mul_of_nonneg_right hle hdi.le
            _ = (1 - dot x (X i)) / 2 := by simp only [gap]; field_simp
        have hxi := hx i
        linarith
      · have h3 : gap j₀ * dot d (X i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hgap_pos j₀ hj₀).le (le_of_not_gt hdi)
        linarith [hx i]
  · refine ⟨1, zero_lt_one, fun i => ?_⟩
    rw [dot_add_left, dot_smul_left, one_mul]
    by_cases hi : i ∈ activeSet X x
    · linarith [mem_activeSet.mp hi, hact i hi]
    · have hdi : dot d (X i) ≤ 0 := by
        by_contra hpos
        exact hne ⟨i, mem_filter.mpr ⟨Finset.mem_univ i, hi, lt_of_not_ge hpos⟩⟩
      linarith [hx i]

private lemma isPolytopeVertex_iff_activeSet_card {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hgp : PolytopeGP X) (v : Fin n → ℝ) :
    IsPolytopeVertex (hPoly X) v ↔
      v ∈ hPoly X ∧ (activeSet X v).card = n := by
  refine ⟨fun ⟨hv, hext⟩ => ⟨hv, ?_⟩, fun ⟨hv, hcard⟩ => ⟨hv, ?_⟩⟩
  · have hle : (activeSet X v).card ≤ n := hgp.2.1 v
    by_contra hne
    have hlt : (activeSet X v).card < n := lt_of_le_of_ne hle hne
    have hfr := finrank_ker_evalActiveLM hle (hgp.1 _ hle)
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker (evalActiveLM X (activeSet X v))) := by omega
    have hne_bot : LinearMap.ker (evalActiveLM X (activeSet X v)) ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨d, hd, hd0⟩
    have hd_zero : ∀ i ∈ activeSet X v, dot d (X i) = 0 := fun i hi =>
      congr_fun hd ⟨i, hi⟩
    obtain ⟨δ₁, hδ₁, hp₁⟩ := exists_pos_step_in_polytope hv (fun i hi => (hd_zero i hi).le)
    obtain ⟨δ₂, hδ₂, hp₂⟩ := exists_pos_step_in_polytope hv
      (fun i hi => by rw [dot_neg_left, hd_zero i hi, neg_zero])
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hxp : v + δ • d ∈ hPoly X := by
      intro i
      have h1 := hp₁ i; have h2 := hv i
      rw [dot_add_left, dot_smul_left] at h1 ⊢
      have ht : δ / δ₁ ≤ 1 := (div_le_one hδ₁).mpr (min_le_left _ _)
      have ht0 : 0 ≤ δ / δ₁ := div_nonneg hδ.le hδ₁.le
      have heq : δ * dot d (X i) = (δ / δ₁) * (δ₁ * dot d (X i)) := by field_simp
      rw [heq]; nlinarith
    have hyp : v + δ • (-d) ∈ hPoly X := by
      intro i
      have h1 := hp₂ i; have h2 := hv i
      rw [dot_add_left, dot_smul_left] at h1 ⊢
      have ht : δ / δ₂ ≤ 1 := (div_le_one hδ₂).mpr (min_le_right _ _)
      have ht0 : 0 ≤ δ / δ₂ := div_nonneg hδ.le hδ₂.le
      have heq : δ * dot (-d) (X i) = (δ / δ₂) * (δ₂ * dot (-d) (X i)) := by field_simp
      rw [heq]; nlinarith
    have hmid : (1 / 2 : ℝ) • (v + δ • d) + (1 - 1 / 2 : ℝ) • (v + δ • (-d)) = v := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have heq := (hext _ hxp _ hyp (1 / 2) (by norm_num) (by norm_num) hmid).1
    have hsd : δ • d = 0 := by
      ext k; have hk : v k + δ * d k = v k := congr_fun heq k
      change δ * d k = 0; linarith
    exact hd0 ((smul_eq_zero.mp hsd).resolve_left hδ.ne')
  · intro x hx y hy t ht0 ht1 hconv
    have hinj := (evalActiveLM_bijective hcard (hgp.1 _ hcard.le)).1
    have hx_eq : evalActiveLM X (activeSet X v) x = evalActiveLM X (activeSet X v) v := by
      ext ⟨i, hi⟩
      have hvi : dot v (X i) = 1 := mem_activeSet.mp hi
      have hxi : dot x (X i) ≤ 1 := hx i
      have hyi : dot y (X i) ≤ 1 := hy i
      have hci : t * dot x (X i) + (1 - t) * dot y (X i) = 1 := by
        rw [← dot_smul_left, ← dot_smul_left, ← dot_add_left, hconv, hvi]
      change dot x (X i) = dot v (X i); rw [hvi]; nlinarith
    have hy_eq : evalActiveLM X (activeSet X v) y = evalActiveLM X (activeSet X v) v := by
      ext ⟨i, hi⟩
      have hvi : dot v (X i) = 1 := mem_activeSet.mp hi
      have hxi : dot x (X i) ≤ 1 := hx i
      have hyi : dot y (X i) ≤ 1 := hy i
      have hci : t * dot x (X i) + (1 - t) * dot y (X i) = 1 := by
        rw [← dot_smul_left, ← dot_smul_left, ← dot_add_left, hconv, hvi]
      change dot y (X i) = dot v (X i); rw [hvi]; nlinarith
    exact ⟨hinj hx_eq, hinj hy_eq⟩

private lemma activeSet_injective_on_vertices {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hgp : PolytopeGP X) {u v : Fin n → ℝ}
    (hu : IsPolytopeVertex (hPoly X) u)
    (_hv : IsPolytopeVertex (hPoly X) v)
    (heq : activeSet X u = activeSet X v) : u = v := by
  have hcard : (activeSet X u).card = n := ((isPolytopeVertex_iff_activeSet_card hgp u).mp hu).2
  apply (evalActiveLM_bijective hcard (hgp.1 _ hcard.le)).1
  ext ⟨i, hi⟩
  change dot u (X i) = dot v (X i); rw [mem_activeSet.mp hi, mem_activeSet.mp (heq ▸ hi)]

private lemma finite_and_vertexCount_le_choose {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hgp : PolytopeGP X) :
    (polytopeVertices (hPoly X)).Finite ∧ vertexCount X ≤ Nat.choose N n := by
  let S := polytopeVertices (hPoly X)
  let f : S → (Finset.univ : Finset (Fin N)).powersetCard n := fun v =>
    ⟨activeSet X v.1, mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ((isPolytopeVertex_iff_activeSet_card hgp v.1).mp v.2).2⟩⟩
  have hinj : Function.Injective f := fun u v h =>
    Subtype.ext (activeSet_injective_on_vertices hgp u.2 v.2 (congr_arg Subtype.val h))
  have hfin : Finite S := Finite.of_injective f hinj
  refine ⟨toFinite S, ?_⟩
  have hle := Nat.card_le_card_of_injective f hinj
  simpa [vertexCount, S, Fintype.card_coe, Finset.card_powersetCard] using hle

private lemma isPolytopeEdge_iff_activeSet_inter {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) {u v : Fin n → ℝ}
    (hu : IsPolytopeVertex (hPoly X) u)
    (hv : IsPolytopeVertex (hPoly X) v) :
    IsPolytopeEdge (hPoly X) u v ↔
      u ≠ v ∧ (activeSet X u ∩ activeSet X v).card = n - 1 := by
  rcases (isPolytopeVertex_iff_activeSet_card hgp u).mp hu with ⟨huP, huC⟩
  rcases (isPolytopeVertex_iff_activeSet_card hgp v).mp hv with ⟨hvP, hvC⟩
  let J := activeSet X u ∩ activeSet X v
  refine ⟨fun ⟨_, _, huv, hext⟩ => ⟨huv, ?_⟩, fun ⟨huv, hJC⟩ => ⟨hu, hv, huv, ?_⟩⟩
  · have hJsub : J ⊂ activeSet X u := by
      refine ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq => huv ?_⟩
      have hsub : activeSet X u ⊆ activeSet X v := by
        intro i hi; exact (Finset.mem_inter.mp (heq.symm ▸ hi)).2
      exact activeSet_injective_on_vertices hgp hu hv
        (eq_of_subset_of_card_le hsub (by omega))
    have hJle : J.card ≤ n - 1 := by
      have := card_lt_card hJsub; omega
    by_contra hne
    have hJlt : J.card < n - 1 := lt_of_le_of_ne hJle hne
    let m : Fin n → ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hmP : m ∈ hPoly X := fun i => by
      rw [dot_add_left, dot_smul_left, dot_smul_left]; linarith [huP i, hvP i]
    have hm_seg : m ∈ segment ℝ u v := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_act : activeSet X m = J := by
      ext i; simp only [J, Finset.mem_inter, mem_activeSet]
      refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · rw [dot_add_left, dot_smul_left, dot_smul_left] at h
        exact ⟨by linarith [huP i, hvP i], by linarith [huP i, hvP i]⟩
      · rw [dot_add_left, dot_smul_left, dot_smul_left, h1, h2]; ring
    have hfr := finrank_ker_evalActiveLM (show J.card ≤ n by omega) (hgp.1 J (by omega))
    have h2 : 2 ≤ Module.finrank ℝ (LinearMap.ker (evalActiveLM X J)) := by omega
    let K := LinearMap.ker (evalActiveLM X J)
    have hvu_mem : v - u ∈ K := by
      ext ⟨j, hj⟩
      rcases Finset.mem_inter.mp hj with ⟨hju, hjv⟩
      change dot (v - u) (X j) = 0
      rw [dot_sub_left, mem_activeSet.mp hjv, mem_activeSet.mp hju, sub_self]
    let L : Submodule ℝ K := Submodule.span ℝ ({⟨v - u, hvu_mem⟩} : Set K)
    have hLfr : Module.finrank ℝ L ≤ 1 := by
      simpa using finrank_span_le_card ({(⟨v - u, hvu_mem⟩ : K)} : Set K)
    have hLne : L ≠ ⊤ := by
      intro htop
      have htop_fr : Module.finrank ℝ L = Module.finrank ℝ K := by rw [htop, finrank_top]
      have hK2 : 2 ≤ Module.finrank ℝ K := h2
      omega
    have hex : ∃ d : K, d ∉ L := by
      by_contra hall
      apply hLne; rw [Submodule.eq_top_iff']
      exact fun d => Classical.not_not.mp fun h => hall ⟨d, h⟩
    rcases hex with ⟨⟨d, hdK⟩, hdL⟩
    have hd_not_span : ∀ c : ℝ, d ≠ c • (v - u) := by
      intro c hc
      apply hdL
      have : (⟨d, hdK⟩ : K) = c • ⟨v - u, hvu_mem⟩ := Subtype.ext hc
      rw [this]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have hd_zero : ∀ i ∈ activeSet X m, dot d (X i) = 0 := fun i hi =>
      congr_fun hdK ⟨i, hm_act ▸ hi⟩
    obtain ⟨δ₁, hδ₁, hp₁⟩ := exists_pos_step_in_polytope hmP (fun i hi => (hd_zero i hi).le)
    obtain ⟨δ₂, hδ₂, hp₂⟩ := exists_pos_step_in_polytope hmP
      (fun i hi => by rw [dot_neg_left, hd_zero i hi, neg_zero])
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hxp : m + δ • d ∈ hPoly X := by
      intro i
      have h1 := hp₁ i; have h2 := hmP i
      rw [dot_add_left, dot_smul_left] at h1 ⊢
      have ht : δ / δ₁ ≤ 1 := (div_le_one hδ₁).mpr (min_le_left _ _)
      have ht0 : 0 ≤ δ / δ₁ := div_nonneg hδ.le hδ₁.le
      have heq : δ * dot d (X i) = (δ / δ₁) * (δ₁ * dot d (X i)) := by field_simp
      rw [heq]; nlinarith
    have hyp : m + δ • (-d) ∈ hPoly X := by
      intro i
      have h1 := hp₂ i; have h2 := hmP i
      rw [dot_add_left, dot_smul_left] at h1 ⊢
      have ht : δ / δ₂ ≤ 1 := (div_le_one hδ₂).mpr (min_le_right _ _)
      have ht0 : 0 ≤ δ / δ₂ := div_nonneg hδ.le hδ₂.le
      have heq : δ * dot (-d) (X i) = (δ / δ₂) * (δ₂ * dot (-d) (X i)) := by field_simp
      rw [heq]; nlinarith
    have hmid : (1 / 2 : ℝ) • (m + δ • d) + (1 - 1 / 2 : ℝ) • (m + δ • (-d)) = m := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hm_seg' : (1 / 2 : ℝ) • (m + δ • d) + (1 - 1 / 2 : ℝ) • (m + δ • (-d)) ∈
        segment ℝ u v := by rwa [hmid]
    have hxseg := (hext _ hxp _ hyp (1 / 2) (by norm_num) (by norm_num) hm_seg').1
    rcases hxseg with ⟨a, b, _, _, hab, habeq⟩
    apply hd_not_span ((b - 1 / 2) / δ)
    ext k
    have hk : a * u k + b * v k = (1 / 2 * u k + 1 / 2 * v k) + δ * d k := by
      simpa [m] using congr_fun habeq k
    have ha : a = 1 - b := by linarith
    rw [ha] at hk
    have hδne : δ ≠ 0 := hδ.ne'
    change d k = (b - 1 / 2) / δ * (v k - u k); rw [div_mul_eq_mul_div, eq_div_iff hδne]; linarith
  · intro x hx y hy t ht0 ht1 hmem
    rcases hmem with ⟨a, b, ha0, hb0, hab, habeq⟩
    let K := LinearMap.ker (evalActiveLM X J)
    have hJle_n : J.card ≤ n := hJC.le.trans (Nat.sub_le n 1)
    have hKfr : Module.finrank ℝ K = 1 := by
      rw [finrank_ker_evalActiveLM hJle_n (hgp.1 J hJle_n), hJC]; omega
    have hvu_mem : v - u ∈ K := by
      ext ⟨j, hj⟩
      rcases Finset.mem_inter.mp hj with ⟨hju, hjv⟩
      change dot (v - u) (X j) = 0
      rw [dot_sub_left, mem_activeSet.mp hjv, mem_activeSet.mp hju, sub_self]
    have hvu_ne : (⟨v - u, hvu_mem⟩ : K) ≠ 0 :=
      fun h => huv (sub_eq_zero.mp (congr_arg Subtype.val h)).symm
    have hspan : Submodule.span ℝ ({⟨v - u, hvu_mem⟩} : Set K) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hvu_ne).trans hKfr.symm)
    have hin_seg : ∀ z ∈ hPoly X, (∀ j ∈ J, dot z (X j) = 1) → z ∈ segment ℝ u v := by
      intro z hz hzJ
      have hzu : z - u ∈ K := by
        ext ⟨j, hj⟩
        change dot (z - u) (X j) = 0
        rw [dot_sub_left, hzJ j hj, mem_activeSet.mp (Finset.mem_inter.mp hj).1, sub_self]
      have hmemL : (⟨z - u, hzu⟩ : K) ∈ Submodule.span ℝ ({⟨v - u, hvu_mem⟩} : Set K) :=
        hspan.symm ▸ Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hmemL with ⟨s, hs⟩
      have hzs : z = u + s • (v - u) := by
        have h1 : z - u = s • (v - u) := (congr_arg Subtype.val hs).symm
        ext k; have := congr_fun h1 k; simp at this ⊢; linarith
      have hex_u : (activeSet X u \ J).Nonempty := by
        apply card_pos.mp
        rw [Finset.card_sdiff_of_subset inter_subset_left]; omega
      rcases hex_u with ⟨iu, hiu⟩
      rcases Finset.mem_sdiff.mp hiu with ⟨hiu_u, hiu_nJ⟩
      have hiu_nv : iu ∉ activeSet X v := fun h => hiu_nJ (Finset.mem_inter.mpr ⟨hiu_u, h⟩)
      have hv_iu : dot v (X iu) < 1 :=
        lt_of_le_of_ne (hvP iu) (fun h => hiu_nv (mem_activeSet.mpr h))
      have hs0 : 0 ≤ s := by
        have hzi := hz iu
        rw [hzs, dot_add_left, dot_smul_left, dot_sub_left, mem_activeSet.mp hiu_u] at hzi
        nlinarith
      have hex_v : (activeSet X v \ J).Nonempty := by
        apply card_pos.mp
        rw [Finset.card_sdiff_of_subset inter_subset_right]; omega
      rcases hex_v with ⟨iv, hiv⟩
      rcases Finset.mem_sdiff.mp hiv with ⟨hiv_v, hiv_nJ⟩
      have hiv_nu : iv ∉ activeSet X u := fun h => hiv_nJ (Finset.mem_inter.mpr ⟨h, hiv_v⟩)
      have hu_iv : dot u (X iv) < 1 :=
        lt_of_le_of_ne (huP iv) (fun h => hiv_nu (mem_activeSet.mpr h))
      have hs1 : s ≤ 1 := by
        have hzi := hz iv
        rw [hzs, dot_add_left, dot_smul_left, dot_sub_left, mem_activeSet.mp hiv_v] at hzi
        nlinarith
      refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
      rw [hzs]; ext k; simp; ring
    have hboth : ∀ j ∈ J, dot x (X j) = 1 ∧ dot y (X j) = 1 := by
      intro j hj
      rcases Finset.mem_inter.mp hj with ⟨hju, hjv⟩
      have hconv : t * dot x (X j) + (1 - t) * dot y (X j) = 1 := by
        have h1 : dot (a • u + b • v) (X j) = dot (t • x + (1 - t) • y) (X j) :=
          congr_arg (fun w => dot w (X j)) habeq
        rw [dot_add_left, dot_smul_left, dot_smul_left, dot_add_left, dot_smul_left,
          dot_smul_left, mem_activeSet.mp hju, mem_activeSet.mp hjv] at h1
        linarith
      have hxj := hx j; have hyj := hy j
      exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨hin_seg x hx (fun j hj => (hboth j hj).1), hin_seg y hy (fun j hj => (hboth j hj).2)⟩

private lemma isBounded_halfspacePolytope_iff {n N : ℕ} (hn : 1 ≤ n) (X : Fin N → Fin n → ℝ) :
    Bornology.IsBounded (hPoly X) ↔
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ ∀ i : Fin N, dot d (X i) ≤ 0 := by
  refine ⟨fun hbdd ⟨d, hd0, hle⟩ => ?_, fun hno => ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0] at hbdd
    rcases hbdd with ⟨R, hR⟩
    have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    let t : ℝ := (max R 0 + 1) / ‖d‖
    have ht : 0 ≤ t := div_nonneg (by positivity) hdn.le
    have hmem : t • d ∈ hPoly X := fun i => by
      rw [dot_smul_left]; exact (mul_nonpos_of_nonneg_of_nonpos ht (hle i)).trans zero_le_one
    have hball : ‖t • d‖ ≤ R := by simpa using hR hmem
    rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hdn.ne'] at hball
    linarith [le_max_left R 0]
  · have hNpos : (Finset.univ : Finset (Fin N)).Nonempty := by
      by_contra hempty
      have h0 : Fin n → ℝ := fun _ => 1
      apply hno
      refine ⟨fun _ => 1, fun h => ?_, fun i => False.elim (hempty ⟨i, Finset.mem_univ i⟩)⟩
      have := congr_fun h ⟨0, hn⟩; norm_num at this
    let S : Set (Fin n → ℝ) := Metric.sphere 0 1
    have hScomp : IsCompact S := isCompact_sphere 0 1
    have hSne : S.Nonempty := by
      let e0 : Fin n → ℝ := fun k => if k = ⟨0, hn⟩ then 1 else 0
      have hne0 : e0 ≠ 0 := fun h => by
        have := congr_fun h ⟨0, hn⟩; simp [e0] at this
      refine ⟨(1 / ‖e0‖) • e0, ?_⟩
      simp [S, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hne0).ne']
    let g : (Fin n → ℝ) → ℝ := fun d => Finset.univ.sup' hNpos (fun i => dot d (X i))
    have hg_cont : Continuous g := by
      apply Continuous.finset_sup'_apply
      intro i _
      exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const
    have hg_pos : ∀ d ∈ S, 0 < g d := by
      intro d hd
      have hd0 : d ≠ 0 := by
        intro h; rw [h] at hd; simp [S] at hd
      by_contra hle
      apply hno
      refine ⟨d, hd0, fun i => ?_⟩
      exact (Finset.le_sup' (fun j => dot d (X j)) (Finset.mem_univ i)).trans (le_of_not_gt hle)
    obtain ⟨d₀, hd₀S, hd₀min⟩ := hScomp.exists_isMinOn hSne hg_cont.continuousOn
    have hδ : 0 < g d₀ := hg_pos d₀ hd₀S
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 / g d₀, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; positivity
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have huS : (1 / ‖x‖) • x ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ hxn.ne']
      have hgle : g d₀ ≤ g ((1 / ‖x‖) • x) := hd₀min huS
      rcases (Finset.lt_sup'_iff _).mp (lt_of_lt_of_le (half_lt_self hδ) hgle) with ⟨_, _, _⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hNpos (fun j => dot ((1 / ‖x‖) • x) (X j))
      have h1 : g d₀ ≤ (1 / ‖x‖) * dot x (X i) := by
        calc g d₀ ≤ g ((1 / ‖x‖) • x) := hgle
          _ = dot ((1 / ‖x‖) • x) (X i) := hi
          _ = (1 / ‖x‖) * dot x (X i) := dot_smul_left _ _ _
      have h2 : ‖x‖ * g d₀ ≤ dot x (X i) := by
        have := mul_le_mul_of_nonneg_left h1 hxn.le
        field_simp [hxn.ne'] at this; linarith
      rw [le_div_iff₀ hδ]; linarith [hx i]

private lemma exists_unique_neighbor_dropping {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X))
    {u : Fin n → ℝ} (hu : IsPolytopeVertex (hPoly X) u)
    {i₀ : Fin N} (hi₀ : i₀ ∈ activeSet X u) :
    ∃ v : Fin n → ℝ, IsPolytopeEdge (hPoly X) u v ∧
      activeSet X u ∩ activeSet X v = activeSet X u \ {i₀} ∧
      (∃ s : ℝ, 0 < s ∧ dot (v - u) (X i₀) = -s) ∧
      ∀ w : Fin n → ℝ, IsPolytopeEdge (hPoly X) u w →
        activeSet X u ∩ activeSet X w = activeSet X u \ {i₀} → w = v := by
  rcases (isPolytopeVertex_iff_activeSet_card hgp u).mp hu with ⟨huP, huC⟩
  have hbij := evalActiveLM_bijective huC (hgp.1 _ huC.le)
  let target : activeSet X u → ℝ := fun i => if i.1 = i₀ then -1 else 0
  obtain ⟨d, hd⟩ := hbij.2 target
  have hd_i0 : dot d (X i₀) = -1 := by
    have := congr_fun hd ⟨i₀, hi₀⟩; simpa [evalActiveLM, target] using this
  have hd_other : ∀ j ∈ activeSet X u \ {i₀}, dot d (X j) = 0 := by
    intro j hj
    rcases Finset.mem_sdiff.mp hj with ⟨hju, hjne⟩
    have hne : j ≠ i₀ := Finset.notMem_singleton.mp hjne
    have := congr_fun hd ⟨j, hju⟩
    simpa [evalActiveLM, target, hne] using this
  have hd0 : d ≠ 0 := fun h => by rw [h, dot_zero_left] at hd_i0; norm_num at hd_i0
  let cand : Finset (Fin N) := Finset.univ.filter (fun k => 0 < dot d (X k))
  have hcand_ne : cand.Nonempty := by
    by_contra hempty
    have hall : ∀ k : Fin N, dot d (X k) ≤ 0 := fun k => le_of_not_gt fun hp =>
      hempty ⟨k, mem_filter.mpr ⟨Finset.mem_univ k, hp⟩⟩
    exact ((isBounded_halfspacePolytope_iff hn X).mp hbdd) ⟨d, hd0, hall⟩
  let stepFn : Fin N → ℝ := fun k => (1 - dot u (X k)) / dot d (X k)
  have hstep_pos : ∀ k ∈ cand, 0 < stepFn k := by
    intro k hk
    have hdk : 0 < dot d (X k) := (mem_filter.mp hk).2
    have hkn : k ∉ activeSet X u := by
      intro hku
      by_cases hki : k = i₀
      · rw [hki, hd_i0] at hdk; norm_num at hdk
      · have := hd_other k (Finset.mem_sdiff.mpr ⟨hku, Finset.notMem_singleton.mpr hki⟩)
        linarith
    have hlt : dot u (X k) < 1 := lt_of_le_of_ne (huP k) (fun h => hkn (mem_activeSet.mpr h))
    exact div_pos (by linarith) hdk
  obtain ⟨k₀, hk₀, hk₀min⟩ := cand.exists_min_image stepFn hcand_ne
  let s : ℝ := stepFn k₀
  have hs : 0 < s := hstep_pos k₀ hk₀
  let v : Fin n → ℝ := u + s • d
  have hvP : v ∈ hPoly X := by
    intro i
    change dot (u + s • d) (X i) ≤ 1; rw [dot_add_left, dot_smul_left]
    by_cases hdi : 0 < dot d (X i)
    · have hic : i ∈ cand := mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
      have hle : s ≤ stepFn i := hk₀min i hic
      have hmul : s * dot d (X i) ≤ 1 - dot u (X i) := by
        calc s * dot d (X i) ≤ stepFn i * dot d (X i) := mul_le_mul_of_nonneg_right hle hdi.le
          _ = 1 - dot u (X i) := div_mul_cancel₀ _ hdi.ne'
      linarith
    · have : s * dot d (X i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hdi)
      linarith [huP i]
  have hsub_v : insert k₀ (activeSet X u \ {i₀}) ⊆ activeSet X v := by
    intro j hj
    rw [mem_activeSet]
    change dot (u + s • d) (X j) = 1; rw [dot_add_left, dot_smul_left]
    rcases mem_insert.mp hj with hjk | hjo
    · rw [hjk]
      have hdk : 0 < dot d (X k₀) := (mem_filter.mp hk₀).2
      have : s * dot d (X k₀) = 1 - dot u (X k₀) := div_mul_cancel₀ _ hdk.ne'
      linarith
    · rw [hd_other j hjo, mul_zero, add_zero, mem_activeSet.mp (Finset.mem_sdiff.mp hjo).1]
  have hk₀_not : k₀ ∉ activeSet X u \ {i₀} := by
    intro hmem
    have hdk : 0 < dot d (X k₀) := (mem_filter.mp hk₀).2
    linarith [hd_other k₀ hmem]
  have hcard_ins : (insert k₀ (activeSet X u \ {i₀})).card = n := by
    have hss : ({i₀} : Finset (Fin N)) ⊆ activeSet X u := Finset.singleton_subset_iff.mpr hi₀
    rw [card_insert_of_notMem hk₀_not, Finset.card_sdiff_of_subset hss,
      card_singleton, huC]
    omega
  have hv_act : activeSet X v = insert k₀ (activeSet X u \ {i₀}) :=
    (eq_of_subset_of_card_le hsub_v (by rw [hcard_ins]; exact hgp.2.1 v)).symm
  have hv_vert : IsPolytopeVertex (hPoly X) v :=
    (isPolytopeVertex_iff_activeSet_card hgp v).mpr ⟨hvP, by rw [hv_act, hcard_ins]⟩
  have hk₀_nu : k₀ ∉ activeSet X u := by
    intro hku
    by_cases hki : k₀ = i₀
    · have hdk : 0 < dot d (X k₀) := (mem_filter.mp hk₀).2
      rw [hki, hd_i0] at hdk; norm_num at hdk
    · exact hk₀_not (Finset.mem_sdiff.mpr ⟨hku, Finset.notMem_singleton.mpr hki⟩)
  have hinter : activeSet X u ∩ activeSet X v = activeSet X u \ {i₀} := by
    rw [hv_act]
    ext j; simp only [Finset.mem_inter, mem_insert, Finset.mem_sdiff, mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, Or.inr ⟨h1, h2⟩⟩⟩
    rcases h2 with rfl | ⟨_, h2⟩
    · exact False.elim (hk₀_nu h1)
    · exact h2
  have huv : u ≠ v := fun heq => by
    have : dot v (X i₀) = 1 - s := by
      change dot (u + s • d) (X i₀) = 1 - s
      rw [dot_add_left, dot_smul_left, mem_activeSet.mp hi₀, hd_i0]; ring
    rw [← heq, mem_activeSet.mp hi₀] at this; linarith
  have hedge : IsPolytopeEdge (hPoly X) u v :=
    (isPolytopeEdge_iff_activeSet_inter hn hgp hu hv_vert).mpr
      ⟨huv, by rw [hinter, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi₀),
        card_singleton, huC]⟩
  have hdiff : v - u = s • d := by simp [v]
  refine ⟨v, hedge, hinter, ⟨s, hs, by rw [hdiff, dot_smul_left, hd_i0]; ring⟩, ?_⟩
  intro w hw hwinter
  have hwP : w ∈ hPoly X := hw.2.1.1
  let t : ℝ := -dot (w - u) (X i₀)
  have hwu : w - u = t • d := by
    apply hbij.1
    ext ⟨j, hju⟩
    change dot (w - u) (X j) = dot (t • d) (X j); rw [dot_smul_left]
    by_cases hji : j = i₀
    · subst hji; rw [hd_i0]; simp [t]
    · have hjmem : j ∈ activeSet X u \ {i₀} :=
        Finset.mem_sdiff.mpr ⟨hju, Finset.notMem_singleton.mpr hji⟩
      rw [hd_other j hjmem, mul_zero, dot_sub_left, mem_activeSet.mp hju]
      have hjw : j ∈ activeSet X w := (Finset.mem_inter.mp (hwinter.symm ▸ hjmem)).2
      rw [mem_activeSet.mp hjw, sub_self]
  have ht_pos : 0 < t := by
    have hni0 : i₀ ∉ activeSet X w := fun h => by
      have : i₀ ∈ activeSet X u \ {i₀} := hwinter ▸ Finset.mem_inter.mpr ⟨hi₀, h⟩
      simp at this
    have hlt : dot w (X i₀) < 1 := lt_of_le_of_ne (hwP i₀) (fun h => hni0 (mem_activeSet.mpr h))
    simp only [t, dot_sub_left, mem_activeSet.mp hi₀]; linarith
  have hw_eq : w = u + t • d := by ext k; have := congr_fun hwu k; simp at this ⊢; linarith
  have hts : t ≤ s := by
    have hwk := hwP k₀
    have hdk : 0 < dot d (X k₀) := (mem_filter.mp hk₀).2
    rw [hw_eq, dot_add_left, dot_smul_left] at hwk
    have : t ≤ (1 - dot u (X k₀)) / dot d (X k₀) := (le_div_iff₀ hdk).mpr (by linarith)
    exact this
  by_cases heq_ts : t = s
  · rw [hw_eq, heq_ts]
  · have hlt_ts : t < s := lt_of_le_of_ne hts heq_ts
    have hconv : (t / s) • v + (1 - t / s) • u = w := by
      rw [hw_eq]; simp only [v]; ext k; simp
      have hsne : s ≠ 0 := hs.ne'
      field_simp; ring
    have := (hw.2.1.2 v hvP u huP (t / s) (div_pos ht_pos hs) ((div_lt_one hs).mpr hlt_ts) hconv).2
    exact False.elim (hw.2.2.1 this)

private lemma skeleton_isRegular_of_bounded {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X))
    (hfin : (polytopeVertices (hPoly X)).Finite) :
    @IsRegularGraph (polytopeVertices (hPoly X)) hfin.fintype
      (polytopeSkeleton (hPoly X)) n := by
  let _ : Fintype (polytopeVertices (hPoly X)) := hfin.fintype
  have := Classical.decEq (polytopeVertices (hPoly X))
  intro u
  have huC : (activeSet X u.1).card = n := ((isPolytopeVertex_iff_activeSet_card hgp u.1).mp u.2).2
  let Nset : Finset (polytopeVertices (hPoly X)) :=
    (toFinite {w : polytopeVertices (hPoly X) |
      (polytopeSkeleton (hPoly X)).Adj u w}).toFinset
  have hnb := fun i₀ : activeSet X u.1 =>
    exists_unique_neighbor_dropping hn hgp hbdd u.2 i₀.2
  let φ : (i₀ : Fin N) → i₀ ∈ activeSet X u.1 → polytopeVertices (hPoly X) :=
    fun i₀ hi₀ =>
      ⟨Classical.choose (hnb ⟨i₀, hi₀⟩), (Classical.choose_spec (hnb ⟨i₀, hi₀⟩)).1.2.1⟩
  have hbij_card : (activeSet X u.1).card = Nset.card := by
    refine Finset.card_bij φ ?_ ?_ ?_
    · intro i₀ hi₀
      simpa [Nset, φ, polytopeSkeleton] using (Classical.choose_spec (hnb ⟨i₀, hi₀⟩)).1
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Classical.choose_spec (hnb ⟨i₁, hi₁⟩)).2.1
      have h2 := (Classical.choose_spec (hnb ⟨i₂, hi₂⟩)).2.1
      have hval : Classical.choose (hnb ⟨i₁, hi₁⟩) = Classical.choose (hnb ⟨i₂, hi₂⟩) :=
        congr_arg Subtype.val heq
      have hsdiff : activeSet X u.1 \ {i₁} = activeSet X u.1 \ {i₂} := by rw [← h1, ← h2, hval]
      by_contra hne
      have hm : i₁ ∈ activeSet X u.1 \ {i₂} :=
        Finset.mem_sdiff.mpr ⟨hi₁, Finset.notMem_singleton.mpr hne⟩
      rw [← hsdiff] at hm; simp at hm
    · intro w hw
      have hadj : IsPolytopeEdge (hPoly X) u.1 w.1 := by
        simpa [Nset, polytopeSkeleton] using hw
      have hi := ((isPolytopeEdge_iff_activeSet_inter hn hgp u.2 w.2).mp hadj).2
      have hcard : (activeSet X u.1 \ activeSet X w.1).card = 1 := by
        rw [← Finset.sdiff_inter_self_left,
          Finset.card_sdiff_of_subset inter_subset_left, hi, huC]; omega
      rcases Finset.card_eq_one.mp hcard with ⟨i₀, hi₀s⟩
      have hi₀u : i₀ ∈ activeSet X u.1 :=
        (Finset.mem_sdiff.mp (hi₀s ▸ Finset.mem_singleton_self i₀)).1
      have hinter : activeSet X u.1 ∩ activeSet X w.1 = activeSet X u.1 \ {i₀} := by
        ext j
        have hj := Finset.ext_iff.mp hi₀s j
        simp only [Finset.mem_inter, Finset.mem_sdiff, mem_singleton] at hj ⊢
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h3 => (hj.mpr h3).2 h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, Classical.not_not.mp fun h3 => h2 (hj.mp ⟨h1, h3⟩)⟩⟩
      have huniq := (Classical.choose_spec (hnb ⟨i₀, hi₀u⟩)).2.2.2 w.1 hadj hinter
      exact ⟨i₀, hi₀u, Subtype.ext huniq.symm⟩
  exact hbij_card.symm.trans huC

private lemma vertex_local_max_is_global_max {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X))
    {u : Fin n → ℝ} (hu : IsPolytopeVertex (hPoly X) u) (c : Fin n → ℝ)
    (hloc : ∀ w : Fin n → ℝ, IsPolytopeEdge (hPoly X) u w → dot c w ≤ dot c u) :
    ∀ x ∈ hPoly X, dot c x ≤ dot c u := by
  intro x hx
  have huC : (activeSet X u).card = n := ((isPolytopeVertex_iff_activeSet_card hgp u).mp hu).2
  have hbij := evalActiveLM_bijective huC (hgp.1 _ huC.le)
  have hnb := fun i : activeSet X u =>
    exists_unique_neighbor_dropping hn hgp hbdd hu i.2
  let w : activeSet X u → Fin n → ℝ := fun i => Classical.choose (hnb i)
  have hw_spec := fun i : activeSet X u => Classical.choose_spec (hnb i)
  let s : activeSet X u → ℝ := fun i => Classical.choose (hw_spec i).2.2.1
  have hs_pos : ∀ i : activeSet X u, 0 < s i := fun i => (Classical.choose_spec (hw_spec i).2.2.1).1
  have hs_eq : ∀ i : activeSet X u, dot (w i - u) (X i.1) = -s i :=
    fun i => (Classical.choose_spec (hw_spec i).2.2.1).2
  have hw_orth : ∀ i j : activeSet X u, j ≠ i → dot (w i - u) (X j.1) = 0 := by
    intro i j hji
    have hjmem : j.1 ∈ activeSet X u \ {i.1} :=
      Finset.mem_sdiff.mpr ⟨j.2, Finset.notMem_singleton.mpr (Subtype.coe_ne_coe.mpr hji)⟩
    have hjw : j.1 ∈ activeSet X (w i) := (Finset.mem_inter.mp ((hw_spec i).2.1.symm ▸ hjmem)).2
    rw [dot_sub_left, mem_activeSet.mp hjw, mem_activeSet.mp j.2, sub_self]
  let α : activeSet X u → ℝ := fun i => (1 - dot x (X i.1)) / s i
  have hα_nn : ∀ i : activeSet X u, 0 ≤ α i := fun i =>
    div_nonneg (sub_nonneg.mpr (hx i.1)) (hs_pos i).le
  have hdecomp : x - u = ∑ i : activeSet X u, α i • (w i - u) := by
    apply hbij.1
    ext j
    change dot (x - u) (X j.1) = dot (∑ i : activeSet X u, α i • (w i - u)) (X j.1)
    have hsum : dot (∑ i : activeSet X u, α i • (w i - u)) (X j.1) =
        ∑ i : activeSet X u, α i * dot (w i - u) (X j.1) := by
      simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [sum_mul, mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    rw [hsum, Finset.sum_eq_single j]
    · rw [hs_eq j, dot_sub_left, mem_activeSet.mp j.2]
      simp only [α]
      have hsne : s j ≠ 0 := (hs_pos j).ne'
      field_simp; ring
    · intro i _ hij; rw [hw_orth i j hij.symm, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have hcdiff : dot c (x - u) = ∑ i : activeSet X u, α i * dot c (w i - u) := by
    rw [hdecomp]; simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hle0 : dot c (x - u) ≤ 0 := by
    rw [hcdiff]
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hα_nn i) ?_
    have h1 := hloc (w i) (hw_spec i).1
    have h2 : dot c (w i - u) = dot c (w i) - dot c u := by
      rw [dot_comm c, dot_sub_left, dot_comm _ c, dot_comm _ c]
    linarith
  have : dot c (x - u) = dot c x - dot c u := by rw [dot_comm, dot_sub_left, dot_comm x, dot_comm u]
  linarith

private lemma exists_vertex_of_bounded {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X)) :
    (polytopeVertices (hPoly X)).Nonempty := by
  have hstep : ∀ m : ℕ, m ≤ n → ∃ x ∈ hPoly X, m ≤ (activeSet X x).card := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0, fun i => by rw [dot_zero_left]; exact zero_le_one, Nat.zero_le _⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨x, hxP, hxm⟩
      by_cases hgt : m + 1 ≤ (activeSet X x).card
      · exact ⟨x, hxP, hgt⟩
      · have hxc : (activeSet X x).card = m := by omega
        have hxc_le : (activeSet X x).card ≤ n := by omega
        have hfr := finrank_ker_evalActiveLM hxc_le (hgp.1 _ hxc_le)
        have hpos : 0 < Module.finrank ℝ (LinearMap.ker (evalActiveLM X (activeSet X x))) := by
          omega
        have hne : LinearMap.ker (evalActiveLM X (activeSet X x)) ≠ ⊥ := fun hb => by
          rw [hb, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨d, hd, hd0⟩
        have hd_zero : ∀ j ∈ activeSet X x, dot d (X j) = 0 := fun j hj => congr_fun hd ⟨j, hj⟩
        let cand : Finset (Fin N) := Finset.univ.filter (fun i => 0 < dot d (X i))
        have hcand : cand.Nonempty := by
          by_contra he
          exact ((isBounded_halfspacePolytope_iff hn X).mp hbdd)
            ⟨d, hd0, fun i => le_of_not_gt fun hp =>
              he ⟨i, mem_filter.mpr ⟨Finset.mem_univ i, hp⟩⟩⟩
        let sf : Fin N → ℝ := fun i => (1 - dot x (X i)) / dot d (X i)
        obtain ⟨k₀, hk₀, hk₀min⟩ := cand.exists_min_image sf hcand
        have hdk₀ : 0 < dot d (X k₀) := (mem_filter.mp hk₀).2
        have hk₀n : k₀ ∉ activeSet X x := fun h => by linarith [hd_zero k₀ h]
        have hs0 : 0 ≤ sf k₀ := div_nonneg (sub_nonneg.mpr (hxP k₀)) hdk₀.le
        let y : Fin n → ℝ := x + sf k₀ • d
        have hyP : y ∈ hPoly X := fun i => by
          change dot (x + sf k₀ • d) (X i) ≤ 1; rw [dot_add_left, dot_smul_left]
          by_cases hdi : 0 < dot d (X i)
          · have hle := hk₀min i (mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
            have : sf k₀ * dot d (X i) ≤ 1 - dot x (X i) :=
              (mul_le_mul_of_nonneg_right hle hdi.le).trans (div_mul_cancel₀ _ hdi.ne').le
            linarith
          · have : sf k₀ * dot d (X i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (le_of_not_gt hdi)
            linarith [hxP i]
        have hsub : insert k₀ (activeSet X x) ⊆ activeSet X y := by
          intro j hj
          rw [mem_activeSet]
          change dot (x + sf k₀ • d) (X j) = 1; rw [dot_add_left, dot_smul_left]
          rcases mem_insert.mp hj with hjk | hjx
          · rw [hjk]; have := div_mul_cancel₀ (1 - dot x (X k₀)) hdk₀.ne'; linarith
          · rw [hd_zero j hjx, mul_zero, add_zero, mem_activeSet.mp hjx]
        refine ⟨y, hyP, ?_⟩
        have hsc := card_le_card hsub
        rw [card_insert_of_notMem hk₀n, hxc] at hsc; exact hsc
  rcases hstep n le_rfl with ⟨v, hvP, hvc⟩
  have hcard : (activeSet X v).card = n := le_antisymm (hgp.2.1 v) hvc
  exact ⟨v, (isPolytopeVertex_iff_activeSet_card hgp v).mpr ⟨hvP, hcard⟩⟩

private lemma exists_reachable_argmax_vertex {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X))
    (u : polytopeVertices (hPoly X)) (c : Fin n → ℝ) :
    ∃ ustar : polytopeVertices (hPoly X),
      (polytopeSkeleton (hPoly X)).Reachable u ustar ∧
        ∀ x ∈ hPoly X, dot c x ≤ dot c ustar.1 := by
  let _ : Fintype (polytopeVertices (hPoly X)) :=
    (finite_and_vertexCount_le_choose hgp).1.fintype
  have := Classical.decEq (polytopeVertices (hPoly X))
  let R : Finset (polytopeVertices (hPoly X)) :=
    (toFinite {w : polytopeVertices (hPoly X) |
      (polytopeSkeleton (hPoly X)).Reachable u w}).toFinset
  have hRne : R.Nonempty := ⟨u, by simp [R]⟩
  obtain ⟨ustar, huR, humax⟩ := R.exists_max_image (fun w => dot c w.1) hRne
  have hreach : (polytopeSkeleton (hPoly X)).Reachable u ustar := by simpa [R] using huR
  refine ⟨ustar, hreach, vertex_local_max_is_global_max hn hgp hbdd ustar.2 c ?_⟩
  intro w hw
  let wv : polytopeVertices (hPoly X) := ⟨w, hw.2.1⟩
  have hwR : wv ∈ R := by
    have hr : (polytopeSkeleton (hPoly X)).Reachable u wv :=
      hreach.trans (SimpleGraph.Adj.reachable hw)
    simpa [R] using hr
  exact humax wv hwR

private lemma exists_separating_functional {n : ℕ} {S : Finset (Fin n → ℝ)} :
    ∃ c : Fin n → ℝ, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot c u ≠ dot c v := by
  have := Classical.decEq (Fin n → ℝ)
  let pairs : Finset ((Fin n → ℝ) × (Fin n → ℝ)) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let curve : ℝ → Fin n → ℝ := fun t k => t ^ (k.1 : ℕ)
  have hfin_bad : ∀ p ∈ pairs, {t : ℝ | dot (curve t) (p.1 - p.2) = 0}.Finite := by
    intro p hp
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hp).2
    let Q : Polynomial ℝ := ∑ k : Fin n, Polynomial.C (p.1 k - p.2 k) * Polynomial.X ^ (k.1 : ℕ)
    have hQne : Q ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, p.1 k₀ - p.2 k₀ ≠ 0 := by
        by_contra hall
        apply hne; ext k; exact Classical.not_not.mp fun h => hall ⟨k, h⟩
      intro hQ0
      have hcoeff := congr_arg (fun P : Polynomial ℝ => P.coeff k₀.1) hQ0
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow] at hcoeff
      have hcoeff0 : (∑ k : Fin n, (p.1 k - p.2 k) * if k₀.1 = k.1 then (1 : ℝ) else 0) = 0 := by
        simpa using hcoeff
      rw [Finset.sum_eq_single k₀] at hcoeff0
      · exact hk₀ (by simpa using hcoeff0)
      · intro k _ hk; simp [Fin.val_ne_of_ne hk.symm]
      · intro h; exact False.elim (h (Finset.mem_univ k₀))
    refine Q.roots.toFinset.finite_toSet.subset fun t ht => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
    have heval : Q.eval t = dot (curve t) (p.1 - p.2) := by
      simp [Q, Polynomial.eval_finsetSum, dot, curve, mul_comm]
    exact heval.trans ht
  have hunion : (⋃ p ∈ pairs, {t : ℝ | dot (curve t) (p.1 - p.2) = 0}).Finite :=
    pairs.finite_toSet.biUnion hfin_bad
  obtain ⟨t₀, ht₀⟩ := hunion.exists_notMem
  refine ⟨curve t₀, fun u hu v hv huv heq => ht₀ ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨(u, v),
    mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩, ?_⟩
  change dot (curve t₀) (u - v) = 0
  rw [dot_comm, dot_sub_left, dot_comm u, dot_comm v, heq, sub_self]

private lemma skeleton_connected_of_bounded {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 1 ≤ n) (hgp : PolytopeGP X) (hbdd : Bornology.IsBounded (hPoly X)) :
    (polytopeSkeleton (hPoly X)).Connected := by
  have hfin := (finite_and_vertexCount_le_choose hgp).1
  have hne := exists_vertex_of_bounded hn hgp hbdd
  obtain ⟨c, hc⟩ := exists_separating_functional (S := hfin.toFinset)
  refine { preconnected := fun u v => ?_, nonempty := hne.to_subtype }
  obtain ⟨u₁, hru₁, hmax₁⟩ := exists_reachable_argmax_vertex hn hgp hbdd u c
  obtain ⟨v₁, hrv₁, hmax₂⟩ := exists_reachable_argmax_vertex hn hgp hbdd v c
  have heq : u₁ = v₁ := by
    by_contra hne'
    have h1 := hmax₁ v₁.1 v₁.2.1
    have h2 := hmax₂ u₁.1 u₁.2.1
    exact hc u₁.1 (hfin.mem_toFinset.mpr u₁.2) v₁.1 (hfin.mem_toFinset.mpr v₁.2)
      (Subtype.coe_ne_coe.mpr hne') (le_antisymm h2 h1)
  rw [← heq] at hrv₁; exact hru₁.trans hrv₁.symm

private lemma shell_diameter_lower_bound {n N : ℕ} {X : Fin N → Fin n → ℝ}
    (hn : 2 ≤ n) (hgp : PolytopeGP X) {ρm ρp : ℝ} (hρm : 0 < ρm) (hρlt : ρm < ρp)
    (hinner : ∀ i : Fin N, eNorm (X i) ≤ 1 / ρm)
    (houter : ∀ x ∈ hPoly X, eNorm x ≤ ρp) :
    Bornology.IsBounded (hPoly X) ∧ ∃ u v : polytopeVertices (hPoly X),
        (polytopeSkeleton (hPoly X)).Reachable u v ∧ 1 / sqrt ((ρp / ρm) ^ 2 - 1) ≤
            (((polytopeSkeleton (hPoly X)).dist u v : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hρp : 0 < ρp := hρm.trans hρlt
  have hbdd : Bornology.IsBounded (hPoly X) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨ρp, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hρp.le).mpr fun k => ?_
    have hk : x k ^ 2 ≤ normSq x :=
      single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ k)
    have h1 : |x k| ≤ eNorm x := by rw [← Real.sqrt_sq_eq_abs]; exact sqrt_le_sqrt hk
    exact h1.trans (houter x hx)
  have hedge_len : ∀ a b : Fin n → ℝ, IsPolytopeEdge (hPoly X) a b →
      eNorm (a - b) ≤ 2 * sqrt (ρp ^ 2 - ρm ^ 2) := by
    intro a b hab
    have haP : a ∈ hPoly X := hab.1.1
    have hbP : b ∈ hPoly X := hab.2.1.1
    let m : Fin n → ℝ := (1 / 2 : ℝ) • (a + b)
    have hcard_inter : (activeSet X a ∩ activeSet X b).card = n - 1 :=
      ((isPolytopeEdge_iff_activeSet_inter hn1 hgp hab.1 hab.2.1).mp hab).2
    have hpos : 0 < (activeSet X a ∩ activeSet X b).card := by omega
    rcases card_pos.mp hpos with ⟨i, hi⟩
    rcases Finset.mem_inter.mp hi with ⟨hia, hib⟩
    have hmi : dot m (X i) = 1 := by
      change dot ((1 / 2 : ℝ) • (a + b)) (X i) = 1
      rw [dot_smul_left, dot_add_left, mem_activeSet.mp hia, mem_activeSet.mp hib]; ring
    have hm_norm : ρm ≤ eNorm m := by
      have hcs := dot_le_euclidNorm_mul m (X i)
      rw [hmi] at hcs
      have hmul : 1 ≤ eNorm m * (1 / ρm) :=
        hcs.trans (mul_le_mul_of_nonneg_left (hinner i) (euclidNorm_nonneg m))
      rwa [mul_one_div, one_le_div hρm] at hmul
    have hpar := euclidNormSq_parallelogram a b
    have ha_sq : normSq a ≤ ρp ^ 2 := by
      rw [← euclidNorm_sq]; nlinarith [houter a haP, euclidNorm_nonneg a]
    have hb_sq : normSq b ≤ ρp ^ 2 := by
      rw [← euclidNorm_sq]; nlinarith [houter b hbP, euclidNorm_nonneg b]
    have hm_sq : ρm ^ 2 ≤ normSq m := by
      rw [← euclidNorm_sq]; nlinarith [hm_norm, euclidNorm_nonneg m]
    have hdiff_sq : normSq (a - b) ≤ (2 * sqrt (ρp ^ 2 - ρm ^ 2)) ^ 2 := by
      rw [mul_pow, sq_sqrt (by nlinarith)]; linarith
    exact sqrt_le_iff.mpr ⟨by positivity, hdiff_sq⟩
  have hconn := skeleton_connected_of_bounded hn1 hgp hbdd
  let e0 : Fin n → ℝ := fun k => if k = ⟨0, hn1⟩ then 1 else 0
  have he0_norm : eNorm e0 = 1 := by simp [eNorm, normSq, e0]
  have hpos_in : ρm • e0 ∈ hPoly X := fun i => by
    have hcs := dot_le_euclidNorm_mul e0 (X i)
    rw [he0_norm, one_mul] at hcs; rw [dot_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (hcs.trans (hinner i)) hρm.le
    have h2 : ρm * (1 / ρm) = 1 := mul_one_div_cancel hρm.ne'
    linarith
  have hneg_in : (-ρm) • e0 ∈ hPoly X := fun i => by
    have hcs := abs_dot_le_euclidNorm_mul e0 (X i)
    rw [he0_norm, one_mul] at hcs; rw [dot_smul_left]
    have h1 : -dot e0 (X i) ≤ 1 / ρm := (neg_le_abs _).trans (hcs.trans (hinner i))
    have h2 := mul_le_mul_of_nonneg_left h1 hρm.le
    have h3 : ρm * (1 / ρm) = 1 := mul_one_div_cancel hρm.ne'
    linarith
  have hneV : Nonempty (polytopeVertices (hPoly X)) := hconn.nonempty
  obtain ⟨u₀⟩ := hneV
  obtain ⟨u, _, humax⟩ := exists_reachable_argmax_vertex hn1 hgp hbdd u₀ e0
  obtain ⟨v, _, hvmax⟩ := exists_reachable_argmax_vertex hn1 hgp hbdd u₀ (-e0)
  have hu_ge : ρm ≤ u.1 ⟨0, hn1⟩ := by
    have h := humax (ρm • e0) hpos_in
    simpa [dot, e0] using h
  have hv_le : v.1 ⟨0, hn1⟩ ≤ -ρm := by
    have h := hvmax ((-ρm) • e0) hneg_in
    simp [dot, e0] at h; linarith
  have huv_norm : 2 * ρm ≤ eNorm (u.1 - v.1) := by
    have h0 : 2 * ρm ≤ u.1 ⟨0, hn1⟩ - v.1 ⟨0, hn1⟩ := by linarith
    let k0 : Fin n := ⟨0, hn1⟩
    have hsq : (2 * ρm) ^ 2 ≤ normSq (u.1 - v.1) := by
      calc (2 * ρm) ^ 2 ≤ (u.1 k0 - v.1 k0) ^ 2 := by nlinarith
        _ ≤ normSq (u.1 - v.1) :=
          single_le_sum (f := fun k : Fin n => (u.1 k - v.1 k) ^ 2)
            (fun k _ => sq_nonneg (u.1 k - v.1 k)) (Finset.mem_univ k0)
    exact le_sqrt_of_sq_le hsq
  have hreach : (polytopeSkeleton (hPoly X)).Reachable u v := hconn.preconnected u v
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hwalk_len : ∀ {x y : polytopeVertices (hPoly X)}
      (q : (polytopeSkeleton (hPoly X)).Walk x y),
      eNorm (x.1 - y.1) ≤ (q.length : ℝ) * (2 * sqrt (ρp ^ 2 - ρm ^ 2)) := by
    intro x y q
    induction q with
    | nil => simp [eNorm, normSq]
    | @cons a b c hadj r ih =>
      calc eNorm (a.1 - c.1)
          ≤ eNorm (a.1 - b.1) + eNorm (b.1 - c.1) := euclidNorm_sub_le a.1 b.1 c.1
        _ ≤ 2 * sqrt (ρp ^ 2 - ρm ^ 2) + (r.length : ℝ) * (2 * sqrt (ρp ^ 2 - ρm ^ 2)) :=
            add_le_add (hedge_len a.1 b.1 hadj) ih
        _ = ((r.length + 1 : ℕ) : ℝ) * (2 * sqrt (ρp ^ 2 - ρm ^ 2)) := by push_cast; ring
  have htot : 2 * ρm ≤ (((polytopeSkeleton (hPoly X)).dist u v : ℕ) : ℝ) *
        (2 * sqrt (ρp ^ 2 - ρm ^ 2)) := by
    simpa [hp] using huv_norm.trans (hwalk_len p)
  refine ⟨hbdd, u, v, hreach, ?_⟩
  have hdiff_pos : 0 < ρp ^ 2 - ρm ^ 2 := by nlinarith
  have hrad_pos : 0 < sqrt ((ρp / ρm) ^ 2 - 1) := by
    apply sqrt_pos.mpr
    have : 1 < ρp / ρm := (one_lt_div hρm).mpr hρlt
    nlinarith
  have hrad_eq : sqrt (ρp ^ 2 - ρm ^ 2) = ρm * sqrt ((ρp / ρm) ^ 2 - 1) := by
    have : ρp ^ 2 - ρm ^ 2 = ρm ^ 2 * ((ρp / ρm) ^ 2 - 1) := by field_simp
    rw [this, sqrt_mul (sq_nonneg ρm), sqrt_sq hρm.le]
  rw [hrad_eq] at htot; rw [div_le_iff₀ hrad_pos]; nlinarith

private noncomputable def gaussVec (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

private lemma isProb_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

private lemma isProb_gMeas (n N : ℕ) :
    IsProbabilityMeasure (gMeas n N) := by
  unfold gMeas gaussianHalfspaceMeasure; infer_instance

private lemma real_univ_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  simp [Measure.real]

private lemma gaussianHalfspace_eq_pi (n N : ℕ) :
    gMeas n N = Measure.pi (fun _ : Fin N => gaussVec n) := rfl

private noncomputable def stdGaussianVecDensity (n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ k : Fin n, gaussianPDF 0 1 (x k)

private lemma stdGaussianVec_eq_withDensity (n : ℕ) :
    gaussVec n = (volume : Measure (Fin n → ℝ)).withDensity (stdGaussianVecDensity n) := by
  have h1 : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  symm
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hset : (Set.univ.pi s).indicator (stdGaussianVecDensity n) =
      fun x : Fin n → ℝ => ∏ k : Fin n, (s k).indicator (gaussianPDF 0 1) (x k) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, stdGaussianVecDensity]
      exact Finset.prod_congr rfl fun k _ =>
        (Set.indicator_of_mem (hx k (Set.mem_univ k)) _).symm
    · rw [Set.indicator_of_notMem hx]
      have hex : ∃ k : Fin n, x k ∉ s k := by
        by_contra hall
        exact hx fun k _ => Classical.not_not.mp fun h => hall ⟨k, h⟩
      rcases hex with ⟨k₀, hk₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)).symm
  have hprod_lint : ∀ (m : ℕ) (f : Fin m → ℝ → ℝ≥0∞), (∀ k, Measurable (f k)) →
      ∫⁻ x : Fin m → ℝ, ∏ k : Fin m, f k (x k) ∂(Measure.pi fun _ => (volume : Measure ℝ)) =
        ∏ k : Fin m, ∫⁻ t : ℝ, f k t ∂volume := by
    intro m
    induction m with
    | zero => intro f _; simp
    | succ m ih =>
      intro f hf
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0).symm
      have hfm : Measurable (fun x : Fin (m + 1) → ℝ => ∏ k : Fin (m + 1), f k (x k)) :=
        Finset.measurable_prod _ fun k _ => (hf k).comp (measurable_pi_apply k)
      rw [← hmp.map_eq, lintegral_map hfm hmp.measurable]
      have hfn : ∀ p : ℝ × (Fin m → ℝ),
          (∏ k : Fin (m + 1), f k ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p k)) =
          f 0 p.1 * ∏ k : Fin m, f k.succ (p.2 k) := fun p => by
        rw [Fin.prod_univ_succ]; simp
      simp_rw [hfn]
      have hgm : Measurable (fun y : Fin m → ℝ => ∏ k : Fin m, f k.succ (y k)) :=
        Finset.measurable_prod _ fun k _ => (hf k.succ).comp (measurable_pi_apply k)
      change ∫⁻ p : ℝ × (Fin m → ℝ), f 0 p.1 * (fun y => ∏ k : Fin m, f k.succ (y k)) p.2 ∂_ = _
      rw [lintegral_prod_mul (hf 0).aemeasurable hgm.aemeasurable,
        ih (fun k => f k.succ) (fun k => hf k.succ), Fin.prod_univ_succ]
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) :=
    rfl
  rw [hset, hvol, hprod_lint n _ (fun k => (measurable_gaussianPDF 0 1).indicator (hs k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [lintegral_indicator (hs k), ← withDensity_apply _ (hs k), ← h1]

private lemma stdGaussianVecDensity_eq (n : ℕ) (x : Fin n → ℝ) : stdGaussianVecDensity n x =
      ENNReal.ofReal ((sqrt (2 * Real.pi))⁻¹ ^ n * exp (-normSq x / 2)) := by
  simp only [stdGaussianVecDensity, gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2; simp only [normSq, neg_div, Finset.sum_div, Finset.sum_neg_distrib]

private def IsOrthMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : Prop := U.transpose * U = 1

private lemma isOrthMatrix_mul_transpose {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) : U * U.transpose = 1 :=
  mul_eq_one_comm.mpr hU

private lemma isOrthMatrix_transpose {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) : IsOrthMatrix U.transpose := by
  unfold IsOrthMatrix; rw [Matrix.transpose_transpose]; exact isOrthMatrix_mul_transpose hU

private lemma isOrthMatrix_abs_det {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) : |U.det| = 1 := by
  have h : U.det * U.det = 1 := by
    have := congr_arg Matrix.det hU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  rcases mul_self_eq_one_iff.mp h with h1 | h1 <;> simp [h1]

private lemma isOrthMatrix_dot {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) (x y : Fin n → ℝ) :
    dot (U.mulVec x) (U.mulVec y) = dot x y := by
  change dotProduct (U.mulVec x) (U.mulVec y) = dotProduct x y
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]

private lemma isOrthMatrix_euclidNormSq {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) (x : Fin n → ℝ) :
    normSq (U.mulVec x) = normSq x := by
  rw [euclidNormSq_eq_dot, euclidNormSq_eq_dot, isOrthMatrix_dot hU]

private def orthLinearEquiv {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := U.mulVec
  map_add' := Matrix.mulVec_add U
  map_smul' c x := by simp [Matrix.mulVec_smul]
  invFun := U.transpose.mulVec
  left_inv x := by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  right_inv x := by rw [Matrix.mulVec_mulVec, isOrthMatrix_mul_transpose hU, Matrix.one_mulVec]

private lemma measurePreserving_orth_stdGaussianVec {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) :
    MeasurePreserving U.mulVec (gaussVec n) (gaussVec n) := by
  let L := orthLinearEquiv hU
  have hmeas : Measurable U.mulVec := L.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  have hdet_symm : |(LinearMap.det L.symm.toLinearMap : ℝ)| = 1 := by
    have heq : L.symm.toLinearMap = Matrix.toLin' U.transpose := rfl
    rw [heq, LinearMap.det_toLin', isOrthMatrix_abs_det (isOrthMatrix_transpose hU)]
  have hvol_map : Measure.map U.mulVec (volume : Measure (Fin n → ℝ)) = volume := by
    ext s hs; rw [Measure.map_apply hmeas hs]
    change volume (L ⁻¹' s) = volume s
    rw [Measure.addHaar_preimage_linearEquiv volume L s, hdet_symm, ENNReal.ofReal_one, one_mul]
  ext s hs
  rw [Measure.map_apply hmeas hs, stdGaussianVec_eq_withDensity,
    withDensity_apply _ hs, withDensity_apply _ (hmeas hs)]
  have hdens : ∀ x : Fin n → ℝ, stdGaussianVecDensity n (U.mulVec x) =
      stdGaussianVecDensity n x := fun x => by
    rw [stdGaussianVecDensity_eq, stdGaussianVecDensity_eq, isOrthMatrix_euclidNormSq hU]
  rw [← lintegral_indicator (hmeas hs), ← lintegral_indicator hs]
  have hcomp : (U.mulVec ⁻¹' s).indicator (stdGaussianVecDensity n) =
      fun x => s.indicator (stdGaussianVecDensity n) (U.mulVec x) := by
    ext x
    by_cases hx : U.mulVec x ∈ s <;> simp [hx, hdens x]
  have hdm : Measurable (s.indicator (stdGaussianVecDensity n)) :=
    (Finset.measurable_prod _ fun k _ =>
      (measurable_gaussianPDF 0 1).comp (measurable_pi_apply k)).indicator hs
  rw [hcomp, ← lintegral_map hdm hmeas, hvol_map]

private lemma measurePreserving_pi_coord {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [SigmaFinite ν] {f : ι → α → β}
    (hf : ∀ i : ι, MeasurePreserving (f i) μ ν) :
    MeasurePreserving (fun (X : ι → α) i => f i (X i))
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => ν) := by
  have hm : Measurable (fun (X : ι → α) i => f i (X i)) :=
    measurable_pi_lambda _ fun i => (hf i).measurable.comp (measurable_pi_apply i)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (X : ι → α) i => f i (X i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => f i ⁻¹' s i := by ext X; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (hf i).measure_preimage (hs i).nullMeasurableSet

private lemma measurePreserving_rowOrth {n N : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthMatrix U) :
    MeasurePreserving (fun X : Fin N → Fin n → ℝ => fun i => U.mulVec (X i))
      (gMeas n N) (gMeas n N) := by
  let _ := isProb_gaussVec n
  exact measurePreserving_pi_coord fun _ => measurePreserving_orth_stdGaussianVec hU

private lemma measurePreserving_leftOrth {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthMatrix Q) :
    MeasurePreserving (fun X : Fin n → Fin n → ℝ => fun i k => ∑ j : Fin n, Q i j * X j k)
      (gMeas n n) (gMeas n n) := by
  let _ := isProb_gaussVec n
  let μflat : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ : Fin n × Fin n => gaussianReal 0 1
  let eC : (Fin n × Fin n → ℝ) ≃ᵐ (Fin n → Fin n → ℝ) := MeasurableEquiv.curry (Fin n) (Fin n) ℝ
  have hmpC : MeasurePreserving eC μflat (gMeas n n) := by
    refine ⟨eC.measurable, ?_⟩
    have hinv : Measure.map eC.symm (gMeas n n) = μflat := by
      refine (Measure.pi_eq fun t ht => ?_).symm
      rw [Measure.map_apply eC.symm.measurable (MeasurableSet.univ_pi ht)]
      have hpre : eC.symm ⁻¹' Set.univ.pi t =
          Set.univ.pi fun i => Set.univ.pi fun k => t (i, k) := by
        ext X; simp [eC, MeasurableEquiv.curry, Set.mem_pi]
      rw [hpre, gaussianHalfspace_eq_pi, Measure.pi_pi]
      simp_rw [gaussVec, Measure.pi_pi]
      exact (Fintype.prod_prod_type fun p => gaussianReal 0 1 (t p)).symm
    rw [← hinv, Measure.map_map eC.measurable eC.symm.measurable]
    have hid : (eC ∘ eC.symm : (Fin n → Fin n → ℝ) → _) = id := funext eC.apply_symm_apply
    rw [hid, Measure.map_id]
  let swapF : (Fin n × Fin n → ℝ) → (Fin n × Fin n → ℝ) := fun f p => f p.swap
  have hmpSwap : MeasurePreserving swapF μflat μflat := by
    have hm : Measurable swapF := measurable_pi_lambda _ fun p => measurable_pi_apply p.swap
    refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
    have hpre : swapF ⁻¹' Set.univ.pi t = Set.univ.pi fun p => t p.swap := by
      ext f; simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, swapF]
      exact ⟨fun h p => h p.swap, fun h p => h p.swap⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  let tr : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun X i k => X k i
  have htr_eq : tr = eC ∘ swapF ∘ eC.symm := rfl
  have htr : MeasurePreserving tr (gMeas n n) (gMeas n n) :=
    htr_eq ▸ hmpC.comp (hmpSwap.comp (hmpC.symm eC))
  exact (htr.comp (measurePreserving_rowOrth hQ)).comp htr

private lemma exists_orthMatrix_row_eq {n : ℕ} (k₀ : Fin n) {u : Fin n → ℝ}
    (hu : normSq u = 1) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, IsOrthMatrix U ∧ (∀ k : Fin n, U k₀ k = u k) ∧
      U.mulVec u = Pi.single k₀ 1 := by
  let e : Fin n → ℝ := Pi.single k₀ 1
  have he : dot e e = 1 := by simp [dot, e, Pi.single_apply]
  have hu' : dot u u = 1 := euclidNormSq_eq_dot u ▸ hu
  by_cases heq : u = e
  · subst heq
    refine ⟨1, by simp [IsOrthMatrix], fun k => by
        by_cases hk : k = k₀
        · subst hk; simp [e]
        · simp [e, hk, Ne.symm hk],
      Matrix.one_mulVec e⟩
  · let w : Fin n → ℝ := u - e
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr heq
    have hww_pos : 0 < dot w w :=
      lt_of_le_of_ne (dot_self_nonneg w) (fun h => hw_ne (dot_self_eq_zero.mp h.symm))
    have hww_eq : dot w w = 2 * (1 - dot u e) := by
      have : dot w w = dot u u + dot e e - 2 * dot u e := by
        simp only [w, dot, Pi.sub_apply]
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by ring
      rw [this, hu', he]; ring
    let H : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - 2 / dot w w * (w i * w j)
    have hsymm : H.transpose = H := by ext i j; simp [H, eq_comm, mul_comm (w j) (w i)]
    have hmul : ∀ x : Fin n → ℝ, H.mulVec x = x - (2 * dot w x / dot w w) • w := by
      intro x; ext i
      simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, sub_mul, sum_sub_distrib]
      have h1 : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * x j = x i := by simp
      have h2 : ∑ j : Fin n, 2 / dot w w * (w i * w j) * x j = 2 * dot w x / dot w w * w i := by
        simp only [dot, div_eq_mul_inv, sum_mul, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [h1, h2]
    have hHH : ∀ x : Fin n → ℝ, H.mulVec (H.mulVec x) = x := by
      intro x
      rw [hmul, hmul]
      have hd : dot w (x - (2 * dot w x / dot w w) • w) =
          dot w x - 2 * dot w x / dot w w * dot w w := by
        rw [dot_comm w, dot_sub_left, dot_smul_left, dot_comm x w]
      rw [hd]
      have hc : 2 * (dot w x - 2 * dot w x / dot w w * dot w w) / dot w w =
          -(2 * dot w x / dot w w) := by
        have hne := hww_pos.ne'; field_simp [hne]; ring
      rw [hc]; ext i; simp
    have hHorth : IsOrthMatrix H := by
      unfold IsOrthMatrix; rw [hsymm]
      refine Matrix.ext_of_mulVec_single fun j => ?_
      rw [← Matrix.mulVec_mulVec, hHH, Matrix.one_mulVec]
    have hHu : H.mulVec u = e := by
      rw [hmul]
      have hwu : dot w u = (dot w w) / 2 := by
        change dot (u - e) u = _; rw [dot_sub_left, hu', dot_comm e u]; linarith
      have hc : 2 * dot w u / dot w w = 1 := by rw [hwu]; have hne := hww_pos.ne'; field_simp [hne]
      rw [hc, one_smul]; simp [w]
    have hHe : H.mulVec e = u := by
      have := hHH u; rwa [hHu] at this
    refine ⟨H, hHorth, fun k => ?_, hHu⟩
    have := congr_fun hHe k
    have hcol : (H.mulVec e) k = H k k₀ := by simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
    have hhk : H k k₀ = H k₀ k := by
      have := congr_fun (congr_fun hsymm k₀) k; simpa using this
    linarith

private lemma map_dot_stdGaussianVec {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ}
    (hu : normSq u = 1) :
    Measure.map (fun x : Fin n → ℝ => dot u x) (gaussVec n) = gaussianReal 0 1 := by
  let k₀ : Fin n := ⟨0, hn⟩
  obtain ⟨U, hU, hrow, _⟩ := exists_orthMatrix_row_eq k₀ hu
  have hmp_proj : MeasurePreserving (fun y : Fin n → ℝ => y k₀)
      (gaussVec n) (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) k₀
  have hmp := hmp_proj.comp (measurePreserving_orth_stdGaussianVec hU)
  have hfn : ((fun y : Fin n → ℝ => y k₀) ∘ U.mulVec) = fun x : Fin n → ℝ => dot u x := by
    ext x; simp [Function.comp, Matrix.mulVec, dotProduct, dot, hrow]
  rw [← hfn]; exact hmp.map_eq

private lemma prob_dot_le_eq_stdNormalCDF {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ}
    (hu : normSq u = 1) (h : ℝ) :
    gaussVec n {x : Fin n → ℝ | dot u x ≤ h} = ENNReal.ofReal (stdNormalCDF h) := by
  have hm : Measurable (fun x : Fin n → ℝ => dot u x) :=
    Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  have heq : {x : Fin n → ℝ | dot u x ≤ h} = (fun x => dot u x) ⁻¹' Iic h := rfl
  rw [heq, ← Measure.map_apply hm measurableSet_Iic, map_dot_stdGaussianVec hn hu,
    stdNormalCDF, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma stdGaussianVec_hyperplane_null {n : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) (a : ℝ) :
    gaussVec n {x : Fin n → ℝ | dot c x = a} = 0 := by
  have hn : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; exact hc (funext fun k => Fin.elim0 k)
  have hnsq : 0 < normSq c := lt_of_le_of_ne (euclidNormSq_nonneg c)
      (fun h => hc (dot_self_eq_zero.mp (euclidNormSq_eq_dot c ▸ h.symm)))
  have hnorm : 0 < eNorm c := sqrt_pos.mpr hnsq
  let u : Fin n → ℝ := (1 / eNorm c) • c
  have hu : normSq u = 1 := by
    simp only [normSq, u, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    change (1 / eNorm c) ^ 2 * normSq c = 1
    rw [one_div, inv_pow, euclidNorm_sq, inv_mul_cancel₀ hnsq.ne']
  have hset : {x : Fin n → ℝ | dot c x = a} =
      (fun x : Fin n → ℝ => dot u x) ⁻¹' {a / eNorm c} := by
    ext x
    change dot c x = a ↔ dot u x = a / eNorm c; simp only [u, dot_smul_left, one_div]
    rw [div_eq_inv_mul]
    exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ (inv_ne_zero hnorm.ne') h⟩
  have hm : Measurable (fun x : Fin n → ℝ => dot u x) :=
    Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  rw [hset, ← Measure.map_apply hm (measurableSet_singleton _), map_dot_stdGaussianVec hn hu,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton _),
    setLIntegral_measure_zero _ _ Real.volume_singleton]

private lemma stdGaussianVec_proper_submodule_null {n : ℕ}
    {W : Submodule ℝ (Fin n → ℝ)} (hW : W ≠ ⊤) :
    gaussVec n (W : Set (Fin n → ℝ)) = 0 := by
  let iso : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let WE : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map iso.toLinearMap
  have hne : WE ≠ ⊤ := fun h => hW <| by
    rw [Submodule.eq_top_iff']
    intro x
    have : iso x ∈ WE := h ▸ Submodule.mem_top
    rcases this with ⟨y, hy, hyx⟩
    exact iso.injective hyx ▸ hy
  have horth : WEᗮ ≠ ⊥ := fun hb => by
    have := Submodule.orthogonal_orthogonal WE
    rw [hb, Submodule.bot_orthogonal_eq_top] at this; exact hne this.symm
  rcases Submodule.exists_mem_ne_zero_of_ne_bot horth with ⟨v, hv, hv0⟩
  let c : Fin n → ℝ := iso.symm v
  have hc : c ≠ 0 := fun h => hv0 (by simpa [c] using congr_arg iso h)
  refine measure_mono_null (fun x hx => ?_) (stdGaussianVec_hyperplane_null hc 0)
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (iso x) v = 0 :=
    (Submodule.mem_orthogonal WE v).mp hv _ ⟨x, hx, rfl⟩
  rw [PiLp.inner_apply] at hinner
  change dot c x = 0; simpa [dot, c, iso] using hinner

private lemma gaussianHalfspace_fiber_null {n N : ℕ} {A : Set (Fin N → Fin n → ℝ)}
    (hA : MeasurableSet A) (i₀ : Fin N)
    (hfiber : ∀ X : Fin N → Fin n → ℝ,
      gaussVec n {y : Fin n → ℝ | Function.update X i₀ y ∈ A} = 0) :
    gMeas n N A = 0 := by
  let _ := isProb_gaussVec n
  let rest := {j : Fin N // j ≠ i₀}
  let e : ((Fin n → ℝ) × (rest → Fin n → ℝ)) ≃ᵐ (Fin N → Fin n → ℝ) :=
    { toFun := fun p j => if hj : j = i₀ then p.1 else p.2 ⟨j, hj⟩
      invFun := fun X => (X i₀, fun j => X j.1)
      left_inv := fun ⟨y, r⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun X => funext fun j => by by_cases hj : j = i₀ <;> simp [hj]
      measurable_toFun := measurable_pi_lambda _ fun j => by
        change Measurable fun p : (Fin n → ℝ) × (rest → Fin n → ℝ) =>
          if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
        by_cases hj : j = i₀
        · simp_rw [dif_pos hj]; exact measurable_fst
        · simp_rw [dif_neg hj]; exact (measurable_pi_apply (⟨j, hj⟩ : rest)).comp measurable_snd
      measurable_invFun := Measurable.prod (measurable_pi_apply i₀)
        (measurable_pi_lambda _ fun j => measurable_pi_apply j.1) }
  have hmp : MeasurePreserving e
      ((gaussVec n).prod (Measure.pi fun _ : rest => gaussVec n))
      (gMeas n N) := by
    refine ⟨e.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s = s i₀ ×ˢ (Set.univ.pi fun j : rest => s j.1) := by
      ext ⟨y, r⟩
      simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, e,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      refine ⟨fun h => ⟨by simpa using h i₀, fun ⟨j, hj⟩ => by simpa [hj] using h j⟩,
        fun ⟨h0, hr⟩ j => by
          by_cases hj : j = i₀
          · subst hj; simpa using h0
          · simpa [hj] using hr ⟨j, hj⟩⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    change gaussVec n (s i₀) * ∏ j : rest, gaussVec n (s j.1) =
      ∏ j : Fin N, gaussVec n (s j)
    rw [← mul_prod_erase Finset.univ (fun j : Fin N => gaussVec n (s j))
      (Finset.mem_univ i₀)]; congr 1
    rw [← prod_coe_sort (Finset.univ.erase i₀)]
    exact Fintype.prod_equiv
      { toFun := fun j => ⟨j.1, mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        invFun := fun j => ⟨j.1, (mem_erase.mp j.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  rw [← hmp.measure_preimage hA.nullMeasurableSet, Measure.prod_apply_symm (e.measurable hA)]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right (e.measurable hA))).mpr
    (Eventually.of_forall fun r => ?_)
  let Xr : Fin N → Fin n → ℝ := e (0, r)
  have hset : (fun y : Fin n → ℝ => (y, r)) ⁻¹' (e ⁻¹' A) = {y | Function.update Xr i₀ y ∈ A} := by
    ext y
    have : e (y, r) = Function.update Xr i₀ y := by
      ext j; by_cases hj : j = i₀ <;> simp [e, Xr, Function.update, hj]
    change e (y, r) ∈ A ↔ Function.update Xr i₀ y ∈ A; rw [this]
  change gaussVec n ((fun y : Fin n → ℝ => (y, r)) ⁻¹' (e ⁻¹' A)) = 0
  rw [hset]; exact hfiber Xr

private lemma ae_linearIndependent_subset (n N : ℕ) :
    ∀ (I : Finset (Fin N)), I.card ≤ n → gMeas n N
        {X : Fin N → Fin n → ℝ | ¬ LinearIndependent ℝ (fun i : I => X i.1)} = 0 := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _
    convert measure_empty (μ := gMeas n N)
    ext X
    let E0 : Finset (Fin N) := ∅
    change ¬ LinearIndependent ℝ (fun i : E0 => X i.1) ↔ False
    have _ : IsEmpty E0 := ⟨fun i => Finset.notMem_empty i.1 i.2⟩
    exact iff_false_intro (not_not_intro
      (linearIndependent_empty_type (ι := E0) (R := ℝ) (v := fun i : E0 => X i.1)))
  | @insert i₀ J hi₀ ih =>
    intro hcard
    have hJc : J.card < n := by rw [card_insert_of_notMem hi₀] at hcard; omega
    let badJ : Set (Fin N → Fin n → ℝ) := {X | ¬ LinearIndependent ℝ (fun i : J => X i.1)}
    let badSpan : Set (Fin N → Fin n → ℝ) := {X | LinearIndependent ℝ (fun i : J => X i.1) ∧
        X i₀ ∈ Submodule.span ℝ (range fun i : J => X i.1)}
    have hsub : {X : Fin N → Fin n → ℝ |
        ¬ LinearIndependent ℝ (fun i : (insert i₀ J : Finset (Fin N)) => X i.1)} ⊆
        badJ ∪ badSpan := by
      intro X hX
      by_cases hJ : LinearIndependent ℝ (fun i : J => X i.1)
      · right; refine ⟨hJ, ?_⟩
        by_contra hns
        apply hX
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hcs : ∑ i : (insert i₀ J : Finset (Fin N)), a i • X i.1 =
            a ⟨i₀, Finset.mem_insert_self i₀ J⟩ • X i₀ +
            ∑ j : J, a ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • X j.1 := by
          let f : Fin N → Fin n → ℝ := fun k =>
            if hk : k ∈ insert i₀ J then a ⟨k, hk⟩ • X k else 0
          have h1 : ∑ i : (insert i₀ J : Finset (Fin N)), a i • X i.1 = ∑ k ∈ insert i₀ J, f k := by
            rw [← sum_coe_sort (insert i₀ J) f]
            exact sum_congr rfl fun i _ => by simp only [f, i.2, ↓reduceDIte]
          rw [h1, Finset.sum_insert hi₀]; congr 1
          · simp [f]
          · rw [← sum_coe_sort J f]
            exact sum_congr rfl fun j _ => by
              simp only [f, Finset.mem_insert_of_mem j.2, ↓reduceDIte]
        rw [hcs] at ha
        have ha0 : a ⟨i₀, Finset.mem_insert_self i₀ J⟩ = 0 := by
          by_contra hc
          apply hns
          have hx0 : X i₀ = ∑ j : J,
              (-(a ⟨j.1, Finset.mem_insert_of_mem j.2⟩ / a ⟨i₀, Finset.mem_insert_self i₀ J⟩)) •
                X j.1 := by
            ext k
            have hk := congr_fun ha k
            simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
              Pi.zero_apply] at hk ⊢
            have hsum : ∑ j : J, -(a ⟨j.1, Finset.mem_insert_of_mem j.2⟩ /
                a ⟨i₀, Finset.mem_insert_self i₀ J⟩) * X j.1 k =
                -(1 / a ⟨i₀, Finset.mem_insert_self i₀ J⟩) *
                  ∑ j : J, a ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * X j.1 k := by
              rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
            rw [hsum]; field_simp [hc]; linarith
          rw [hx0]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        rw [ha0, zero_smul, zero_add] at ha
        have hJz := Fintype.linearIndependent_iff.mp hJ
          (fun j => a ⟨j.1, Finset.mem_insert_of_mem j.2⟩) ha
        intro ⟨k, hk⟩
        rcases mem_insert.mp hk with hki | hkJ
        · subst hki; exact ha0
        · exact hJz ⟨k, hkJ⟩
      · exact Or.inl hJ
    let spanSet : Set (Fin N → Fin n → ℝ) :=
      {X | X i₀ ∈ Submodule.span ℝ (range fun i : J => X i.1)}
    have hclosed_dep : ∀ (K : Finset (Fin N)),
        IsClosed {X : Fin N → Fin n → ℝ | ¬ LinearIndependent ℝ (fun i : K => X i.1)} := by
      intro K
      by_cases hle : K.card ≤ n
      · rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro X hX
        have hli : LinearIndependent ℝ (fun i : K => X i.1) := Classical.not_not.mp hX
        by_cases hKne : Nonempty K
        · let S : Set (K → ℝ) := Metric.sphere 0 1
          have hSc : IsCompact S := isCompact_sphere 0 1
          have hSn : S.Nonempty := by
            obtain ⟨i₁⟩ := hKne
            let e1 : K → ℝ := Pi.single i₁ 1
            have hne1 : e1 ≠ 0 := fun h => by
              have := congr_fun h i₁; simp [e1] at this
            exact ⟨(1 / ‖e1‖) • e1,
              by simp [S, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hne1).ne']⟩
          let f : (K → ℝ) → ℝ := fun a => ‖∑ i : K, a i • X i.1‖
          have hfc : Continuous f := continuous_norm.comp
            (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
          obtain ⟨a₀, ha₀S, hmin⟩ := hSc.exists_isMinOn hSn hfc.continuousOn
          have hpos : 0 < f a₀ := norm_pos_iff.mpr fun h0 => by
            have ha0 : a₀ = 0 := funext (Fintype.linearIndependent_iff.mp hli a₀ h0)
            rw [ha0] at ha₀S; simp [S] at ha₀S
          let M : ℝ := (K.card : ℝ) + 1
          refine ⟨f a₀ / (2 * M), div_pos hpos (by positivity), fun Y hY => ?_⟩
          change ¬ ¬ LinearIndependent ℝ (fun i : K => Y i.1)
          rw [Classical.not_not, Fintype.linearIndependent_iff]
          intro a ha
          by_contra hane
          have han : 0 < ‖a‖ := norm_pos_iff.mpr fun h0 => hane fun i => congr_fun h0 i
          let b : K → ℝ := (1 / ‖a‖) • a
          have hbS : b ∈ S := by simp [S, b, norm_smul, inv_mul_cancel₀ han.ne']
          have hbY : ∑ i : K, b i • Y i.1 = 0 := by
            simp only [b, Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, ha, smul_zero]
          have hdiff : ‖∑ i : K, b i • (X i.1 - Y i.1)‖ ≤ (K.card : ℝ) * (f a₀ / (2 * M)) := by
            refine (norm_sum_le _ _).trans ?_
            have hterm : ∀ i : K, ‖b i • (X i.1 - Y i.1)‖ ≤ f a₀ / (2 * M) := by
              intro i
              rw [norm_smul]
              have hbi : ‖b i‖ ≤ 1 := by
                have hb1 : ‖b‖ = 1 := by simpa [S] using hbS
                exact (norm_le_pi_norm b i).trans hb1.le
              have hyi : ‖X i.1 - Y i.1‖ ≤ f a₀ / (2 * M) := by
                have hY' : dist X Y < f a₀ / (2 * M) := by
                  rw [dist_comm]; exact Metric.mem_ball.mp hY
                exact (dist_le_pi_dist X Y i.1).trans hY'.le
              calc ‖b i‖ * ‖X i.1 - Y i.1‖ ≤ 1 * (f a₀ / (2 * M)) :=
                    mul_le_mul hbi hyi (norm_nonneg _) zero_le_one
                _ = f a₀ / (2 * M) := one_mul _
            calc ∑ i : K, ‖b i • (X i.1 - Y i.1)‖
                ≤ ∑ _i : K, (f a₀ / (2 * M)) := sum_le_sum fun i _ => hterm i
              _ = (K.card : ℝ) * (f a₀ / (2 * M)) := by simp
          have hfb : f a₀ ≤ ‖∑ i : K, b i • (X i.1 - Y i.1)‖ := by
            have : ∑ i : K, b i • (X i.1 - Y i.1) = ∑ i : K, b i • X i.1 := by
              simp only [smul_sub, sum_sub_distrib, hbY, sub_zero]
            rw [this]; exact hmin hbS
          have hltM : (K.card : ℝ) * (f a₀ / (2 * M)) < f a₀ := by
            have hMpos : 0 < 2 * M := by positivity
            rw [mul_div_assoc', div_lt_iff₀ hMpos]
            have : (K.card : ℝ) < 2 * M := by simp only [M]; linarith
            nlinarith
          linarith
        · refine ⟨1, zero_lt_one, fun Y _ => ?_⟩
          have : IsEmpty K := not_nonempty_iff.mp hKne
          exact fun h => h linearIndependent_empty_type
      · convert isClosed_univ
        ext X; simp only [Set.mem_univ, iff_true]
        intro hli
        have := hli.fintype_card_le_finrank
        rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at this; omega
    have hmeas_span : MeasurableSet badSpan := by
      have heq : badSpan =
          {X | ¬ LinearIndependent ℝ (fun i : (insert i₀ J : Finset (Fin N)) => X i.1)} \ badJ := by
        ext X
        refine ⟨fun ⟨hJ, hsp⟩ => ⟨fun hli => ?_, fun hn => hn hJ⟩,
          fun ⟨hdep, hnJ⟩ => ⟨Classical.not_not.mp hnJ, ?_⟩⟩
        · rcases Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hsp with ⟨a, ha⟩
          let IJ : Finset (Fin N) := insert i₀ J
          let b : IJ → ℝ := fun q =>
            if hq : q.1 = i₀ then -1
            else a ⟨q.1, (mem_insert.mp q.2).resolve_left hq⟩
          have hb0 : ∑ q : IJ, b q • X q.1 = 0 := by
            let f : Fin N → Fin n → ℝ := fun r =>
              if hr : r ∈ insert i₀ J then b ⟨r, hr⟩ • X r else 0
            have h1 : ∑ q : (insert i₀ J : Finset (Fin N)), b q • X q.1 =
                ∑ r ∈ insert i₀ J, f r := by
              rw [← sum_coe_sort IJ f]
              exact sum_congr rfl fun q _ => by dsimp only [f]; rw [dif_pos q.2]
            rw [h1, Finset.sum_insert hi₀]
            have hf0 : f i₀ = -X i₀ := by simp [f, b]
            have hfJ : ∑ r ∈ J, f r = ∑ j : J, a j • X j.1 := by
              rw [← sum_coe_sort J f]
              exact sum_congr rfl fun j _ => by
                have hne : j.1 ≠ i₀ := fun h => hi₀ (h ▸ j.2)
                simp only [f, Finset.mem_insert_of_mem j.2, ↓reduceDIte, b, hne]
            rw [hf0, hfJ, ha]; simp
          have := Fintype.linearIndependent_iff.mp hli b hb0 ⟨i₀, Finset.mem_insert_self i₀ J⟩
          simp [b] at this
        · exact (hsub hdep).resolve_left hnJ |>.2
      rw [heq]; exact (hclosed_dep _).measurableSet.diff (hclosed_dep _).measurableSet
    have hnull_span : gMeas n N badSpan = 0 := by
      refine gaussianHalfspace_fiber_null hmeas_span i₀ fun X => ?_
      refine measure_mono_null (fun y hy => ?_) (stdGaussianVec_proper_submodule_null
          (W := Submodule.span ℝ (range fun i : J => X i.1)) ?_)
      · have hupd : (fun i : J => Function.update X i₀ y i.1) = fun i : J => X i.1 := by
          ext i k; rw [Function.update_of_ne (fun h : (i : Fin N) = i₀ => hi₀ (h ▸ i.2))]
        have hy0 : Function.update X i₀ y i₀ = y := Function.update_self i₀ y X
        have hsp : Function.update X i₀ y i₀ ∈
            Submodule.span ℝ (range fun i : J => Function.update X i₀ y i.1) := hy.2
        rwa [hupd, hy0] at hsp
      · intro htop
        have hfr : Module.finrank ℝ (Submodule.span ℝ (range fun i : J => X i.1)) ≤ J.card := by
          have := Classical.decEq (Fin n → ℝ)
          have hr : range (fun i : J => X i.1) = ↑(J.image X) := by ext z; simp
          rw [hr]
          exact (finrank_span_le_card (R := ℝ) (J.image X : Set (Fin n → ℝ))).trans
            ((card_le_card fun z hz => Finset.mem_coe.mp (mem_toFinset.mp hz)).trans
              Finset.card_image_le)
        rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfr; omega
    refine measure_mono_null hsub (measure_union_null (ih hJc.le) hnull_span)

private lemma ae_hyperplaneGP (n N : ℕ) : ∀ᵐ X ∂gMeas n N, HyperplaneGP X := by
  rw [ae_iff]
  let F := (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.card ≤ n)
  have hsub : {X : Fin N → Fin n → ℝ | ¬ HyperplaneGP X} ⊆
      ⋃ I : F, {X | ¬ LinearIndependent ℝ (fun i : I.1 => X i.1)} := by
    intro X hX
    have hex : ∃ I : Finset (Fin N), I.card ≤ n ∧ ¬ LinearIndependent ℝ (fun i : I => X i.1) := by
      by_contra ha; exact hX fun I hI => Classical.not_not.mp fun h => ha ⟨I, hI, h⟩
    rcases hex with ⟨I, hI, hdep⟩
    exact mem_iUnion.mpr
      ⟨⟨I, mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ I), hI⟩⟩, hdep⟩
  exact measure_mono_null hsub (measure_iUnion_null fun I =>
    ae_linearIndependent_subset n N I.1 (mem_filter.mp I.2).2)

private noncomputable def vertexOfSubset {n N : ℕ} (I : Finset (Fin N)) (hI : I.card = n)
    (X : Fin N → Fin n → ℝ) : Fin n → ℝ :=
  let e : Fin n ≃ I := (equivFinOfCardEq hI).symm
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k => X (e r).1 k
  M⁻¹.mulVec (fun _ => 1)

private lemma vertexOfSubset_spec {n N : ℕ} {I : Finset (Fin N)} (hI : I.card = n)
    {X : Fin N → Fin n → ℝ} (hli : LinearIndependent ℝ (fun i : I => X i.1)) :
    (∀ i ∈ I, dot (vertexOfSubset I hI X) (X i) = 1) ∧
      ∀ v : Fin n → ℝ, (∀ i ∈ I, dot v (X i) = 1) → v = vertexOfSubset I hI X := by
  let e : Fin n ≃ I := (equivFinOfCardEq hI).symm
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k => X (e r).1 k
  have hliM : LinearIndependent ℝ (fun r : Fin n => X (e r).1) := hli.comp e e.injective
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rcases Matrix.exists_vecMul_eq_zero_iff.mpr h0 with ⟨c, hc0, hcm⟩
    apply hc0; ext r
    refine Fintype.linearIndependent_iff.mp hliM c ?_ r
    ext k; simpa [Matrix.vecMul, dotProduct, M] using congr_fun hcm k
  have hmul : M.mulVec (vertexOfSubset I hI X) = fun _ => 1 := by
    change M.mulVec (M⁻¹.mulVec (fun _ => 1)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have h1 : ∀ i ∈ I, dot (vertexOfSubset I hI X) (X i) = 1 := by
    intro i hi
    let r : Fin n := e.symm ⟨i, hi⟩
    have hr : (e r).1 = i := congr_arg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
    have := congr_fun hmul r
    rw [← hr, dot_comm]; simpa [Matrix.mulVec, dotProduct, M, dot] using this
  refine ⟨h1, fun v hv => ?_⟩
  apply (evalActiveLM_bijective hI hli).1
  ext ⟨i, hi⟩
  change dot v (X i) = dot (vertexOfSubset I hI X) (X i); rw [hv i hi, h1 i hi]

private lemma measurable_vertexOfSubset {n N : ℕ} (I : Finset (Fin N)) (hI : I.card = n) :
    Measurable (vertexOfSubset I hI : (Fin N → Fin n → ℝ) → (Fin n → ℝ)) := by
  let e : Fin n ≃ I := (equivFinOfCardEq hI).symm
  let entry (r k : Fin n) (X : Fin N → Fin n → ℝ) : ℝ := X (e r).1 k
  have hentry : ∀ r k, Measurable (entry r k) := fun r k =>
    (measurable_pi_apply k).comp (measurable_pi_apply (e r).1)
  let Mfn (X : Fin N → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k => entry r k X
  have hdet : Measurable (fun X => (Mfn X).det) := by
    simp only [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun r _ => hentry (σ r) r)
  have hadj : ∀ r k : Fin n, Measurable (fun X => (Mfn X).adjugate r k) := by
    intro r k
    simp only [Matrix.adjugate_apply, Matrix.det_apply']
    refine Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun a _ => ?_)
    by_cases hak : σ a = k
    · simp [Matrix.updateRow_apply, hak]
    · simp only [Matrix.updateRow_apply, hak, ↓reduceIte]; exact hentry (σ a) a
  refine measurable_pi_lambda _ fun r => ?_
  have heq : (fun X => vertexOfSubset I hI X r) =
      fun X => ∑ k : Fin n, ((Mfn X).det)⁻¹ * (Mfn X).adjugate r k := by
    ext X
    change (Mfn X)⁻¹.mulVec (fun _ => 1) r = _
    by_cases h0 : (Mfn X).det = 0
    · have hni : ¬ IsUnit (Mfn X).det := fun hu => hu.ne_zero h0
      simp [Matrix.nonsing_inv_apply_not_isUnit _ hni, h0]
    · rw [Matrix.inv_def]
      simp [Matrix.mulVec, dotProduct, Ring.inverse_eq_inv']
  rw [heq]
  exact Finset.measurable_sum _ fun k _ => hdet.inv.mul (hadj r k)

private lemma measurableSet_not_linearIndependent (m N : ℕ) (J : Finset (Fin N)) :
    MeasurableSet {Y : Fin N → Fin m → ℝ | ¬ LinearIndependent ℝ (fun j : J => Y j.1)} := by
  by_cases hne : Nonempty J
  · refine (isClosed_iff_frequently.mpr fun Y hfreq => ?_).measurableSet
    intro hli
    let S1 : Set (J → ℝ) := Metric.sphere 0 1
    obtain ⟨j₁⟩ := hne
    let e1 : J → ℝ := Pi.single j₁ 1
    have he1 : e1 ≠ 0 := fun h => by have := congr_fun h j₁; simp [e1] at this
    have hSn : S1.Nonempty := ⟨(1 / ‖e1‖) • e1,
      by simp [S1, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr he1).ne']⟩
    let f : (J → ℝ) → ℝ := fun a => ‖∑ j : J, a j • Y j.1‖
    have hfc : Continuous f := continuous_norm.comp
      (continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const)
    obtain ⟨a₀, ha₀S, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hSn hfc.continuousOn
    have hpos : 0 < f a₀ := norm_pos_iff.mpr fun hz => by
      have ha0 : a₀ = 0 := funext (Fintype.linearIndependent_iff.mp hli a₀ hz)
      rw [ha0] at ha₀S; simp at ha₀S
    let M : ℝ := (J.card : ℝ) + 1
    rcases (hfreq.and_eventually
      (Metric.ball_mem_nhds Y (div_pos hpos (show 0 < 2 * M by positivity)))).exists
      with ⟨Z, hZB, hZY⟩
    apply hZB; rw [Fintype.linearIndependent_iff]; intro a ha
    by_contra hane
    have han : 0 < ‖a‖ := norm_pos_iff.mpr fun h0 => hane fun j => congr_fun h0 j
    let b : J → ℝ := (1 / ‖a‖) • a
    have hbS : b ∈ S1 := by simp [S1, b, norm_smul, inv_mul_cancel₀ han.ne']
    have hbZ : ∑ j : J, b j • Z j.1 = 0 := by
      simp only [b, Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, ha, smul_zero]
    have hfb : f a₀ ≤ ‖∑ j : J, b j • (Y j.1 - Z j.1)‖ := by
      rw [show ∑ j : J, b j • (Y j.1 - Z j.1) = ∑ j : J, b j • Y j.1 by
        simp only [smul_sub, sum_sub_distrib, hbZ, sub_zero]]
      exact hmin hbS
    have hup : ‖∑ j : J, b j • (Y j.1 - Z j.1)‖ ≤ (J.card : ℝ) * (f a₀ / (2 * M)) := by
      refine (norm_sum_le _ _).trans
        ((sum_le_sum (g := fun _ => f a₀ / (2 * M)) fun j _ => ?_).trans (by simp))
      rw [norm_smul]
      have h1 : ‖b j‖ ≤ 1 := (norm_le_pi_norm b j).trans (by simpa [S1] using hbS : ‖b‖ = 1).le
      have hZY' : dist Y Z < f a₀ / (2 * M) := by rw [dist_comm]; exact Metric.mem_ball.mp hZY
      exact (mul_le_mul h1 ((dist_le_pi_dist Y Z j.1).trans hZY'.le)
        dist_nonneg zero_le_one).trans (one_mul _).le
    have hlt : (J.card : ℝ) * (f a₀ / (2 * M)) < f a₀ := by
      rw [mul_div_assoc', div_lt_iff₀ (show 0 < 2 * M by positivity)]
      have : (J.card : ℝ) < 2 * M := by simp only [M]; linarith
      nlinarith
    linarith
  · convert MeasurableSet.empty
    ext Y; have _ : IsEmpty J := not_nonempty_iff.mp hne
    exact ⟨fun h => h (linearIndependent_empty_type (ι := J) (R := ℝ) (v := fun j : J => Y j.1)),
      False.elim⟩

private lemma ae_vertexOfSubset_coord_ne_zero {n N : ℕ} (I : Finset (Fin N)) (hI : I.card = n)
    (k : Fin n) (hn : 1 ≤ n) :
    gMeas n N
      {X | LinearIndependent ℝ (fun i : I => X i.1) ∧ vertexOfSubset I hI X k = 0} = 0 := by
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < I.card)
  let J := I.erase i₀
  have hJc : J.card = n - 1 := by rw [card_erase_of_mem hi₀, hI]
  let rest := {l : Fin n // l ≠ k}
  let eRest : Fin (n - 1) ≃ rest := (Fintype.equivFinOfCardEq (show Fintype.card rest = n - 1 by
      have := Classical.decEq (Fin n)
      have hc1 : Fintype.card {l : Fin n // l = k} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, Fintype.card_fin, hc1])).symm
  let eErase : Fin (n - 1) ≃ ↥(Finset.univ.erase k) :=
    { toFun := fun r => ⟨(eRest r).1, mem_erase.mpr ⟨(eRest r).2, Finset.mem_univ _⟩⟩
      invFun := fun l => eRest.symm ⟨l.1, (mem_erase.mp l.2).1⟩
      left_inv := fun r => by simp
      right_inv := fun l => Subtype.ext (congr_arg (Subtype.val : rest → Fin n)
        (eRest.apply_symm_apply ⟨l.1, (mem_erase.mp l.2).1⟩)) }
  let Yfn : (Fin N → Fin n → ℝ) → (Fin N → Fin (n - 1) → ℝ) := fun X i r => X i (eRest r).1
  have hmp_proj : MeasurePreserving Yfn
      (gMeas n N) (gMeas (n - 1) N) := by
    let _ := isProb_gaussVec n
    let _ := isProb_gaussVec (n - 1)
    refine measurePreserving_pi_coord (f := fun _ (x : Fin n → ℝ) r => x (eRest r).1) fun _ => ?_
    have hcm : Measurable (fun x : Fin n → ℝ => fun r : Fin (n - 1) => x (eRest r).1) :=
      measurable_pi_lambda _ fun r => measurable_pi_apply (eRest r).1
    refine ⟨hcm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hcm (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : Fin n → ℝ => fun r : Fin (n - 1) => x (eRest r).1) ⁻¹'
        Set.univ.pi s = Set.univ.pi (fun l : Fin n =>
          if hl : l ≠ k then s (eRest.symm ⟨l, hl⟩) else Set.univ) := by
      ext x; simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      refine ⟨fun h l => ?_, fun h r => by simpa [(eRest r).2] using h (eRest r).1⟩
      by_cases hl : l ≠ k
      · rw [dif_pos hl]; have h1 := h (eRest.symm ⟨l, hl⟩); rwa [eRest.apply_symm_apply] at h1
      · simp [hl]
    rw [hpre]; change (Measure.pi fun _ : Fin n => gaussianReal 0 1) _ = _
    rw [Measure.pi_pi, ← mul_prod_erase Finset.univ (fun l : Fin n => gaussianReal 0 1
        (if hl : l ≠ k then s (eRest.symm ⟨l, hl⟩) else Set.univ)) (Finset.mem_univ k),
      show gaussianReal 0 1 (if hl : k ≠ k then s (eRest.symm ⟨k, hl⟩) else Set.univ) = 1 by simp,
      one_mul, ← prod_coe_sort (Finset.univ.erase k)]
    exact (Fintype.prod_equiv eErase _ _ fun r => by simp [eErase, (eRest r).2]).symm
  let depJ : Set (Fin N → Fin n → ℝ) := {X | ¬ LinearIndependent ℝ (fun j : J => Yfn X j.1)}
  have hnull_depJ : gMeas n N depJ = 0 := (hmp_proj.measure_preimage
      (measurableSet_not_linearIndependent (n - 1) N J).nullMeasurableSet).trans
      (ae_linearIndependent_subset (n - 1) N J hJc.le)
  let wJ : (Fin N → Fin n → ℝ) → (Fin n → ℝ) := fun X l =>
    if hl : l ≠ k then vertexOfSubset J hJc (Yfn X) (eRest.symm ⟨l, hl⟩) else 0
  have hwJ_meas : Measurable wJ := measurable_pi_lambda _ fun l => by
    by_cases hl : l ≠ k
    · rw [show (fun X => wJ X l) = fun X => vertexOfSubset J hJc (Yfn X) (eRest.symm ⟨l, hl⟩) from
        funext fun _ => dif_pos hl]
      exact (measurable_pi_apply _).comp
        ((measurable_vertexOfSubset J hJc).comp hmp_proj.measurable)
    · rw [show (fun X => wJ X l) = fun _ => 0 from funext fun _ => dif_neg hl]
      exact measurable_const
  let hitSet : Set (Fin N → Fin n → ℝ) := {X | wJ X ≠ 0 ∧ dot (wJ X) (X i₀) = 1}
  have hhit_meas : MeasurableSet hitSet :=
    ((measurableSet_singleton (0 : Fin n → ℝ)).preimage hwJ_meas).compl.inter
      (measurableSet_eq_fun (Finset.measurable_sum _ fun l _ =>
        ((measurable_pi_apply l).comp hwJ_meas).mul
          ((measurable_pi_apply l).comp (measurable_pi_apply i₀))) measurable_const)
  have hnull_hit : gMeas n N hitSet = 0 := by
    refine gaussianHalfspace_fiber_null hhit_meas i₀ fun X => ?_
    have hwJ_upd : ∀ y : Fin n → ℝ, wJ (Function.update X i₀ y) = wJ X := fun y =>
      funext fun l => by
      by_cases hl : l ≠ k
      · change (if h : l ≠ k then vertexOfSubset J hJc (Yfn (Function.update X i₀ y))
          (eRest.symm ⟨l, h⟩) else 0) = if h : l ≠ k then _ else 0
        rw [dif_pos hl, dif_pos hl]
        have hM : Matrix.of (fun r s =>
            Yfn (Function.update X i₀ y) ((equivFinOfCardEq hJc).symm r).1 s) =
            Matrix.of (fun r s => Yfn X ((equivFinOfCardEq hJc).symm r).1 s) :=
          Matrix.ext fun a _ => by
            simp [Yfn, Function.update_of_ne
              (mem_erase.mp ((equivFinOfCardEq hJc).symm a).2).1]
        simp only [vertexOfSubset, hM]
      · change (if h : l ≠ k then _ else 0) = if h : l ≠ k then _ else 0
        rw [dif_neg hl, dif_neg hl]
    by_cases hw0 : wJ X = 0
    · convert measure_empty (μ := gaussVec n)
      ext y; change wJ (Function.update X i₀ y) ≠ 0 ∧ _ ↔ False; simp [hwJ_upd y, hw0]
    · exact measure_mono_null
        (fun y hy => by have h2 := hy.2; rwa [hwJ_upd y, Function.update_self] at h2)
        (stdGaussianVec_hyperplane_null hw0 1)
  refine measure_mono_null (fun X ⟨hli, hvk⟩ => ?_) (measure_union_null hnull_depJ hnull_hit)
  by_cases hliY : LinearIndependent ℝ (fun j : J => Yfn X j.1)
  · right
    have hv := (vertexOfSubset_spec hI hli).1
    let v := vertexOfSubset I hI X
    let v' : Fin (n - 1) → ℝ := fun r => v (eRest r).1
    have hv'_eq : v' = vertexOfSubset J hJc (Yfn X) :=
      (vertexOfSubset_spec hJc hliY).2 v' fun j hj => by
        have h1 : ∑ l : Fin n, v l * X j l = 1 := hv j (Finset.mem_of_mem_erase hj)
        rw [← add_sum_erase Finset.univ (fun l : Fin n => v l * X j l) (Finset.mem_univ k),
          show v k = 0 from hvk, zero_mul, zero_add] at h1
        rw [← h1, ← sum_coe_sort (Finset.univ.erase k)]
        exact Fintype.sum_equiv eErase _ _ fun _ => rfl
    have hw_eq : wJ X = v := funext fun l => by
      by_cases hl : l ≠ k
      · change (if h : l ≠ k then _ else 0) = v l
        rw [dif_pos hl, ← hv'_eq]; dsimp only [v']
        rw [congr_arg (Subtype.val : rest → Fin n) (eRest.apply_symm_apply ⟨l, hl⟩)]
      · rcases Classical.not_not.mp hl with rfl
        change (if h : l ≠ l then _ else 0) = v l; rw [dif_neg (not_not_intro rfl)]; exact hvk.symm
    have hvi0 : dot v (X i₀) = 1 := hv i₀ hi₀
    have hv_ne : v ≠ 0 := fun h0 => by rw [h0, dot_zero_left] at hvi0; norm_num at hvi0
    exact ⟨hw_eq ▸ hv_ne, hw_eq ▸ hvi0⟩
  · exact Or.inl hliY

private lemma ae_polytopeGP (n N : ℕ) : ∀ᵐ X ∂gMeas n N, PolytopeGP X := by
  suffices h23 :
      (∀ᵐ X ∂gMeas n N, ∀ (I : Finset (Fin N)) (hI : I.card = n) (j : Fin N),
          j ∉ I → dot (vertexOfSubset I hI X) (X j) ≠ 1) ∧
      (∀ᵐ X ∂gMeas n N, ∀ (I : Finset (Fin N)) (hI : I.card = n) (k : Fin n),
          vertexOfSubset I hI X k ≠ 0) by
    filter_upwards [ae_hyperplaneGP n N, h23.1, h23.2] with X h1 h2 h3
    refine ⟨h1, fun v => ?_, fun v hvc k => ?_⟩
    · by_contra hgt
      obtain ⟨I, hIv, hIc⟩ := exists_subset_card_eq (show n ≤ (activeSet X v).card by omega)
      obtain ⟨j, hjv, hjI⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := I)
        (t := activeSet X v) (by omega)
      have hv_eq := (vertexOfSubset_spec hIc (h1 I hIc.le)).2 v
        (fun i hi => mem_activeSet.mp (hIv hi))
      exact h2 I hIc j hjI (hv_eq ▸ mem_activeSet.mp hjv)
    · have hv_eq := (vertexOfSubset_spec hvc (h1 _ hvc.le)).2 v (fun i hi => mem_activeSet.mp hi)
      exact hv_eq.symm ▸ h3 (activeSet X v) hvc k
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    let S := (Finset.univ : Finset (Fin N)).powersetCard n
    let bad2 (I : S) (j : (Finset.univ \ I.1 : Finset (Fin N))) : Set (Fin N → Fin n → ℝ) :=
      let hIc := (mem_powersetCard.mp I.2).2
      {X | dot (vertexOfSubset I.1 hIc X) (X j.1) = 1 ∧ vertexOfSubset I.1 hIc X ≠ 0}
    have hbad2_null : ∀ (I : S) (j : (Finset.univ \ I.1 : Finset (Fin N))),
        gMeas n N (bad2 I j) = 0 := by
      intro I j
      let hIc := (mem_powersetCard.mp I.2).2
      have hjI : j.1 ∉ I.1 := (Finset.mem_sdiff.mp j.2).2
      have hmv := measurable_vertexOfSubset I.1 hIc
      have hms : MeasurableSet (bad2 I j) := (measurableSet_eq_fun
          (Finset.measurable_sum _ fun k _ =>
            ((measurable_pi_apply k).comp hmv).mul
              ((measurable_pi_apply k).comp (measurable_pi_apply j.1)))
          measurable_const).inter
        ((measurableSet_singleton (0 : Fin n → ℝ)).preimage hmv).compl
      refine gaussianHalfspace_fiber_null hms j.1 fun X => ?_
      have hv_upd : ∀ y : Fin n → ℝ,
          vertexOfSubset I.1 hIc (Function.update X j.1 y) = vertexOfSubset I.1 hIc X := by
        intro y; simp only [vertexOfSubset]; congr 2; ext r k
        have hne : ((equivFinOfCardEq hIc).symm r).1 ≠ j.1 :=
          fun h => hjI (h ▸ ((equivFinOfCardEq hIc).symm r).2)
        simp [Function.update_of_ne hne]
      by_cases hv0 : vertexOfSubset I.1 hIc X = 0
      · convert measure_empty (μ := gaussVec n)
        ext y; change _ ∧ vertexOfSubset I.1 hIc (Function.update X j.1 y) ≠ 0 ↔ False
        simp [hv_upd y, hv0]
      · refine measure_mono_null (fun y hy => ?_) (stdGaussianVec_hyperplane_null hv0 1)
        have h1 := hy.1
        rwa [hv_upd y, Function.update_self] at h1
    have hsub : {X : Fin N → Fin n → ℝ |
        ¬ ∀ (I : Finset (Fin N)) (hI : I.card = n) (j : Fin N), j ∉ I →
          dot (vertexOfSubset I hI X) (X j) ≠ 1} ⊆
        ⋃ I : S, ⋃ j : (Finset.univ \ I.1 : Finset (Fin N)),
          bad2 I j ∪ {X | ¬ LinearIndependent ℝ (fun i : I.1 => X i.1)} := by
      intro X hX
      have hex : ∃ (I : Finset (Fin N)) (hI : I.card = n) (j : Fin N),
          j ∉ I ∧ dot (vertexOfSubset I hI X) (X j) = 1 := by
        by_contra ha; exact hX fun I hI j hj h1 => ha ⟨I, hI, j, hj, h1⟩
      rcases hex with ⟨I, hI, j, hjI, heq⟩
      refine mem_iUnion.mpr ⟨⟨I, mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩,
        mem_iUnion.mpr ⟨⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩⟩, ?_⟩⟩
      by_cases hli : LinearIndependent ℝ (fun i : I => X i.1)
      · left
        refine ⟨heq, fun h0 => ?_⟩
        rw [h0, dot_zero_left] at heq; norm_num at heq
      · exact Or.inr hli
    exact measure_mono_null hsub (measure_iUnion_null fun I => measure_iUnion_null fun j =>
      measure_union_null (hbad2_null I j)
        (ae_linearIndependent_subset n N I.1 (mem_powersetCard.mp I.2).2.le))
  · rw [ae_iff]
    by_cases hn : 1 ≤ n
    · let S := (Finset.univ : Finset (Fin N)).powersetCard n
      have hsub : {X : Fin N → Fin n → ℝ |
          ¬ ∀ (I : Finset (Fin N)) (hI : I.card = n) (k : Fin n), vertexOfSubset I hI X k ≠ 0} ⊆
          ⋃ I : S, ⋃ k : Fin n, {X | LinearIndependent ℝ (fun i : I.1 => X i.1) ∧
              vertexOfSubset I.1 (mem_powersetCard.mp I.2).2 X k = 0} ∪
              {X | ¬ LinearIndependent ℝ (fun i : I.1 => X i.1)} := by
        intro X hX
        have hex : ∃ (I : Finset (Fin N)) (hI : I.card = n) (k : Fin n),
            vertexOfSubset I hI X k = 0 := by
          by_contra ha; exact hX fun I hI k h0 => ha ⟨I, hI, k, h0⟩
        rcases hex with ⟨I, hI, k, h0⟩
        refine mem_iUnion.mpr ⟨⟨I, mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩,
          mem_iUnion.mpr ⟨k, ?_⟩⟩
        by_cases hli : LinearIndependent ℝ (fun i : I => X i.1)
        · exact Or.inl ⟨hli, h0⟩
        · exact Or.inr hli
      exact measure_mono_null hsub (measure_iUnion_null fun I => measure_iUnion_null fun k =>
        measure_union_null
          (ae_vertexOfSubset_coord_ne_zero I.1 (mem_powersetCard.mp I.2).2 k hn)
          (ae_linearIndependent_subset n N I.1 (mem_powersetCard.mp I.2).2.le))
    · have : n = 0 := by omega
      subst this
      convert measure_empty (μ := gMeas 0 N)
      ext X; simp

private def tailCofactor {n : ℕ} (W : Fin n → Fin n → ℝ) : Fin n → ℝ := fun k =>
  Matrix.det (Matrix.of fun i j => if i.1 = 0 then (if j = k then (1 : ℝ) else 0) else W i j)

private lemma tailCofactor_dot {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    dot (tailCofactor W) x =
      Matrix.det (Matrix.updateRow (Matrix.of W) ⟨0, hn⟩ x) := by
  let k₀ : Fin n := ⟨0, hn⟩
  simp only [dot, tailCofactor, Matrix.det_apply', sum_mul]; rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ.symm k₀)]
  · have hsk : σ (σ.symm k₀) = k₀ := σ.apply_symm_apply k₀
    have hmul : (∏ i : Fin n, Matrix.of
          (fun a b => if a.1 = 0 then if b = σ.symm k₀ then (1 : ℝ) else 0 else W a b) (σ i) i) *
        x (σ.symm k₀) =
        ∏ i : Fin n, Matrix.updateRow (Matrix.of W) k₀ x (σ i) i := by
      rw [← mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k₀)),
        ← mul_prod_erase Finset.univ
          (fun i => Matrix.updateRow (Matrix.of W) k₀ x (σ i) i) (Finset.mem_univ (σ.symm k₀))]
      have h0 : Matrix.of
          (fun a b => if a.1 = 0 then if b = σ.symm k₀ then (1 : ℝ) else 0 else W a b)
          (σ (σ.symm k₀)) (σ.symm k₀) = 1 := by simp [hsk, k₀]
      have ht : ∏ i ∈ Finset.univ.erase (σ.symm k₀),
          Matrix.of (fun a b => if a.1 = 0 then if b = σ.symm k₀ then (1 : ℝ) else 0 else W a b)
            (σ i) i =
          ∏ i ∈ Finset.univ.erase (σ.symm k₀), Matrix.updateRow (Matrix.of W) k₀ x (σ i) i :=
        Finset.prod_congr rfl fun i hi => by
          have hne : σ i ≠ k₀ := fun h => (mem_erase.mp hi).1
            (σ.injective (h.trans hsk.symm))
          have hi0 : (σ i).1 ≠ 0 := fun h => hne (Fin.ext h)
          simp [Matrix.updateRow_apply, hne, hi0]
      rw [h0, one_mul, ht, hsk, Matrix.updateRow_self, mul_comm]
    rw [mul_assoc, hmul]
  · intro k _ hk
    have hsk : σ (σ.symm k₀) = k₀ := σ.apply_symm_apply k₀
    have h0 : ∏ i : Fin n, Matrix.of
        (fun a b => if a.1 = 0 then if b = k then (1 : ℝ) else 0 else W a b) (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ.symm k₀)) (by simp [hsk, k₀, hk.symm])
    rw [h0, mul_zero, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma tailCofactor_orth {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Fin n → ℝ)
    {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    dot (tailCofactor W) (W i) = 0 := by
  rw [tailCofactor_dot hn]
  refine Matrix.det_zero_of_row_eq hi.symm ?_
  ext j; simp [Matrix.updateRow_apply, hi]

private lemma tailCofactor_ne_zero {n : ℕ} (hn : 1 ≤ n) {W : Fin n → Fin n → ℝ}
    (hli : LinearIndependent ℝ (fun i : {i : Fin n // i ≠ ⟨0, hn⟩} => W i.1)) :
    tailCofactor W ≠ 0 := by
  let S := Submodule.span ℝ (range fun i : {i : Fin n // i ≠ ⟨0, hn⟩} => W i.1)
  have hSne : S ≠ ⊤ := by
    intro htop
    have hfr : Module.finrank ℝ S ≤ n - 1 := by
      have hc_sub : Fintype.card {i : Fin n // i ≠ ⟨0, hn⟩} = n - 1 := by
        have := Classical.decEq (Fin n)
        have hc1 : Fintype.card {i : Fin n // i = ⟨0, hn⟩} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, Fintype.card_fin, hc1]
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp [hc_sub])
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfr; omega
  have hex : ∃ x : Fin n → ℝ, x ∉ S := by
    by_contra ha; apply hSne; rw [Submodule.eq_top_iff']
    exact fun x => Classical.not_not.mp fun h => ha ⟨x, h⟩
  rcases hex with ⟨x, hx⟩
  intro hc0
  have hdet0 : Matrix.det (Matrix.updateRow (Matrix.of W) ⟨0, hn⟩ x) = 0 := by
    rw [← tailCofactor_dot hn, hc0, dot_zero_left]
  rcases Matrix.exists_vecMul_eq_zero_iff.mpr hdet0 with ⟨a, ha0, ham⟩
  have ha_zero : a ⟨0, hn⟩ ≠ 0 := by
    intro haz
    apply ha0; ext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; exact haz
    · refine Fintype.linearIndependent_iff.mp hli (fun j => a j.1) ?_ ⟨i, hi⟩
      ext k
      have hk := congr_fun ham k
      simp only [Matrix.vecMul, dotProduct, Matrix.updateRow_apply, Matrix.of_apply,
        Pi.zero_apply] at hk
      rw [← add_sum_erase Finset.univ
        (fun r : Fin n => a r * if r = ⟨0, hn⟩ then x k else W r k) (Finset.mem_univ ⟨0, hn⟩),
        haz, zero_mul, zero_add] at hk
      rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; rw [← hk]; symm
      rw [← sum_coe_sort (Finset.univ.erase (⟨0, hn⟩ : Fin n))]
      exact Fintype.sum_equiv
        { toFun := fun j => ⟨j.1, (mem_erase.mp j.2).1⟩
          invFun := fun j => ⟨j.1, mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun j => by simp [(mem_erase.mp j.2).1])
  apply hx
  have hx_eq : x = ∑ j : {i : Fin n // i ≠ ⟨0, hn⟩}, (-(a j.1 / a ⟨0, hn⟩)) • W j.1 := by
    ext k
    have hk := congr_fun ham k
    simp only [Matrix.vecMul, dotProduct, Matrix.updateRow_apply, Matrix.of_apply,
      Pi.zero_apply] at hk
    rw [← add_sum_erase Finset.univ
      (fun r : Fin n => a r * if r = ⟨0, hn⟩ then x k else W r k)
      (Finset.mem_univ ⟨0, hn⟩)] at hk
    simp only [↓reduceIte] at hk
    have htail : ∑ r ∈ Finset.univ.erase ⟨0, hn⟩, a r * (if r = ⟨0, hn⟩ then x k else W r k) =
        ∑ j : {i : Fin n // i ≠ ⟨0, hn⟩}, a j.1 * W j.1 k := by
      rw [← sum_coe_sort (Finset.univ.erase (⟨0, hn⟩ : Fin n))]
      exact Fintype.sum_equiv
        { toFun := fun j => ⟨j.1, (mem_erase.mp j.2).1⟩
          invFun := fun j => ⟨j.1, mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun j => by simp [(mem_erase.mp j.2).1])
    rw [htail] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib,
      div_eq_mul_inv, mul_assoc]
    have hmul : ∑ j : {i : Fin n // i ≠ ⟨0, hn⟩}, a j.1 * ((a ⟨0, hn⟩)⁻¹ * W j.1 k) =
        (a ⟨0, hn⟩)⁻¹ * ∑ j : {i : Fin n // i ≠ ⟨0, hn⟩}, a j.1 * W j.1 k := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [hmul]
    have hsum_eq : ∑ j : {i : Fin n // i ≠ ⟨0, hn⟩}, a j.1 * W j.1 k = -(a ⟨0, hn⟩ * x k) := by
      linarith
    rw [hsum_eq]; field_simp [ha_zero]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma exp_one_gt : (2.7 : ℝ) < exp 1 := by
  have h := sum_le_exp_of_nonneg zero_le_one 5
  simp only [sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

private lemma exp_one_lt : exp 1 < 2.72 := by
  let g : ℝ → ℝ := fun x => exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hd : ∀ x : ℝ, HasDerivAt g (-(exp (-x) - (1 - x + x ^ 2 / 2))) x := fun x => by
    have he : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x :=
      ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have hp : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6) (-1 + x - x ^ 2 / 2) x := by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)
      exact (h1.sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by ring)
    exact (he.sub hp).congr_deriv (by ring)
  let h2 : ℝ → ℝ := fun x => exp (-x) - (1 - x + x ^ 2 / 2)
  have hd2 : ∀ x : ℝ, HasDerivAt h2 (-(exp (-x) - (1 - x))) x := fun x => by
    have he : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x :=
      ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have hp : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (-1 + x) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    exact (he.sub hp).congr_deriv (by ring)
  have hh2_le : ∀ x ∈ Icc (0 : ℝ) 1, h2 x ≤ 0 := fun x hx => by
    have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun y _ => (hd2 y).continuousAt.continuousWithinAt)
      (fun y _ => (hd2 y).hasDerivWithinAt)
      (fun y hy => by have _ := hy; linarith [add_one_le_exp (-y)])
    have := ha ⟨le_rfl, zero_le_one⟩ hx hx.1
    have h0 : h2 0 = 0 := by simp [h2]
    linarith
  have hg_ge : 0 ≤ g (1 / 8) := by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y hy => neg_nonneg.mpr (hh2_le y (interior_subset hy)))
    have := hm (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 8 : ℝ) ∈ Icc 0 1) (by norm_num)
    have h0 : g 0 = 0 := by simp [g]
    linarith
  have he8 : exp (1 / 8) ≤ 3072 / 2711 := by
    have hlow : (2711 / 3072 : ℝ) ≤ exp (-(1 / 8 : ℝ)) := by
      have : 1 - (1 / 8 : ℝ) + (1 / 8) ^ 2 / 2 - (1 / 8) ^ 3 / 6 = 2711 / 3072 := by norm_num
      change 0 ≤ exp (-(1 / 8)) - _ at hg_ge; linarith
    rw [exp_neg] at hlow
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2711 / 3072) hlow
    rw [inv_inv] at this; linarith
  have hpow : exp 1 ≤ (3072 / 2711 : ℝ) ^ 8 := by
    have : exp 1 = exp (1 / 8) ^ 8 := by rw [← exp_nat_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ (exp_pos _).le he8 8
  exact hpow.trans_lt (by norm_num)

private lemma pi_bounds_elem : (3.1415 : ℝ) < Real.pi ∧ Real.pi < 3.15 := by
  have hcos2 : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ cos x := fun x hx => by
    let f : ℝ → ℝ := fun t => cos t - (1 - t ^ 2 / 2)
    have hdf : ∀ t : ℝ, HasDerivAt f (t - sin t) t := fun t =>
      ((hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring)
    have hsin_le : ∀ t : ℝ, 0 ≤ t → sin t ≤ t := fun t ht => by
      let s : ℝ → ℝ := fun u => u - sin u
      have hds : ∀ u : ℝ, HasDerivAt s (1 - cos u) u := fun u =>
        (hasDerivAt_id u).sub (hasDerivAt_sin u)
      have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
        (fun u _ => (hds u).continuousAt.continuousWithinAt)
        (fun u _ => (hds u).hasDerivWithinAt)
        (fun u _ => by linarith [Real.cos_le_one u]) (mem_Ici.mpr le_rfl) ht ht
      simp only [s, sin_zero, sub_zero] at this; linarith
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).hasDerivWithinAt)
      (fun t ht => by linarith [hsin_le t (interior_subset ht)]) (mem_Ici.mpr le_rfl) hx hx
    simp only [f, cos_zero] at this; linarith
  have hsin3 : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ sin x := fun x hx => by
    let f : ℝ → ℝ := fun t => sin t - (t - t ^ 3 / 6)
    have hdf : ∀ t : ℝ, HasDerivAt f (cos t - (1 - t ^ 2 / 2)) t := fun t =>
      ((hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).hasDerivWithinAt)
      (fun t ht => by linarith [hcos2 t (interior_subset ht)]) (mem_Ici.mpr le_rfl) hx hx
    simp only [f, sin_zero] at this; linarith
  have hcos4 : ∀ x : ℝ, 0 ≤ x → cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx => by
    let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t
    have hdf : ∀ t : ℝ, HasDerivAt f (sin t - (t - t ^ 3 / 6)) t := fun t =>
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)).congr_deriv (by ring)
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).hasDerivWithinAt)
      (fun t ht => by linarith [hsin3 t (interior_subset ht)]) (mem_Ici.mpr le_rfl) hx hx
    simp only [f, cos_zero] at this; linarith
  have hsin5 : ∀ x : ℝ, 0 ≤ x → sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := fun x hx => by
    let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t
    have hdf : ∀ t : ℝ, HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t) t := fun t =>
      ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)).congr_deriv (by ring)
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hdf t).hasDerivWithinAt)
      (fun t ht => by linarith [hcos4 t (interior_subset ht)]) (mem_Ici.mpr le_rfl) hx hx
    simp only [f, sin_zero] at this; linarith
  have hp6 : sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hx : Real.pi / 6 ≤ 3.1415 / 6 := by linarith
    have hub := hsin5 (Real.pi / 6) (by positivity)
    rw [hp6] at hub
    let p5 : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120
    have hm : p5 (Real.pi / 6) ≤ p5 (3.1415 / 6) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
        (fun t _ => (by fun_prop : Continuous p5).continuousAt.continuousWithinAt)
        (fun t _ => ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv
          (show _ = 1 - t ^ 2 / 2 + t ^ 4 / 24 by ring)).hasDerivWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          have h1 : t ^ 2 ≤ 1 := by nlinarith [ht'.1, ht'.2]
          have h2 : 0 ≤ t ^ 4 := by positivity
          linarith)
        ⟨by positivity, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx
    have hval : p5 (3.1415 / 6) < 1 / 2 := by simp only [p5]; norm_num
    dsimp only [p5] at hm hval; linarith
  · by_contra hge
    have hx : (3.15 / 6 : ℝ) ≤ Real.pi / 6 := by linarith
    have h1 := hsin3 (3.15 / 6) (by norm_num)
    have h2 : (1 / 2 : ℝ) < 3.15 / 6 - (3.15 / 6) ^ 3 / 6 := by norm_num
    have h3 : sin (3.15 / 6) ≤ sin (Real.pi / 6) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
        (by linarith [pi_pos]) hx
    rw [hp6] at h3; linarith

private lemma log_two_bounds_elem : (1 / 2 : ℝ) < log 2 ∧ log 2 < 3 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have : exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← exp_nat_mul]; norm_num; linarith [exp_one_lt]
    nlinarith [exp_pos (1 / 2)]
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have : (2 : ℝ) ^ 4 < exp (3 / 4) ^ 4 := by
      rw [← exp_nat_mul]
      have he3 : exp ((4 : ℕ) * (3 / 4 : ℝ)) = exp 1 ^ 3 := by
        rw [← exp_nat_mul]; congr 1; norm_num
      rw [he3]
      have h3 : (2.7 : ℝ) ^ 3 < exp 1 ^ 3 :=
        pow_lt_pow_left₀ exp_one_gt (by norm_num) (by norm_num)
      linarith [show (2 : ℝ) ^ 4 < (2.7 : ℝ) ^ 3 by norm_num]
    by_contra hle
    have := pow_le_pow_left₀ (exp_pos _).le (le_of_not_gt hle) 4; linarith

private lemma stdNormalCDF_bounds (h : ℝ) : 0 ≤ stdNormalCDF h ∧ stdNormalCDF h ≤ 1 := by
  let _ : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  refine ⟨measureReal_nonneg, ?_⟩
  exact (measureReal_mono (Set.subset_univ (Iic h))).trans_eq (real_univ_one _)

private lemma continuous_stdNormalCDF : Continuous stdNormalCDF := by
  have hwd : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hpdf_eq : ∀ h : ℝ, stdNormalCDF h = ∫ x in Iic h, gaussianPDFReal 0 1 x := by
    intro h
    rw [stdNormalCDF, Measure.real, hwd, withDensity_apply _ measurableSet_Iic]
    have hint : IntegrableOn (gaussianPDFReal 0 1) (Iic h) volume :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => gaussianPDFReal_nonneg 0 1 x)
      hint.aestronglyMeasurable]
    rfl
  refine Metric.continuous_iff.mpr fun a ε hε => ⟨ε, hε, fun b hab => ?_⟩
  have hlip : ∀ u v : ℝ, u ≤ v → stdNormalCDF v - stdNormalCDF u ≤ v - u := by
    intro u v huv
    rw [hpdf_eq v, hpdf_eq u]
    have hi_g := integrable_gaussianPDFReal 0 1
    have hsplit : Iic v = Iic u ∪ Ioc u v := (Iic_union_Ioc_eq_Iic huv).symm
    have hdisj : Disjoint (Iic u) (Ioc u v) := Iic_disjoint_Ioc le_rfl
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hi_g.integrableOn hi_g.integrableOn,
      add_sub_cancel_left]
    have hle1 : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 := by
      intro x
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      have hexp : exp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hpi : 1 ≤ sqrt (2 * Real.pi) :=
        one_le_sqrt.mpr (by linarith [pi_bounds_elem.1])
      have hinv : (sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
      nlinarith [exp_pos (-x ^ 2 / 2)]
    calc ∫ x in Ioc u v, gaussianPDFReal 0 1 x
        ≤ ∫ _x in Ioc u v, (1 : ℝ) := setIntegral_mono_on hi_g.integrableOn
            (integrableOn_const (by simp)) measurableSet_Ioc (fun x _ => hle1 x)
      _ = v - u := by simp [volume_real_Ioc_of_le huv]
  have hmono : ∀ u v : ℝ, u ≤ v → stdNormalCDF u ≤ stdNormalCDF v := fun u v huv =>
    measureReal_mono (Set.Iic_subset_Iic.mpr huv)
  rw [Real.dist_eq] at hab ⊢
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono a b h))]
    exact (hlip a b h).trans_lt (by linarith [(le_abs_self (b - a))])
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono b a h)), neg_sub]
    exact (hlip b a h).trans_lt (by rw [abs_sub_comm] at hab; linarith [le_abs_self (a - b)])

private lemma householder_inv_norm_integral {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∫ M, stdNormalCDF (1 / eNorm (vertexOfSubset Finset.univ (Fintype.card_fin n) M)) ^ m
      ∂gMeas n n =
    sqrt (2 * (n : ℝ) / Real.pi) *
      ∫ h in Ioi (0 : ℝ), exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ m := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn : 0 < sqrt (n : ℝ) := sqrt_pos.mpr hnpos
  let u1 : Fin n → ℝ := fun _ => 1 / sqrt (n : ℝ)
  have hu1 : normSq u1 = 1 := by
    simp only [normSq, u1, one_div, inv_pow, sq_sqrt hnpos.le, sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hnpos.ne'
  let k₀ : Fin n := ⟨0, hn⟩
  obtain ⟨Q, hQ, _, hQu1⟩ := exists_orthMatrix_row_eq k₀ hu1
  have hQ1 : Q.mulVec (fun _ => (1 : ℝ)) = sqrt (n : ℝ) • Pi.single k₀ (1 : ℝ) := by
    have : (fun _ : Fin n => (1 : ℝ)) = sqrt (n : ℝ) • u1 := by ext k; simp [u1, hsn.ne']
    rw [this, Matrix.mulVec_smul, hQu1]
  let Lmap : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) :=
    fun W i k => ∑ j : Fin n, Q.transpose i j * W j k
  have hmpL := measurePreserving_leftOrth (isOrthMatrix_transpose hQ)
  let F : (Fin n → Fin n → ℝ) → ℝ := fun M =>
    stdNormalCDF (1 / eNorm (vertexOfSubset Finset.univ (Fintype.card_fin n) M)) ^ m
  have hF_meas : Measurable F := by
    refine (continuous_stdNormalCDF.measurable.comp ?_).pow_const m
    refine measurable_const.div (Real.continuous_sqrt.measurable.comp ?_)
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp
        (measurable_vertexOfSubset Finset.univ (Fintype.card_fin n))).pow_const 2
  have hintL : ∫ M, F M ∂gMeas n n =
      ∫ W, F (Lmap W) ∂gMeas n n := by
    conv_lhs => rw [← hmpL.map_eq]
    exact integral_map hmpL.aemeasurable hF_meas.aestronglyMeasurable
  change ∫ M, F M ∂gMeas n n = _; rw [hintL]
  let unitCof : (Fin n → Fin n → ℝ) → (Fin n → ℝ) := fun W =>
    (1 / eNorm (tailCofactor W)) • tailCofactor W
  have hae_eq : ∀ᵐ W ∂gMeas n n,
      F (Lmap W) = stdNormalCDF (|dot (unitCof W) (W k₀)| / sqrt (n : ℝ)) ^ m := by
    filter_upwards [ae_hyperplaneGP n n] with W hgpW
    let Un : Finset (Fin n) := Finset.univ
    have hliW : LinearIndependent ℝ (fun i : Un => W i.1) := hgpW Finset.univ (by simp)
    have hli_tail : LinearIndependent ℝ (fun i : {i : Fin n // i ≠ k₀} => W i.1) :=
      Fintype.linearIndependent_iff.mpr fun a ha i => by
        let b : Un → ℝ := fun j =>
          if hj : j.1 ≠ k₀ then a ⟨j.1, hj⟩ else 0
        let emb : {i : Fin n // i ≠ k₀} → Un := fun r => ⟨r.1, Finset.mem_univ r.1⟩
        have hb : ∑ j : Un, b j • W j.1 = 0 := by
          rw [← ha]; symm
          refine Fintype.sum_of_injective emb
            (fun r₁ r₂ h => Subtype.ext (congr_arg (Subtype.val : Un → Fin n) h)) _ _
            (fun j hj => by
              have hjk : j.1 = k₀ := Classical.not_not.mp fun h => hj ⟨⟨j.1, h⟩, rfl⟩
              have h0 : b j = 0 := dif_neg (not_not.mpr hjk)
              rw [h0, zero_smul])
            (fun r => by
              have hr : b (emb r) = a ⟨r.1, r.2⟩ := dif_pos r.2
              rw [hr])
        have := Fintype.linearIndependent_iff.mp hliW b hb ⟨i.1, Finset.mem_univ _⟩
        simpa [b, i.2] using this
    have hcof_ne : tailCofactor W ≠ 0 := tailCofactor_ne_zero hn hli_tail
    have hcof_norm : 0 < eNorm (tailCofactor W) :=
      sqrt_pos.mpr (lt_of_le_of_ne (euclidNormSq_nonneg _)
        (fun h => hcof_ne (dot_self_eq_zero.mp (euclidNormSq_eq_dot _ ▸ h.symm))))
    have hZ_ne : dot (unitCof W) (W k₀) ≠ 0 := by
      simp only [unitCof, dot_smul_left, tailCofactor_dot hn]
      refine mul_ne_zero (one_div_ne_zero hcof_norm.ne') ?_
      have hupd : Matrix.updateRow (Matrix.of W) k₀ (W k₀) = Matrix.of W := by
        ext i j; by_cases hi : i = k₀ <;> simp [Matrix.updateRow_apply, hi]
      rw [hupd]
      intro h0
      rcases Matrix.exists_vecMul_eq_zero_iff.mpr h0 with ⟨a, ha0, ham⟩
      apply ha0; ext i
      refine Fintype.linearIndependent_iff.mp hliW (fun r => a r.1) ?_ ⟨i, Finset.mem_univ i⟩
      ext k
      have hk : ∑ j : Fin n, a j * W j k = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congr_fun ham k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; rw [← hk]
      exact Fintype.sum_equiv
        { toFun := fun r : Un => r.1
          invFun := fun j => ⟨j, Finset.mem_univ j⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun _ => rfl)
    let Z : ℝ := dot (unitCof W) (W k₀)
    let v : Fin n → ℝ := (sqrt (n : ℝ) / Z) • unitCof W
    have hWv : (Matrix.of W).mulVec v = sqrt (n : ℝ) • Pi.single k₀ (1 : ℝ) := by
      ext i
      change dot (W i) v = _; rw [dot_comm, dot_smul_left]
      by_cases hi : i = k₀
      · subst hi; change sqrt (n : ℝ) / Z * Z = _
        rw [div_mul_cancel₀ _ hZ_ne]; simp
      · simp only [unitCof, dot_smul_left, tailCofactor_orth hn W hi, mul_zero,
          Pi.smul_apply, Pi.single_apply, hi, ↓reduceIte, smul_eq_mul]
    have hLv : ∀ i ∈ (Finset.univ : Finset (Fin n)), dot v (Lmap W i) = 1 := by
      intro i _
      have hmat : (Matrix.of (Lmap W)).mulVec v = fun _ => 1 := by
        have hmul : Matrix.of (Lmap W) = Q.transpose * Matrix.of W := rfl
        rw [hmul, ← Matrix.mulVec_mulVec, hWv, ← hQ1, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      rw [dot_comm]; exact congr_fun hmat i
    have hliL : LinearIndependent ℝ (fun i : (Finset.univ : Finset (Fin n)) => Lmap W i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      let a' : Fin n → ℝ := fun r => a ⟨r, Finset.mem_univ r⟩
      have h1 : (Matrix.of W).vecMul (Q.mulVec a') = 0 := by
        ext k
        have hk := congr_fun ha k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Lmap, Matrix.transpose_apply,
          Pi.zero_apply] at hk
        simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Matrix.mulVec, Pi.zero_apply]
        have hk' : ∑ r : Fin n, a' r * ∑ j : Fin n, Q j r * W j k = 0 := by
          rw [← hk]
          exact Fintype.sum_equiv
            { toFun := fun r => ⟨r, Finset.mem_univ r⟩
              invFun := fun r => r.1
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } _ _ (fun _ => rfl)
        rw [← hk']
        simp_rw [sum_mul, mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have hQa : Q.mulVec a' = 0 := funext fun r =>
        Fintype.linearIndependent_iff.mp hliW (fun j => (Q.mulVec a') j.1)
          (funext fun k => by
            have hk := congr_fun h1 k
            simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at hk
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; rw [← hk]
            exact Fintype.sum_equiv
              { toFun := fun s => s.1
                invFun := fun s => ⟨s, Finset.mem_univ s⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ (fun _ => rfl))
          ⟨r, Finset.mem_univ r⟩
      have hback : a' = Q.transpose.mulVec (Q.mulVec a') := by
        rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      rw [hQa, Matrix.mulVec_zero] at hback; exact congr_fun hback i.1
    have hv_eq : v = vertexOfSubset Finset.univ (Fintype.card_fin n) (Lmap W) :=
      (vertexOfSubset_spec (Fintype.card_fin n) hliL).2 v hLv
    have hunit : eNorm (unitCof W) = 1 := by
      have hsq : normSq (unitCof W) = 1 := by
        simp only [normSq, unitCof, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
        change (1 / eNorm (tailCofactor W)) ^ 2 * normSq (tailCofactor W) = 1
        rw [one_div, inv_pow, euclidNorm_sq, inv_mul_cancel₀
            (by have := sq_pos_of_pos hcof_norm; rw [euclidNorm_sq] at this; exact this.ne')]
      simp [eNorm, hsq]
    have hv_norm : 1 / eNorm v = |Z| / sqrt (n : ℝ) := by
      have hvn : eNorm v = sqrt (n : ℝ) / |Z| := by
        have hsq : normSq v = (sqrt (n : ℝ) / Z) ^ 2 * normSq (unitCof W) := by
          simp only [normSq, v, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
        have hu1' : normSq (unitCof W) = 1 := by rw [← euclidNorm_sq, hunit, one_pow]
        rw [hu1', mul_one] at hsq
        rw [eNorm, hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hsn]
      rw [hvn, one_div_div]
    change stdNormalCDF (1 / eNorm (vertexOfSubset _ _ (Lmap W))) ^ m = _
    rw [← hv_eq, hv_norm]
  rw [integral_congr_ae hae_eq]
  let rest := {i : Fin n // i ≠ k₀}
  let eSplit : ((Fin n → ℝ) × (rest → Fin n → ℝ)) ≃ᵐ (Fin n → Fin n → ℝ) :=
    { toFun := fun p i => if hi : i = k₀ then p.1 else p.2 ⟨i, hi⟩
      invFun := fun W => (W k₀, fun i => W i.1)
      left_inv := fun ⟨y, r⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi])
      right_inv := fun W => funext fun i => by by_cases hi : i = k₀ <;> simp [hi]
      measurable_toFun := measurable_pi_lambda _ fun i => by
        change Measurable fun p : (Fin n → ℝ) × (rest → Fin n → ℝ) =>
          if h : i = k₀ then p.1 else p.2 ⟨i, h⟩
        by_cases hi : i = k₀
        · simp_rw [dif_pos hi]; exact measurable_fst
        · simp_rw [dif_neg hi]; exact (measurable_pi_apply (⟨i, hi⟩ : rest)).comp measurable_snd
      measurable_invFun := Measurable.prod (measurable_pi_apply k₀)
        (measurable_pi_lambda _ fun i => measurable_pi_apply i.1) }
  let μrest : Measure (rest → Fin n → ℝ) := Measure.pi fun _ : rest => gaussVec n
  have _ := isProb_gaussVec n
  have hmpS : MeasurePreserving eSplit ((gaussVec n).prod μrest)
      (gMeas n n) := by
    refine ⟨eSplit.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply eSplit.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eSplit ⁻¹' Set.univ.pi s = s k₀ ×ˢ Set.univ.pi (fun i : rest => s i.1) := by
      ext ⟨y, r⟩
      simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, eSplit,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h => ⟨by simpa using h k₀, fun ⟨i, hi⟩ => by simpa [hi] using h i⟩,
        fun ⟨h0, hr⟩ i => by
          by_cases hi : i = k₀
          · subst hi; simpa using h0
          · simpa [hi] using hr ⟨i, hi⟩⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    change gaussVec n (s k₀) * ∏ i : rest, gaussVec n (s i.1) =
      ∏ i : Fin n, gaussVec n (s i)
    rw [← mul_prod_erase Finset.univ (fun i => gaussVec n (s i)) (Finset.mem_univ k₀)]
    congr 1; symm; rw [← prod_coe_sort (Finset.univ.erase k₀)]
    exact Fintype.prod_equiv
      { toFun := fun i => ⟨i.1, (mem_erase.mp i.2).1⟩
        invFun := fun i => ⟨i.1, mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  let G : (Fin n → Fin n → ℝ) → ℝ := fun W =>
    stdNormalCDF (|dot (unitCof W) (W k₀)| / sqrt (n : ℝ)) ^ m
  have hG_meas : Measurable G := by
    have hcof_m : Measurable (tailCofactor (n := n)) := measurable_pi_lambda _ fun k => by
      simp only [tailCofactor, Matrix.det_apply']
      refine Finset.measurable_sum _ fun σ _ =>
        measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)
      by_cases hi0 : (σ i).1 = 0
      · simp only [Matrix.of_apply, hi0, ↓reduceIte]; exact measurable_const
      · simp only [Matrix.of_apply, hi0, ↓reduceIte]
        exact (measurable_pi_apply i).comp (measurable_pi_apply (σ i))
    have huc_m : Measurable unitCof := measurable_pi_lambda _ fun k =>
      (measurable_const.div (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hcof_m).pow_const 2))).mul
        ((measurable_pi_apply k).comp hcof_m)
    refine (continuous_stdNormalCDF.measurable.comp ?_).pow_const m
    refine (continuous_abs.measurable.comp ?_).div measurable_const
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp huc_m).mul
        ((measurable_pi_apply k).comp (measurable_pi_apply k₀))
  have hG_int : Integrable (G ∘ eSplit) ((gaussVec n).prod μrest) := by
    refine Integrable.of_bound (hG_meas.comp eSplit.measurable).aestronglyMeasurable 1
      (Eventually.of_forall fun p => ?_)
    have hb := stdNormalCDF_bounds (|dot (unitCof (eSplit p)) (eSplit p k₀)| / sqrt (n : ℝ))
    change ‖stdNormalCDF _ ^ m‖ ≤ 1; rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hb.1 m)]
    exact pow_le_one₀ hb.1 hb.2
  change ∫ W, G W ∂gMeas n n = _
  let target1D : ℝ := ∫ z : ℝ, stdNormalCDF (|z| / sqrt (n : ℝ)) ^ m ∂gaussianReal 0 1
  have hae_r : ∀ᵐ r ∂μrest, (∫ y, G (eSplit (y, r)) ∂gaussVec n) = target1D := by
    have hae_li : ∀ᵐ r ∂μrest, tailCofactor (eSplit (0, r)) ≠ 0 := by
      have hcof_m0 : Measurable (fun r : rest → Fin n → ℝ => tailCofactor (eSplit (0, r))) :=
        measurable_pi_lambda _ fun k => by
          simp only [tailCofactor, Matrix.det_apply']
          refine Finset.measurable_sum _ fun σ _ =>
            measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)
          by_cases hi0 : (σ i).1 = 0
          · simp only [Matrix.of_apply, hi0, ↓reduceIte]; exact measurable_const
          · have hik : σ i ≠ k₀ := fun h => hi0 (congr_arg Fin.val h)
            simp only [Matrix.of_apply, hi0, ↓reduceIte, eSplit, MeasurableEquiv.coe_mk,
              Equiv.coe_fn_mk, hik, ↓reduceDIte]
            exact (measurable_pi_apply i).comp (measurable_pi_apply (⟨σ i, hik⟩ : rest))
      have hbad_m : MeasurableSet {r : rest → Fin n → ℝ | tailCofactor (eSplit (0, r)) = 0} :=
        (measurableSet_singleton 0).preimage hcof_m0
      have hmp_snd : MeasurePreserving (fun W : Fin n → Fin n → ℝ => fun i : rest => W i.1)
          (gMeas n n) μrest :=
        (MeasureTheory.measurePreserving_snd (μ := gaussVec n) (ν := μrest)).comp hmpS.symm
      rw [ae_iff]
      have hset : {r : rest → Fin n → ℝ | ¬ tailCofactor (eSplit (0, r)) ≠ 0} =
          {r | tailCofactor (eSplit (0, r)) = 0} := by ext r; simp
      rw [hset, ← hmp_snd.measure_preimage hbad_m.nullMeasurableSet]
      refine measure_mono_null (fun W hW => ?_) (ae_iff.mp (ae_hyperplaneGP n n))
      intro hgpW
      have hli_tail : LinearIndependent ℝ (fun i : rest => W i.1) :=
        Fintype.linearIndependent_iff.mpr fun a ha i => by
          let Un : Finset (Fin n) := Finset.univ
          let b : Un → ℝ := fun j =>
            if hj : j.1 ≠ k₀ then a ⟨j.1, hj⟩ else 0
          let emb : rest → Un := fun r => ⟨r.1, Finset.mem_univ r.1⟩
          have hb : ∑ j : Un, b j • W j.1 = 0 := by
            rw [← ha]; symm
            refine Fintype.sum_of_injective emb
              (fun r₁ r₂ h => Subtype.ext (congr_arg (Subtype.val : Un → Fin n) h)) _ _
              (fun j hj => by
                have hjk : j.1 = k₀ := Classical.not_not.mp fun h => hj ⟨⟨j.1, h⟩, rfl⟩
                have h0 : b j = 0 := dif_neg (not_not.mpr hjk)
                rw [h0, zero_smul])
              (fun r => by
                have hr : b (emb r) = a ⟨r.1, r.2⟩ := dif_pos r.2
                rw [hr])
          simpa [b, i.2] using Fintype.linearIndependent_iff.mp (hgpW Finset.univ (by simp)) b hb
              ⟨i.1, Finset.mem_univ _⟩
      have heq_cof : tailCofactor (eSplit (0, fun i : rest => W i.1)) = tailCofactor W := by
        ext k; simp only [tailCofactor]; congr 1; ext i j
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · have hik : i ≠ k₀ := fun h => hi0 (congr_arg Fin.val h)
          simp [hi0, eSplit, hik]
      exact tailCofactor_ne_zero hn hli_tail (heq_cof ▸ hW)
    filter_upwards [hae_li] with r hr
    have hcof_indep : ∀ y : Fin n → ℝ,
        tailCofactor (eSplit (y, r)) = tailCofactor (eSplit (0, r)) := by
      intro y; ext k; simp only [tailCofactor]; congr 1; ext i j
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · have hik : i ≠ k₀ := fun h => hi0 (congr_arg Fin.val h)
        simp [hi0, eSplit, hik]
    let u : Fin n → ℝ := unitCof (eSplit (0, r))
    have hu : normSq u = 1 := by
      have hpos : 0 < normSq (tailCofactor (eSplit (0, r))) :=
        lt_of_le_of_ne (euclidNormSq_nonneg _)
          (fun h => hr (dot_self_eq_zero.mp (euclidNormSq_eq_dot _ ▸ h.symm)))
      simp only [normSq, u, unitCof, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
      change (1 / eNorm (tailCofactor (eSplit (0, r)))) ^ 2 *
        normSq (tailCofactor (eSplit (0, r))) = 1
      rw [one_div, inv_pow, euclidNorm_sq, inv_mul_cancel₀ hpos.ne']
    have hfn : ∀ y : Fin n → ℝ,
        G (eSplit (y, r)) = stdNormalCDF (|dot u y| / sqrt (n : ℝ)) ^ m := by
      intro y
      have huc : unitCof (eSplit (y, r)) = u := by simp [unitCof, u, hcof_indep y]
      have hy0 : eSplit (y, r) k₀ = y := by simp [eSplit]
      simp [G, huc, hy0]
    simp_rw [hfn]
    have h1d : Measurable (fun z : ℝ => stdNormalCDF (|z| / sqrt (n : ℝ)) ^ m) :=
      (continuous_stdNormalCDF.measurable.comp
        (continuous_abs.measurable.div measurable_const)).pow_const m
    have hdot_m : Measurable (fun y : Fin n → ℝ => dot u y) :=
      Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
    rw [← integral_map hdot_m.aemeasurable h1d.aestronglyMeasurable, map_dot_stdGaussianVec hn hu]
  have hprod_eq : ∫ W, G W ∂gMeas n n = target1D := by
    rw [← hmpS.integral_comp eSplit.measurableEmbedding]
    exact (integral_prod_symm (G ∘ eSplit) hG_int).trans
      ((integral_congr_ae hae_r).trans (by rw [integral_const, real_univ_one _, one_smul]))
  rw [hprod_eq]; simp only [target1D]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have hpdf : ∀ z : ℝ, (gaussianPDF 0 1 z).toReal • (stdNormalCDF (|z| / sqrt (n : ℝ)) ^ m) =
      (sqrt (2 * Real.pi))⁻¹ *
        (exp (-z ^ 2 / 2) * stdNormalCDF (|z| / sqrt (n : ℝ)) ^ m) := by
    intro z
    simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc]
  simp_rw [hpdf, integral_const_mul]
  let g : ℝ → ℝ := fun z => exp (-z ^ 2 / 2) * stdNormalCDF (|z| / sqrt (n : ℝ)) ^ m
  have hg_int : Integrable g volume := by
    refine ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).mono' ?_
      (Eventually.of_forall fun z => ?_))
    · exact ((continuous_exp.comp (by fun_prop)).mul
        ((continuous_stdNormalCDF.comp (continuous_abs.div_const _)).pow m)).aestronglyMeasurable
    · have hb := stdNormalCDF_bounds (|z| / sqrt (n : ℝ))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hb.1 m))]
      have heq : -z ^ 2 / 2 = -(1 / 2) * z ^ 2 := by ring
      rw [heq]; exact mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ hb.1 hb.2)
  have hsymm : ∫ z : ℝ, g z = 2 * ∫ z in Ioi (0 : ℝ), g z := by
    have hsplit : ∫ z : ℝ, g z = (∫ z in Iic (0 : ℝ), g z) + (∫ z in Ioi (0 : ℝ), g z) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hneg : ∫ z in Iic (0 : ℝ), g z = ∫ z in Ioi (0 : ℝ), g z := by
      have hn0 := integral_comp_neg_Ioi (0 : ℝ) g
      simp only [neg_zero] at hn0; rw [← hn0]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ => by simp [g]
    linarith
  change (sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, g z = _; rw [hsymm]
  have hchg : ∫ z in Ioi (0 : ℝ), g z = sqrt (n : ℝ) *
        ∫ h in Ioi (0 : ℝ), exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ m := by
    have hsmul := MeasureTheory.integral_comp_mul_left_Ioi g (0 : ℝ) hsn
    simp only [mul_zero, smul_eq_mul] at hsmul
    have h1 : ∫ h in Ioi (0 : ℝ), g (sqrt (n : ℝ) * h) =
        ∫ h in Ioi (0 : ℝ), exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ m := by
      refine setIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
      have hpos : 0 < h := hh
      simp only [g, abs_of_pos (mul_pos hsn hpos), mul_div_cancel_left₀ h hsn.ne', mul_pow,
        sq_sqrt hnpos.le]
      congr 2; ring
    rw [← h1, hsmul, ← mul_assoc, mul_inv_cancel₀ hsn.ne', one_mul]
  rw [hchg]
  have hconst : (sqrt (2 * Real.pi))⁻¹ * (2 * sqrt (n : ℝ)) =
      sqrt (2 * (n : ℝ) / Real.pi) := by
    have hpi : 0 < Real.pi := pi_pos
    rw [sqrt_div (by positivity), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs2 : 0 < sqrt 2 := sqrt_pos.mpr (by norm_num)
    have hsp : 0 < sqrt Real.pi := sqrt_pos.mpr hpi
    field_simp [hs2.ne', hsp.ne']; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← mul_assoc, ← hconst]; ring

private lemma expected_vertexCount_eq_aux {n N : ℕ} (hn : 1 ≤ n) (_hN : n ≤ N) :
    ∫ X, (vertexCount X : ℝ) ∂gMeas n N =
      (Nat.choose N n : ℝ) * sqrt (2 * (n : ℝ) / Real.pi) * ∫ h in Ioi (0 : ℝ),
          exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n) := by
  let _ := isProb_gaussVec n
  let _ := isProb_gMeas n N
  let S := (Finset.univ : Finset (Fin N)).powersetCard n
  let EV (I : Finset (Fin N)) (hI : I.card = n) : Set (Fin N → Fin n → ℝ) :=
    {X | LinearIndependent ℝ (fun i : I => X i.1) ∧
      ∀ j : Fin N, j ∉ I → dot (vertexOfSubset I hI X) (X j) ≤ 1}
  have hae_decomp : ∀ᵐ X ∂gMeas n N, (vertexCount X : ℝ) =
        ∑ I : S, (EV I.1 (mem_powersetCard.mp I.2).2).indicator (fun _ => (1 : ℝ)) X := by
    filter_upwards [ae_polytopeGP n N] with X hgp
    have hfin := (finite_and_vertexCount_le_choose hgp).1
    let _ : Fintype (polytopeVertices (hPoly X)) := hfin.fintype
    have := Classical.decEq (Fin N)
    let decE : DecidablePred (fun I : S =>
      X ∈ EV I.1 (mem_powersetCard.mp I.2).2) := Classical.decPred _
    let good : Finset S := @Finset.filter S _ decE Finset.univ
    have hmg : ∀ I : S, I ∈ good ↔ X ∈ EV I.1 (mem_powersetCard.mp I.2).2 := fun I => by
      have hf := @mem_filter S (fun J => X ∈ EV J.1 (mem_powersetCard.mp J.2).2)
        decE Finset.univ I
      exact hf.trans (and_iff_right (Finset.mem_univ I))
    have hsum : (∑ I : S, (EV I.1 (mem_powersetCard.mp I.2).2).indicator
        (fun _ => (1 : ℝ)) X) = (good.card : ℝ) := by
      have ht : ∀ I : S, (EV I.1 (mem_powersetCard.mp I.2).2).indicator
          (fun _ => (1 : ℝ)) X = @ite ℝ (X ∈ EV I.1 (mem_powersetCard.mp I.2).2)
          (decE I) 1 0 := fun I => by
        by_cases hx : X ∈ EV I.1 (mem_powersetCard.mp I.2).2
        · rw [Set.indicator_of_mem hx, @if_pos _ (decE I) hx]
        · rw [Set.indicator_of_notMem hx, @if_neg _ (decE I) hx]
      simp_rw [ht]; rw [@Finset.sum_boole S ℝ _ _ decE Finset.univ]
    rw [hsum]
    have hvc : vertexCount X = Fintype.card (polytopeVertices (hPoly X)) :=
      Nat.card_eq_fintype_card
    rw [hvc]; norm_cast; rw [← Finset.card_univ]
    refine Finset.card_bij (fun v _ => ⟨activeSet X v.1, mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ((isPolytopeVertex_iff_activeSet_card hgp v.1).mp v.2).2⟩⟩)
      (fun v _ => (hmg _).mpr (by
        have hvC := ((isPolytopeVertex_iff_activeSet_card hgp v.1).mp v.2).2
        have hli := hgp.1 _ hvC.le
        have hveq := (vertexOfSubset_spec hvC hli).2 v.1 (fun i hi => mem_activeSet.mp hi)
        exact ⟨hli, fun j _ => hveq ▸ v.2.1 j⟩))
      (fun u _ v _ heq => Subtype.ext
        (activeSet_injective_on_vertices hgp u.2 v.2 (congr_arg Subtype.val heq)))
      (fun I hIg => by
        have hIc := (mem_powersetCard.mp I.2).2
        have hx : X ∈ EV I.1 hIc := (hmg I).mp hIg
        let v := vertexOfSubset I.1 hIc X
        have hvI := (vertexOfSubset_spec hIc hx.1).1
        have hact : activeSet X v = I.1 :=
          (eq_of_subset_of_card_le (fun i hi => mem_activeSet.mpr (hvI i hi))
            (hIc.symm ▸ hgp.2.1 v)).symm
        exact ⟨⟨v, (isPolytopeVertex_iff_activeSet_card hgp v).mpr
          ⟨fun i => if hi : i ∈ I.1 then (hvI i hi).le else hx.2 i hi, hact.symm ▸ hIc⟩⟩,
          Finset.mem_univ _, Subtype.ext hact⟩)
  have hprob_I : ∀ (I : Finset (Fin N)) (hI : I.card = n),
      ∫ X, (EV I hI).indicator (fun _ => (1 : ℝ)) X ∂gMeas n N =
        sqrt (2 * (n : ℝ) / Real.pi) * ∫ h in Ioi (0 : ℝ),
            exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n) := by
    intro I hI
    let eI : Fin n ≃ I := (equivFinOfCardEq hI).symm
    have hcompl_c : (Finset.univ \ I).card = N - n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
        Fintype.card_fin, hI]
    let eC : Fin (N - n) ≃ (Finset.univ \ I : Finset (Fin N)) :=
      (equivFinOfCardEq hcompl_c).symm
    let _ := isProb_gMeas n n
    let _ := isProb_gMeas n (N - n)
    let eAll : ((Fin n → Fin n → ℝ) × (Fin (N - n) → Fin n → ℝ)) ≃ᵐ (Fin N → Fin n → ℝ) :=
      { toFun := fun p j =>
          if hj : j ∈ I then p.1 (eI.symm ⟨j, hj⟩)
          else p.2 (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
        invFun := fun X => (fun r => X (eI r).1, fun s => X (eC s).1)
        left_inv := fun ⟨A, B⟩ => Prod.ext
          (funext fun r => by simp [(eI r).2])
          (funext fun s => by
            have hs : (eC s).1 ∉ I := (Finset.mem_sdiff.mp (eC s).2).2
            simp [hs])
        right_inv := fun X => funext fun j => by by_cases hj : j ∈ I <;> simp [hj]
        measurable_toFun := measurable_pi_lambda _ fun j => by
          change Measurable fun p : (Fin n → Fin n → ℝ) × (Fin (N - n) → Fin n → ℝ) =>
            if h : j ∈ I then p.1 (eI.symm ⟨j, h⟩)
            else p.2 (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩)
          by_cases hj : j ∈ I
          · simp_rw [dif_pos hj]; exact (measurable_pi_apply (eI.symm ⟨j, hj⟩)).comp measurable_fst
          · simp_rw [dif_neg hj]
            exact (measurable_pi_apply
              (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)).comp measurable_snd
        measurable_invFun := Measurable.prod
          (measurable_pi_lambda _ fun r => measurable_pi_apply (eI r).1)
          (measurable_pi_lambda _ fun s => measurable_pi_apply (eC s).1) }
    have hmpA : MeasurePreserving eAll
        ((gMeas n n).prod (gMeas n (N - n)))
        (gMeas n N) := by
      refine ⟨eAll.measurable, ?_⟩
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply eAll.measurable (MeasurableSet.univ_pi hs)]
      have hpre : eAll ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun r => s (eI r).1) ×ˢ Set.univ.pi (fun t => s (eC t).1) := by
        ext ⟨A, B⟩
        simp only [mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, eAll,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        refine ⟨fun h => ⟨fun r => by simpa [(eI r).2] using h (eI r).1, fun t => by
            have ht : (eC t).1 ∉ I := (Finset.mem_sdiff.mp (eC t).2).2
            simpa [ht] using h (eC t).1⟩,
          fun ⟨h1, h2⟩ j => by
            by_cases hj : j ∈ I
            · simpa [hj] using h1 (eI.symm ⟨j, hj⟩)
            · simpa [hj] using h2 (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)⟩
      rw [hpre, Measure.prod_prod, gaussianHalfspace_eq_pi, gaussianHalfspace_eq_pi,
        Measure.pi_pi, Measure.pi_pi]
      have h1 : (∏ r : Fin n, gaussVec n (s (eI r).1)) = ∏ j ∈ I, gaussVec n (s j) := by
        rw [← prod_coe_sort I]; exact Fintype.prod_equiv eI _ _ (fun _ => rfl)
      have h2 : (∏ t : Fin (N - n), gaussVec n (s (eC t).1)) =
          ∏ j ∈ Finset.univ \ I, gaussVec n (s j) := by
        rw [← prod_coe_sort (Finset.univ \ I)]
        exact Fintype.prod_equiv eC _ _ (fun _ => rfl)
      rw [h1, h2, ← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ I)]
      rfl
    let vA : (Fin n → Fin n → ℝ) → (Fin n → ℝ) := vertexOfSubset Finset.univ (Fintype.card_fin n)
    let goodP : Set ((Fin n → Fin n → ℝ) × (Fin (N - n) → Fin n → ℝ)) :=
      {p | ∀ t : Fin (N - n), dot (vA p.1) (p.2 t) ≤ 1}
    have hgoodP_m : MeasurableSet goodP := by
      have : goodP = ⋂ t : Fin (N - n), {p | dot (vA p.1) (p.2 t) ≤ 1} := by ext p; simp [goodP]
      rw [this]
      refine MeasurableSet.iInter fun t => measurableSet_le ?_ measurable_const
      exact Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply k).comp
          ((measurable_vertexOfSubset Finset.univ (Fintype.card_fin n)).comp measurable_fst)).mul
        ((measurable_pi_apply k).comp ((measurable_pi_apply t).comp measurable_snd))
    have hint_eq : ∫ X, (EV I hI).indicator (fun _ => (1 : ℝ)) X ∂gMeas n N =
        ∫ p, goodP.indicator (fun _ => (1 : ℝ)) p
          ∂(gMeas n n).prod (gMeas n (N - n)) := by
      rw [← hmpA.integral_comp eAll.measurableEmbedding]
      refine integral_congr_ae ?_
      have haeA : ∀ᵐ p ∂(gMeas n n).prod (gMeas n (N - n)),
          HyperplaneGP p.1 :=
        (MeasureTheory.measurePreserving_fst (μ := gMeas n n)
          (ν := gMeas n (N - n))).quasiMeasurePreserving.ae
          (ae_hyperplaneGP n n)
      filter_upwards [haeA] with ⟨A, B⟩ hgpA
      let Un : Finset (Fin n) := Finset.univ
      have hli : LinearIndependent ℝ (fun r : Un => A r.1) := hgpA Finset.univ (by simp)
      have hliI : LinearIndependent ℝ (fun i : I => eAll (A, B) i.1) :=
        Fintype.linearIndependent_iff.mpr fun a ha i => by
          let b : Un → ℝ := fun r => a (eI r.1)
          have hb : ∑ r : Un, b r • A r.1 = 0 := by
            rw [← ha]; symm
            exact Fintype.sum_equiv
              { toFun := fun i => ⟨eI.symm i, Finset.mem_univ _⟩
                invFun := fun r => eI r.1
                left_inv := fun i => eI.apply_symm_apply i
                right_inv := fun r => Subtype.ext (eI.symm_apply_apply r.1) }
              _ _ (fun j => by simp [b, eAll, j.2])
          simpa [b] using Fintype.linearIndependent_iff.mp hli b hb ⟨eI.symm i, Finset.mem_univ _⟩
      have hveq : vertexOfSubset I hI (eAll (A, B)) = vA A := by
        have hA_spec := (vertexOfSubset_spec (Fintype.card_fin n) hli).1
        refine ((vertexOfSubset_spec hI hliI).2 (vA A) fun i hi => ?_).symm
        have : eAll (A, B) i = A (eI.symm ⟨i, hi⟩) := by simp [eAll, hi]
        rw [this]; exact hA_spec _ (Finset.mem_univ _)
      have hiff : eAll (A, B) ∈ EV I hI ↔ (A, B) ∈ goodP := by
        refine ⟨fun ⟨_, h⟩ t => ?_, fun h => ⟨hliI, fun j hj => ?_⟩⟩
        · have ht : (eC t).1 ∉ I := (Finset.mem_sdiff.mp (eC t).2).2
          have h1 := h (eC t).1 ht; rw [hveq] at h1
          have h2 : eAll (A, B) (eC t).1 = B t := by simp [eAll, ht]
          rwa [h2] at h1
        · rw [hveq]
          have h1 := h (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
          have h2 : eAll (A, B) j =
              B (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩) := by simp [eAll, hj]
          rwa [h2]
      by_cases hp : (A, B) ∈ goodP
      · simp [hp, hiff.mpr hp]
      · have hnp : eAll (A, B) ∉ EV I hI := fun h => hp (hiff.mp h)
        simp [hp, hnp]
    rw [hint_eq, integral_prod _ ((integrable_const (1 : ℝ)).indicator hgoodP_m)]
    have hinner : ∀ᵐ A ∂gMeas n n,
        (∫ B, goodP.indicator (fun _ => (1 : ℝ)) (A, B) ∂gMeas n (N - n)) =
          stdNormalCDF (1 / eNorm (vA A)) ^ (N - n) := by
      filter_upwards [ae_hyperplaneGP n n] with A hgpA
      have hli := hgpA Finset.univ (by simp)
      have hv_ne : vA A ≠ 0 := by
        intro h0
        have := (vertexOfSubset_spec (Fintype.card_fin n) hli).1 ⟨0, hn⟩ (Finset.mem_univ _)
        change dot (vA A) (A ⟨0, hn⟩) = 1 at this; rw [h0, dot_zero_left] at this; norm_num at this
      have hvn : 0 < eNorm (vA A) := sqrt_pos.mpr (lt_of_le_of_ne (euclidNormSq_nonneg _)
          (fun h => hv_ne (dot_self_eq_zero.mp (euclidNormSq_eq_dot _ ▸ h.symm))))
      let u : Fin n → ℝ := (1 / eNorm (vA A)) • vA A
      have hu : normSq u = 1 := by
        simp only [normSq, u, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
        change (1 / eNorm (vA A)) ^ 2 * normSq (vA A) = 1
        rw [one_div, inv_pow, euclidNorm_sq, inv_mul_cancel₀
            (by have := sq_pos_of_pos hvn; rw [euclidNorm_sq] at this; exact this.ne')]
      let sA : Set (Fin n → ℝ) := {x | dot u x ≤ 1 / eNorm (vA A)}
      have hset : {B : Fin (N - n) → Fin n → ℝ | (A, B) ∈ goodP} =
          Set.univ.pi (fun _ : Fin (N - n) => sA) := by
        ext B; simp only [goodP, Set.mem_pi, Set.mem_univ, forall_const, sA, u, dot_smul_left]
        refine forall_congr' fun t =>
          ⟨fun h => by simpa [one_div] using mul_le_mul_of_nonneg_left h (by positivity),
           fun h => by
             have := mul_le_mul_of_nonneg_left h hvn.le
             field_simp [hvn.ne'] at this; linarith⟩
      have hmeasB : MeasurableSet {B | (A, B) ∈ goodP} :=
        hgoodP_m.preimage (measurable_const.prodMk measurable_id)
      have hind : (fun B => goodP.indicator (fun _ => (1 : ℝ)) (A, B)) =
          {B | (A, B) ∈ goodP}.indicator (fun _ => (1 : ℝ)) := by
        ext B; by_cases h : (A, B) ∈ goodP <;> simp [h]
      rw [hind, integral_indicator_const _ hmeasB, smul_eq_mul, mul_one, Measure.real, hset,
        gaussianHalfspace_eq_pi, Measure.pi_pi, prob_dot_le_eq_stdNormalCDF hn hu,
        prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (stdNormalCDF_bounds _).1,
        ENNReal.toReal_ofReal (pow_nonneg (stdNormalCDF_bounds _).1 _)]
    rw [integral_congr_ae hinner, householder_inv_norm_integral hn (N - n)]
  have hEV_int : ∀ (I : Finset (Fin N)) (hI : I.card = n),
      Integrable ((EV I hI).indicator (fun _ => (1 : ℝ))) (gMeas n N) := by
    intro I hI
    let EV' : Set (Fin N → Fin n → ℝ) :=
      {X | ∀ j : Fin N, j ∉ I → dot (vertexOfSubset I hI X) (X j) ≤ 1}
    have hm' : MeasurableSet EV' := by
      have : EV' = ⋂ j ∈ Finset.univ \ I, {X | dot (vertexOfSubset I hI X) (X j) ≤ 1} := by
        ext X; simp [EV']
      rw [this]
      exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le
        (Finset.measurable_sum _ fun k _ =>
          ((measurable_pi_apply k).comp (measurable_vertexOfSubset I hI)).mul
            ((measurable_pi_apply k).comp (measurable_pi_apply j))) measurable_const
    refine ((integrable_const (1 : ℝ)).indicator hm').congr ?_
    filter_upwards [ae_hyperplaneGP n N] with X hgp
    have hiff : X ∈ EV' ↔ X ∈ EV I hI := ⟨fun h => ⟨hgp I hI.le, h⟩, And.right⟩
    by_cases hx : X ∈ EV'
    · simp [hx, hiff.mp hx]
    · have hnx : X ∉ EV I hI := fun h => hx (hiff.mpr h)
      simp [hx, hnx]
  rw [integral_congr_ae hae_decomp,
    integral_finsetSum _ fun I _ => hEV_int I.1 (mem_powersetCard.mp I.2).2]
  have hsum_eq : (∑ I : S, ∫ X, (EV I.1 (mem_powersetCard.mp I.2).2).indicator
      (fun _ => (1 : ℝ)) X ∂gMeas n N) =
      (S.card : ℝ) * (sqrt (2 * (n : ℝ) / Real.pi) * ∫ h in Ioi (0 : ℝ),
          exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n)) := by
    simp_rw [hprob_I]; simp
  rw [hsum_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma integrable_of_ae_le_const {n N : ℕ} {f : (Fin N → Fin n → ℝ) → ℕ} (C : ℕ)
    (hmeas : AEStronglyMeasurable (fun X => (f X : ℝ)) (gMeas n N))
    (hle : ∀ᵐ X ∂gMeas n N, f X ≤ C) :
    Integrable (fun X => (f X : ℝ)) (gMeas n N) := by
  let _ := isProb_gMeas n N
  refine Integrable.of_bound hmeas (C : ℝ) ?_
  filter_upwards [hle] with X hX
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hX

private lemma sum_ind_eq_card {ι α : Type*} [Fintype ι] (s : ι → Set α) (x : α)
    (d : DecidablePred (fun i : ι => x ∈ s i)) :
    (∑ i : ι, (s i).indicator (fun _ => (1 : ℝ)) x) =
      ((@Finset.filter ι (fun i => x ∈ s i) d Finset.univ).card : ℝ) := by
  have ht : ∀ i : ι, (s i).indicator (fun _ => (1 : ℝ)) x =
      @ite ℝ (x ∈ s i) (d i) 1 0 := fun i => by
    by_cases hx : x ∈ s i
    · rw [Set.indicator_of_mem hx, @if_pos _ (d i) hx]
    · rw [Set.indicator_of_notMem hx, @if_neg _ (d i) hx]
  simp_rw [ht]
  rw [@Finset.sum_boole ι ℝ _ (fun i => x ∈ s i) d Finset.univ]

private lemma measurableSet_vertexFeasible {n N : ℕ} (I : Finset (Fin N)) (hI : I.card = n) :
    MeasurableSet {X : Fin N → Fin n → ℝ |
      ∀ j : Fin N, j ∉ I → dot (vertexOfSubset I hI X) (X j) ≤ 1} := by
  have heq : {X : Fin N → Fin n → ℝ | ∀ j : Fin N, j ∉ I → dot (vertexOfSubset I hI X) (X j) ≤ 1} =
      ⋂ j ∈ Finset.univ \ I, {X | dot (vertexOfSubset I hI X) (X j) ≤ 1} := by
    ext X; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le
    (Finset.measurable_sum _ fun l _ =>
      ((measurable_pi_apply l).comp (measurable_vertexOfSubset I hI)).mul
        ((measurable_pi_apply l).comp (measurable_pi_apply j))) measurable_const

private lemma integrable_vertexPred {n N : ℕ} {P : (Fin n → ℝ) → Prop}
    (hP : MeasurableSet {v : Fin n → ℝ | P v}) :
    Integrable (fun X : Fin N → Fin n → ℝ =>
      (Nat.card {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ P v} : ℝ))
      (gMeas n N) := by
  let S := (Finset.univ : Finset (Fin N)).powersetCard n
  let ev (I : S) : Set (Fin N → Fin n → ℝ) :=
    let hIc := (mem_powersetCard.mp I.2).2
    {X | (∀ j ∉ I.1, dot (vertexOfSubset I.1 hIc X) (X j) ≤ 1) ∧ P (vertexOfSubset I.1 hIc X)}
  have hfn_m : Measurable (fun X => ∑ I : S, (ev I).indicator (fun _ => (1 : ℝ)) X) :=
    Finset.measurable_sum _ fun I _ => measurable_const.indicator
      ((measurableSet_vertexFeasible I.1 _).inter (hP.preimage (measurable_vertexOfSubset I.1 _)))
  refine integrable_of_ae_le_const (Nat.choose N n) (hfn_m.aestronglyMeasurable.congr ?_)
    ((ae_polytopeGP n N).mono fun X hgp =>
      (Nat.card_mono (finite_and_vertexCount_le_choose hgp).1 fun _ h => h.1).trans
        (finite_and_vertexCount_le_choose hgp).2)
  filter_upwards [ae_polytopeGP n N] with X hgp
  have := Classical.decEq (Fin N)
  let Vset := {v : Fin n → ℝ | IsPolytopeVertex (hPoly X) v ∧ P v}
  let _ : Fintype Vset := ((finite_and_vertexCount_le_choose hgp).1.subset fun _ h => h.1).fintype
  let decI : DecidablePred (fun I : S => X ∈ ev I) := Classical.decPred _
  let good : Finset S := @Finset.filter S (fun I => X ∈ ev I) decI Finset.univ
  have hmem_g : ∀ I : S, I ∈ good ↔ X ∈ ev I := fun I => by
    simp [good, @mem_filter S _ decI]
  have h1 : (∑ I : S, (ev I).indicator (fun _ => (1 : ℝ)) X) = (good.card : ℝ) :=
    sum_ind_eq_card ev X decI
  rw [h1, show Nat.card Vset = Fintype.card Vset from Nat.card_eq_fintype_card]
  norm_cast; symm; rw [← Finset.card_univ]
  refine Finset.card_bij (fun v _ => ⟨activeSet X v.1, mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ((isPolytopeVertex_iff_activeSet_card hgp v.1).mp v.2.1).2⟩⟩)
    (fun v _ => (hmem_g _).mpr (by
      have hc := ((isPolytopeVertex_iff_activeSet_card hgp v.1).mp v.2.1).2
      have he := (vertexOfSubset_spec hc (hgp.1 _ hc.le)).2 v.1 (fun i hi => mem_activeSet.mp hi)
      exact ⟨fun j _ => he ▸ v.2.1.1 j, he ▸ v.2.2⟩))
    (fun u _ v _ h => Subtype.ext
      (activeSet_injective_on_vertices hgp u.2.1 v.2.1 (congr_arg Subtype.val h)))
    (fun I hIg => by
      have hIc := (mem_powersetCard.mp I.2).2
      rcases (hmem_g I).mp hIg with ⟨hfeas, hPv⟩
      let v := vertexOfSubset I.1 hIc X
      have hvI := (vertexOfSubset_spec hIc (hgp.1 I.1 hIc.le)).1
      have hact : activeSet X v = I.1 :=
        (eq_of_subset_of_card_le (fun i hi => mem_activeSet.mpr (hvI i hi))
          (hIc.symm ▸ hgp.2.1 v)).symm
      exact ⟨⟨v, (isPolytopeVertex_iff_activeSet_card hgp v).mpr
        ⟨fun i => if hi : i ∈ I.1 then (hvI i hi).le else hfeas i hi, hact.symm ▸ hIc⟩, hPv⟩,
        Finset.mem_univ _, Subtype.ext hact⟩)

private lemma integrable_vertexCount (n N : ℕ) :
    Integrable (fun X : Fin N → Fin n → ℝ => (vertexCount X : ℝ))
      (gMeas n N) := by
  simpa [vertexCount, polytopeVertices] using
    integrable_vertexPred (n := n) (N := N) (P := fun _ => True) MeasurableSet.univ

private lemma stdNormalCDF_eq_integral (h : ℝ) :
    stdNormalCDF h = ∫ x in Iic h, gaussianPDFReal 0 1 x := by
  rw [stdNormalCDF, Measure.real, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Iic,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => gaussianPDFReal_nonneg 0 1 x)
      (integrable_gaussianPDFReal 0 1).integrableOn.aestronglyMeasurable]
  rfl

private lemma one_sub_stdNormalCDF_eq (h : ℝ) :
    1 - stdNormalCDF h = ∫ x in Ioi h, gaussianPDFReal 0 1 x := by
  have hi := integrable_gaussianPDFReal 0 1
  have htot : ∫ x : ℝ, gaussianPDFReal 0 1 x = 1 :=
    integral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  have hsplit : (∫ x in Iic h, gaussianPDFReal 0 1 x) +
      (∫ x in Ioi h, gaussianPDFReal 0 1 x) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hi.integrableOn hi.integrableOn, Set.Iic_union_Ioi, setIntegral_univ, htot]
  rw [stdNormalCDF_eq_integral h]; linarith

private lemma gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (sqrt (2 * Real.pi))⁻¹ * exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

private lemma stdNormalCDF_mono {a b : ℝ} (hab : a ≤ b) : stdNormalCDF a ≤ stdNormalCDF b :=
  measureReal_mono (Set.Iic_subset_Iic.mpr hab)

private lemma integral_Ioi_mul_exp_neg_sq {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IntegrableOn (fun x : ℝ => x * exp (-a * x ^ 2 / 2)) (Ioi c) volume ∧
    ∫ x in Ioi c, x * exp (-a * x ^ 2 / 2) = exp (-a * c ^ 2 / 2) / a := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => -exp (-a * t ^ 2 / 2) / a)
      (x * exp (-a * x ^ 2 / 2)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2 / 2) (-a * x) x :=
      (((hasDerivAt_pow 2 x).const_mul (-a)).div_const 2).congr_deriv (by push_cast; ring)
    exact (((hasDerivAt_exp _).comp x h1).neg.div_const a).congr_deriv (by field_simp [ha.ne'])
  have hcont : Continuous (fun x : ℝ => x * exp (-a * x ^ 2 / 2)) := by fun_prop
  have hnn : ∀ x ∈ Ioi c, 0 ≤ x * exp (-a * x ^ 2 / 2) := fun x hx =>
    mul_nonneg (hc.trans (le_of_lt hx)) (exp_pos _).le
  refine ⟨?_, ?_⟩
  · refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (exp (-a * c ^ 2 / 2) / a) c (fun _ => hcont.integrableOn_Ioc) tendsto_id
      (Eventually.of_forall fun b => ?_)
    dsimp only [id]
    rcases le_total c b with hcb | hcb
    · have hval : ∫ x in Ioc c b, ‖x * exp (-a * x ^ 2 / 2)‖ =
          -exp (-a * b ^ 2 / 2) / a - (-exp (-a * c ^ 2 / 2) / a) := by
        rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx => Real.norm_of_nonneg (hnn x hx.1)),
          ← intervalIntegral.integral_of_le hcb]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          (hcont.intervalIntegrable c b)
      rw [intervalIntegral.integral_of_le hcb, hval]
      have hpos : 0 < exp (-a * b ^ 2 / 2) / a := by positivity
      have halg : -exp (-a * b ^ 2 / 2) / a - (-exp (-a * c ^ 2 / 2) / a) =
          exp (-a * c ^ 2 / 2) / a - exp (-a * b ^ 2 / 2) / a := by ring
      rw [halg]; linarith
    · rw [intervalIntegral.integral_of_ge hcb]
      have h1 : 0 ≤ ∫ x in Ioc b c, ‖x * exp (-a * x ^ 2 / 2)‖ :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _
      have h2 : 0 < exp (-a * c ^ 2 / 2) / a := by positivity
      linarith
  · have htend : Tendsto (fun t : ℝ => -exp (-a * t ^ 2 / 2) / a) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = -0 / a by simp]
      refine (Filter.Tendsto.neg (tendsto_exp_atBot.comp ?_)).div_const a
      exact (tendsto_const_nhds.neg_mul_atTop (show -a / 2 < 0 by linarith)
        (tendsto_id.atTop_mul_atTop₀ tendsto_id)).congr fun t => by dsimp only [id]; ring
    have hftc : ∫ x in Ioi c, x * exp (-a * x ^ 2 / 2) =
        0 - (-exp (-a * c ^ 2 / 2) / a) :=
      integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x) hnn htend
    rw [hftc]; ring

private lemma one_sub_stdNormalCDF_ge {r : ℝ} (hr : 1 ≤ r) :
    exp (-r ^ 2 / 2) / (12 * r) ≤ 1 - stdNormalCDF r := by
  have hrp : 0 < r := by linarith
  have h12 : (1 / 12 : ℝ) ≤ (sqrt (2 * Real.pi))⁻¹ * exp (-3 / 2) := by
    have he : exp 1 < 2.72 := by linarith [exp_one_lt]
    have hpi : Real.pi < 3.15 := pi_bounds_elem.2
    have he3 : exp 3 < 2.72 ^ 3 := by
      have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [this]; exact pow_lt_pow_left₀ he (exp_pos 1).le (by norm_num)
    have hprod : 2 * Real.pi * exp 3 ≤ 144 := by nlinarith [pi_pos, exp_pos 3]
    have hsq : sqrt (2 * Real.pi) * exp (3 / 2) ≤ 12 := by
      have h1 : exp (3 / 2) = sqrt (exp 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
      rw [h1, ← sqrt_mul (by positivity)]
      exact (sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
    have hpos : 0 < sqrt (2 * Real.pi) * exp (3 / 2) := by positivity
    have hinv : (1 / 12 : ℝ) ≤ (sqrt (2 * Real.pi) * exp (3 / 2))⁻¹ := by
      rw [one_div]; exact inv_anti₀ hpos hsq
    rwa [mul_inv, ← exp_neg, show -(3 / 2 : ℝ) = -3 / 2 by ring] at hinv
  rw [one_sub_stdNormalCDF_eq r]
  have hsub : Ioc r (r + 1 / r) ⊆ Ioi r := fun _ hx => hx.1
  have hle_int : ∫ x in Ioc r (r + 1 / r), gaussianPDFReal 0 1 x ≤
      ∫ x in Ioi r, gaussianPDFReal 0 1 x :=
    setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
      (Eventually.of_forall fun x => gaussianPDFReal_nonneg 0 1 x) hsub.eventuallyLE
  have hlow : ∀ x ∈ Ioc r (r + 1 / r), exp (-r ^ 2 / 2) / 12 ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_std]
    have hxsq : -x ^ 2 / 2 ≥ -r ^ 2 / 2 - 3 / 2 := by
      have h1 : x ^ 2 ≤ (r + 1 / r) ^ 2 :=
        sq_le_sq' (by linarith [hx.1, show 0 < 1 / r by positivity]) hx.2
      have h2 : (r + 1 / r) ^ 2 = r ^ 2 + 2 + 1 / r ^ 2 := by field_simp; ring
      have h3 : 1 / r ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (sq_nonneg r)
      linarith
    have hexp : exp (-3 / 2) * exp (-r ^ 2 / 2) ≤ exp (-x ^ 2 / 2) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    calc exp (-r ^ 2 / 2) / 12
        = (1 / 12) * exp (-r ^ 2 / 2) := by ring
      _ ≤ (sqrt (2 * Real.pi))⁻¹ * exp (-3 / 2) * exp (-r ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h12 (exp_pos _).le
      _ ≤ (sqrt (2 * Real.pi))⁻¹ * exp (-x ^ 2 / 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hstep : (1 / r) * (exp (-r ^ 2 / 2) / 12) ≤
      ∫ x in Ioc r (r + 1 / r), gaussianPDFReal 0 1 x := by
    have hhr : r ≤ r + 1 / r := by linarith [show 0 < 1 / r by positivity]
    calc (1 / r) * (exp (-r ^ 2 / 2) / 12)
        = ∫ _x in Ioc r (r + 1 / r), (exp (-r ^ 2 / 2) / 12) := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, volume_real_Ioc_of_le hhr, add_sub_cancel_left, smul_eq_mul]
      _ ≤ ∫ x in Ioc r (r + 1 / r), gaussianPDFReal 0 1 x :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hlow
  refine (le_of_eq (by ring)).trans (hstep.trans hle_int)

private lemma integrableOn_gaussCapMoment (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    IntegrableOn (fun h : ℝ => h ^ k * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M)
      (Ioi 0) volume := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  let Ck : ℝ := (4 : ℝ) ^ k * (1 + (k.factorial : ℝ))
  have hdom : IntegrableOn (fun h : ℝ => Ck * exp (-h ^ 2 / 4)) (Ioi 0) volume := by
    have hg := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul Ck
    exact (hg.congr (Eventually.of_forall fun h => by
      change Ck * exp (-(1 / 4) * h ^ 2) = Ck * exp (-h ^ 2 / 4)
      congr 2; ring)).integrableOn
  refine hdom.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun h hh => ?_)
  · exact (((continuous_pow k).mul (continuous_exp.comp (by fun_prop))).mul
      (continuous_stdNormalCDF.pow M)).aestronglyMeasurable
  · have hpos : 0 < h := hh
    have hb := stdNormalCDF_bounds h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hb.1 M))]
    have hphi : stdNormalCDF h ^ M ≤ 1 := pow_le_one₀ hb.1 hb.2
    have hpow : h ^ k * exp (-h ^ 2 / 4) ≤ Ck := by
      have hterm : (h ^ 2 / 4) ^ k * exp (-h ^ 2 / 4) ≤ (k.factorial : ℝ) := by
        have h1 : (h ^ 2 / 4) ^ k / (k.factorial : ℝ) ≤ exp (h ^ 2 / 4) :=
          (single_le_sum (fun _ _ => by positivity)
            (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
            (sum_le_exp_of_nonneg (by positivity) (k + 1))
        have h2 := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1)
          (exp_pos (-h ^ 2 / 4)).le
        rwa [mul_right_comm, ← exp_add, show h ^ 2 / 4 + -h ^ 2 / 4 = 0 by ring,
          exp_zero, one_mul] at h2
      have hbound : h ^ k ≤ (4 : ℝ) ^ k * (1 + (h ^ 2 / 4) ^ k) := by
        by_cases h1 : h ≤ 1
        · calc h ^ k ≤ 1 := pow_le_one₀ hpos.le h1
            _ ≤ (4 : ℝ) ^ k * 1 := by rw [mul_one]; exact one_le_pow₀ (by norm_num)
            _ ≤ (4 : ℝ) ^ k * (1 + (h ^ 2 / 4) ^ k) :=
                mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (h ^ 2 / 4) ^ k by positivity])
                  (by positivity)
        · have hgt : 1 ≤ h := (lt_of_not_ge h1).le
          calc h ^ k ≤ (h ^ 2) ^ k := by rw [← pow_mul]; exact pow_le_pow_right₀ hgt (by omega)
            _ = (4 : ℝ) ^ k * (h ^ 2 / 4) ^ k := by rw [← mul_pow]; congr 1; ring
            _ ≤ (4 : ℝ) ^ k * (1 + (h ^ 2 / 4) ^ k) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have he1 : exp (-h ^ 2 / 4) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg h])
      calc h ^ k * exp (-h ^ 2 / 4)
          ≤ (4 : ℝ) ^ k * (exp (-h ^ 2 / 4) + (h ^ 2 / 4) ^ k * exp (-h ^ 2 / 4)) := by
            have := mul_le_mul_of_nonneg_right hbound (exp_pos (-h ^ 2 / 4)).le
            linarith
        _ ≤ (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add he1 hterm) (by positivity)
    have hsplit : exp (-(m : ℝ) * h ^ 2 / 2) ≤
        exp (-h ^ 2 / 4) * exp (-h ^ 2 / 4) := by
      rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg h]
    calc h ^ k * exp (-(m : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ M
        ≤ h ^ k * exp (-(m : ℝ) * h ^ 2 / 2) * 1 :=
          mul_le_mul_of_nonneg_left hphi (by positivity)
      _ ≤ h ^ k * (exp (-h ^ 2 / 4) * exp (-h ^ 2 / 4)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = (h ^ k * exp (-h ^ 2 / 4)) * exp (-h ^ 2 / 4) := by ring
      _ ≤ Ck * exp (-h ^ 2 / 4) := mul_le_mul_of_nonneg_right hpow (exp_pos _).le

private lemma incomplete_gamma_integral {n : ℕ} (hn : 1 ≤ n) {A h₀ : ℝ} (hA : 0 < A) (hh : 1 ≤ h₀) :
    ∫ x in Ioc (1 : ℝ) h₀,
      x * ((A * exp (-x ^ 2 / 2)) ^ n * exp (-(A * exp (-x ^ 2 / 2)))) /
        ((n - 1).factorial : ℝ) ≤ 1 := by
  let ufn : ℝ → ℝ := fun h => A * exp (-h ^ 2 / 2)
  let gam : ℝ → ℝ := fun u =>
    exp (-u) * ∑ j ∈ Finset.range n, u ^ j / (j.factorial : ℝ)
  have hgam_deriv : ∀ u : ℝ,
      HasDerivAt gam (-(u ^ (n - 1) * exp (-u) / ((n - 1).factorial : ℝ))) u := fun u => by
    have hs : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range n, t ^ j / (j.factorial : ℝ))
        (∑ j ∈ Finset.range n, (j : ℝ) * u ^ (j - 1) / (j.factorial : ℝ)) u := by
      have := HasDerivAt.sum fun j (_ : j ∈ Finset.range n) =>
        (hasDerivAt_pow j u).div_const (j.factorial : ℝ)
      simpa [← Finset.sum_fn] using this
    have he : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-u)) u :=
      ((hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
    refine (he.mul hs).congr_deriv ?_
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have htele : (∑ j ∈ Finset.range (m + 1), (j : ℝ) * u ^ (j - 1) / (j.factorial : ℝ)) =
        ∑ j ∈ Finset.range m, u ^ j / (j.factorial : ℝ) := by
      rw [Finset.sum_range_succ']; simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hne : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    rw [htele, sum_range_succ, Nat.add_sub_cancel]; ring
  have hcomp : ∀ x ∈ Set.uIcc (1 : ℝ) h₀, HasDerivAt (gam ∘ ufn)
      (x * (ufn x ^ n * exp (-ufn x)) / ((n - 1).factorial : ℝ)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x :=
      ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by push_cast; ring)
    have hu : HasDerivAt ufn (-x * ufn x) x :=
      (((hasDerivAt_exp _).comp x h1).const_mul A).congr_deriv (by simp only [ufn]; ring)
    refine ((hgam_deriv (ufn x)).comp x hu).congr_deriv ?_
    have hpow : ufn x ^ (n - 1) * ufn x = ufn x ^ n := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    calc -(ufn x ^ (n - 1) * exp (-ufn x) / ((n - 1).factorial : ℝ)) * (-x * ufn x)
        = x * ((ufn x ^ (n - 1) * ufn x) * exp (-ufn x)) / ((n - 1).factorial : ℝ) := by ring
      _ = _ := by rw [hpow]
  have hcg : Continuous (fun x : ℝ =>
      x * (ufn x ^ n * exp (-ufn x)) / ((n - 1).factorial : ℝ)) := by fun_prop
  have hval : ∫ x in Ioc (1 : ℝ) h₀,
      x * (ufn x ^ n * exp (-ufn x)) / ((n - 1).factorial : ℝ) =
      gam (ufn h₀) - gam (ufn 1) := by
    rw [← intervalIntegral.integral_of_le hh]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp (hcg.intervalIntegrable 1 h₀)
  rw [hval]
  have h0 : 0 ≤ gam (ufn 1) :=
    mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)
  have h1 : gam (ufn h₀) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (by positivity) n)
      (exp_pos _).le).trans_eq (by rw [← exp_add, neg_add_cancel, exp_zero])
  linarith

private lemma expected_vertexCount_combine {n : ℕ} (hn : 2 ≤ n) {L C I : ℝ}
    (hL : 1 ≤ L) (hcomb : C * I ≤ (2 / (n : ℝ)) * (24 * sqrt (2 * L)) ^ n + 1 / (n : ℝ)) :
    C * sqrt (2 * (n : ℝ) / Real.pi) * I ≤ (40 * sqrt L) ^ n := by
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h24 : 24 * sqrt (2 * L) ≤ 34 * sqrt L := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(sqrt_le_iff.mpr (by norm_num) :
      sqrt 2 ≤ 17 / 12)]) (sqrt_nonneg L)
  have hcoef : sqrt (2 * (n : ℝ) / Real.pi) * (2 / (n : ℝ)) ≤ 6 / 5 := by
    have hnp : (0 : ℝ) < (n : ℝ) := by positivity
    have hpi : 0 < Real.pi := pi_pos
    have hsq : (sqrt (2 * (n : ℝ) / Real.pi) * (2 / (n : ℝ))) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity), div_pow,
        show 2 * (n : ℝ) / Real.pi * (2 ^ 2 / (n : ℝ) ^ 2) = 8 / ((n : ℝ) * Real.pi) by
          field_simp [hnp.ne', hpi.ne']; ring,
        div_le_iff₀ (mul_pos hnp hpi)]
      linarith [pi_bounds_elem.1, mul_le_mul_of_nonneg_right hnge2 hpi.le]
    exact le_of_sq_le_sq hsq (by norm_num)
  have h34_pow : (6 / 5 : ℝ) * (34 : ℝ) ^ n + 1 ≤ (40 : ℝ) ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    have hk : (34 : ℝ) ^ k ≤ (40 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h1 : (1 : ℝ) ≤ (40 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_add, pow_add]; nlinarith
  calc C * sqrt (2 * (n : ℝ) / Real.pi) * I
      = sqrt (2 * (n : ℝ) / Real.pi) * (C * I) := by ring
    _ ≤ sqrt (2 * (n : ℝ) / Real.pi) *
          ((2 / (n : ℝ)) * (24 * sqrt (2 * L)) ^ n + 1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ ≤ (6 / 5) * (34 * sqrt L) ^ n + 1 := by
        rw [mul_add, ← mul_assoc]
        refine add_le_add (mul_le_mul hcoef (pow_le_pow_left₀ (by positivity) h24 n)
          (by positivity) (by norm_num)) ?_
        linarith [show sqrt (2 * (n : ℝ) / Real.pi) * (1 / (n : ℝ)) =
          (1 / 2) * (sqrt (2 * (n : ℝ) / Real.pi) * (2 / (n : ℝ))) by ring]
    _ ≤ ((6 / 5) * (34 : ℝ) ^ n + 1) * sqrt L ^ n := by
        rw [add_mul, mul_pow, ← mul_assoc, one_mul]
        exact add_le_add_right (one_le_pow₀ (one_le_sqrt.mpr hL)) _
    _ ≤ (40 : ℝ) ^ n * sqrt L ^ n := mul_le_mul_of_nonneg_right h34_pow (by positivity)
    _ = (40 * sqrt L) ^ n := (mul_pow _ _ _).symm

private lemma expected_vertexCount_le {n N : ℕ} (hn : 2 ≤ n)
    (hL : 400 * (n : ℝ) ≤ log (N : ℝ)) :
    ∫ X, (vertexCount X : ℝ) ∂gMeas n N ≤
      (40 * sqrt (log (N : ℝ))) ^ n := by
  set L : ℝ := log (N : ℝ)
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLge : 800 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => by
    simp [L, h0] at hLge; linarith)
  have hexpL : exp L = (N : ℝ) := exp_log hNpos
  have hN_ge_2n : 2 * n ≤ N := by
    have : 2 * (n : ℝ) ≤ (N : ℝ) := by
      calc 2 * (n : ℝ) ≤ L := by linarith
        _ ≤ exp L := by linarith [add_one_le_exp L]
        _ = (N : ℝ) := hexpL
    exact_mod_cast this
  have hNn_ge : (N : ℝ) / 2 ≤ ((N - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : n ≤ N)]
    have : 2 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_2n
    linarith
  rw [expected_vertexCount_eq_aux (by omega) (by omega)]
  set h₀ : ℝ := sqrt (2 * L)
  have hh₀_ge : 40 ≤ h₀ := le_sqrt_of_sq_le (by linarith)
  have hh₀_pos : 0 < h₀ := by linarith
  have hh₀_sq : h₀ ^ 2 = 2 * L := sq_sqrt (by positivity)
  set A : ℝ := ((N - n : ℕ) : ℝ) / (12 * h₀)
  have hA_pos : 0 < A := div_pos (by linarith) (by positivity)
  have hphi_le : ∀ h ∈ Ioc (0 : ℝ) h₀,
      stdNormalCDF h ^ (N - n) ≤ exp (-A * exp (-h ^ 2 / 2)) := by
    intro h hh
    have htail : exp (-h ^ 2 / 2) / (12 * h₀) ≤ 1 - stdNormalCDF h := by
      by_cases h1 : 1 ≤ h
      · refine (div_le_div_of_nonneg_left (exp_pos _).le (by positivity) ?_).trans
          (one_sub_stdNormalCDF_ge h1)
        linarith [hh.2]
      · have hlt : h < 1 := lt_of_not_ge h1
        have hstep1 : exp (-(1 : ℝ) ^ 2 / 2) / (12 * 1) ≤ 1 - stdNormalCDF h :=
          (one_sub_stdNormalCDF_ge le_rfl).trans (by linarith [stdNormalCDF_mono hlt.le])
        refine le_trans ?_ hstep1
        rw [mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
        have he1 : exp (1 / 2) ≤ h₀ := by
          have : exp (1 / 2) ≤ exp 1 := exp_le_exp.mpr (by norm_num)
          linarith [exp_one_lt]
        have : exp (-h ^ 2 / 2) ≤ exp (1 / 2) * exp (-(1 : ℝ) ^ 2 / 2) := by
          rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith [sq_nonneg h])
        nlinarith [exp_pos (-(1 : ℝ) ^ 2 / 2)]
    have h1 : stdNormalCDF h ≤ exp (-(exp (-h ^ 2 / 2) / (12 * h₀))) := by
      have := add_one_le_exp (-(exp (-h ^ 2 / 2) / (12 * h₀)))
      linarith
    calc stdNormalCDF h ^ (N - n)
        ≤ exp (-(exp (-h ^ 2 / 2) / (12 * h₀))) ^ (N - n) :=
          pow_le_pow_left₀ (stdNormalCDF_bounds h).1 h1 _
      _ = exp (-A * exp (-h ^ 2 / 2)) := by
          rw [← exp_nat_mul]; congr 1; simp only [A]; ring
  have hchoose_le : (Nat.choose N n : ℝ) ≤ (N : ℝ) ^ n / (n.factorial : ℝ) := by
    have hnat : Nat.choose N n * n.factorial ≤ N ^ n := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow N n
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]; exact_mod_cast hnat
  have hchoose_A : (Nat.choose N n : ℝ) ≤ (24 * h₀) ^ n * (A ^ n / (n.factorial : ℝ)) := by
    refine hchoose_le.trans ?_
    have hN24 : (N : ℝ) ≤ 24 * h₀ * A := by
      have : 12 * h₀ * A = ((N - n : ℕ) : ℝ) := mul_div_cancel₀ _ (by positivity)
      linarith
    rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hNpos.le hN24 n) (by positivity)
  let f : ℝ → ℝ := fun h => exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n)
  have hf_int : IntegrableOn f (Ioi 0) volume := by
    simpa [f] using integrableOn_gaussCapMoment 0 (by omega) (N - n)
  have hsplit : ∫ h in Ioi (0 : ℝ), f h =
      (∫ h in Ioc (0 : ℝ) 1, f h) + (∫ h in Ioc (1 : ℝ) h₀, f h) +
      (∫ h in Ioi h₀, f h) := by
    have hu1 : Ioc (0 : ℝ) 1 ∪ Ioc 1 h₀ = Ioc 0 h₀ :=
      Ioc_union_Ioc_eq_Ioc zero_le_one (by linarith)
    have hd1 : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 h₀) := Ioc_disjoint_Ioc_of_le le_rfl
    have hu2 : Ioc (0 : ℝ) h₀ ∪ Ioi h₀ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hh₀_pos.le
    have hd2 : Disjoint (Ioc (0 : ℝ) h₀) (Ioi h₀) := Ioc_disjoint_Ioi_same
    rw [← setIntegral_union hd1 measurableSet_Ioc
      (hf_int.mono_set fun _ hx => hx.1) (hf_int.mono_set fun _ hx => zero_lt_one.trans hx.1),
      hu1, ← setIntegral_union hd2 measurableSet_Ioi
      (hf_int.mono_set fun _ hx => hx.1) (hf_int.mono_set fun _ hx => hh₀_pos.trans hx), hu2]
  have hI1 : (A ^ n / (n.factorial : ℝ)) * ∫ h in Ioc (0 : ℝ) 1, f h ≤ 1 / (n : ℝ) := by
    have hpt : ∀ h ∈ Ioc (0 : ℝ) 1, (A ^ n / (n.factorial : ℝ)) * f h ≤ 1 / (n : ℝ) := by
      intro h hh
      set u : ℝ := A * exp (-h ^ 2 / 2)
      have hu_pos : 0 < u := by positivity
      have hfu : A ^ n * f h ≤ u ^ n * exp (-u) := by
        have hp : stdNormalCDF h ^ (N - n) ≤ exp (-u) := by
          simpa only [u, neg_mul] using hphi_le h ⟨hh.1, hh.2.trans (by linarith)⟩
        have hpow : A ^ n * exp (-(n : ℝ) * h ^ 2 / 2) = u ^ n := by
          simp only [u, mul_pow, ← exp_nat_mul]; congr 1; ring
        calc A ^ n * f h = (A ^ n * exp (-(n : ℝ) * h ^ 2 / 2)) * stdNormalCDF h ^ (N - n) :=
              (mul_assoc _ _ _).symm
          _ ≤ u ^ n * exp (-u) := by
              rw [hpow]; exact mul_le_mul_of_nonneg_left hp (by positivity)
      have htay : u ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ exp u :=
        (single_le_sum (f := fun j => u ^ j / (j.factorial : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))).trans
          (sum_le_exp_of_nonneg hu_pos.le (n + 2))
      have hun : u ^ n * exp (-u) / (n.factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / u := by
        have h1 : u ^ (n + 1) * exp (-u) ≤ ((n + 1).factorial : ℝ) := by
          have := mul_le_mul_of_nonneg_right
            ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))).mp htay)
            (exp_pos (-u)).le
          rwa [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul] at this
        have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)) hu_pos]
        calc u ^ n * exp (-u) * u = u ^ (n + 1) * exp (-u) := by ring
          _ ≤ ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := hfac ▸ h1
      have hu_ge : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ u := by
        have hexp5 : L ^ 5 / 120 ≤ exp L := by
          have := sum_le_exp_of_nonneg hLpos.le 6
          refine le_trans ?_ this
          have h5 := single_le_sum (f := fun j => L ^ j / (j.factorial : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr (show 5 < 6 by norm_num))
          simpa [Nat.factorial] using h5
        have hhe : exp (-h ^ 2 / 2) ≥ 1 / 2 := by
          have h1 : exp (-(1 : ℝ) / 2) ≤ exp (-h ^ 2 / 2) :=
            exp_le_exp.mpr (by nlinarith [hh.1, hh.2])
          have h2 : exp (1 / 2) ≤ 2 := by
            have : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
            nlinarith [exp_one_lt, exp_pos (1 / 2)]
          have h3 : (1 / 2 : ℝ) ≤ exp (-(1 : ℝ) / 2) := by
            rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (exp_pos _) h2
          linarith
        have hu_low : (N : ℝ) / (48 * h₀) ≤ u := by
          calc (N : ℝ) / (48 * h₀) = ((N : ℝ) / 2 / (12 * h₀)) * (1 / 2) := by ring
            _ ≤ A * exp (-h ^ 2 / 2) := mul_le_mul
                (div_le_div_of_nonneg_right hNn_ge (by positivity)) hhe (by norm_num) hA_pos.le
        have hpoly : (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (48 * h₀) ≤ L ^ 5 / 120 := by
          have hnL : (n : ℝ) ≤ L / 400 := by linarith
          have hn1L : ((n + 1 : ℕ) : ℝ) ≤ L / 200 := by push_cast; linarith
          have hhL : h₀ ≤ L := by
            rw [← sqrt_sq hLpos.le]; exact sqrt_le_sqrt (by nlinarith)
          have hprod : (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (48 * h₀) ≤ (L / 400) * (L / 200) * (48 * L) :=
            mul_le_mul (mul_le_mul hnL hn1L (by positivity) (by positivity))
              (by linarith) (by positivity) (by positivity)
          have hL2 : (48 : ℝ) / 80000 ≤ L ^ 2 / 120 := by nlinarith
          calc (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (48 * h₀)
              ≤ (48 / 80000) * L ^ 3 := by linarith
            _ ≤ (L ^ 2 / 120) * L ^ 3 := mul_le_mul_of_nonneg_right hL2 (by positivity)
            _ = L ^ 5 / 120 := by ring
        refine le_trans ?_ hu_low
        rw [le_div_iff₀ (by positivity), ← hexpL]; exact hpoly.trans hexp5
      calc (A ^ n / (n.factorial : ℝ)) * f h
          = A ^ n * f h / (n.factorial : ℝ) := by ring
        _ ≤ u ^ n * exp (-u) / (n.factorial : ℝ) :=
            div_le_div_of_nonneg_right hfu (by positivity)
        _ ≤ ((n + 1 : ℕ) : ℝ) / u := hun
        _ ≤ 1 / (n : ℝ) := by
            rw [div_le_div_iff₀ hu_pos (by positivity), one_mul, mul_comm]; exact hu_ge
    rw [← integral_const_mul]
    calc ∫ h in Ioc (0 : ℝ) 1, (A ^ n / (n.factorial : ℝ)) * f h
        ≤ ∫ _h in Ioc (0 : ℝ) 1, (1 / (n : ℝ)) :=
          setIntegral_mono_on ((hf_int.mono_set fun _ hx => hx.1).const_mul _)
            (integrableOn_const (by simp)) measurableSet_Ioc hpt
      _ = 1 / (n : ℝ) := by simp [volume_real_Ioc_of_le zero_le_one]
  have hI2 : (A ^ n / (n.factorial : ℝ)) * ∫ h in Ioc (1 : ℝ) h₀, f h ≤ 1 / (n : ℝ) := by
    let ufn : ℝ → ℝ := fun h => A * exp (-h ^ 2 / 2)
    have hcg : Continuous (fun x : ℝ =>
        x * (ufn x ^ n * exp (-ufn x)) / ((n - 1).factorial : ℝ)) := by fun_prop
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [Nat.factorial_succ]
    rw [← integral_const_mul]
    calc ∫ h in Ioc (1 : ℝ) h₀, (A ^ n / (n.factorial : ℝ)) * f h
        ≤ ∫ h in Ioc (1 : ℝ) h₀, (1 / (n : ℝ)) *
            (h * (ufn h ^ n * exp (-ufn h)) / ((n - 1).factorial : ℝ)) := by
          refine setIntegral_mono_on
            ((hf_int.mono_set fun _ hx => zero_lt_one.trans hx.1).const_mul _)
            ((hcg.const_mul _).integrableOn_Ioc) measurableSet_Ioc fun h hh => ?_
          have hp : stdNormalCDF h ^ (N - n) ≤ exp (-ufn h) := by
            simpa only [ufn, neg_mul] using hphi_le h ⟨zero_lt_one.trans hh.1, hh.2⟩
          have hpow : A ^ n * exp (-(n : ℝ) * h ^ 2 / 2) = ufn h ^ n := by
            simp only [ufn, mul_pow, ← exp_nat_mul]; congr 1; ring
          have h1 : A ^ n * f h ≤ h * (ufn h ^ n * exp (-ufn h)) := by
            calc A ^ n * f h = ufn h ^ n * stdNormalCDF h ^ (N - n) := by rw [← hpow, mul_assoc]
              _ ≤ 1 * (ufn h ^ n * exp (-ufn h)) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left hp (by positivity)
              _ ≤ h * (ufn h ^ n * exp (-ufn h)) :=
                  mul_le_mul_of_nonneg_right hh.1.le (by positivity)
          rw [hfac, show A ^ n / ((n : ℝ) * ((n - 1).factorial : ℝ)) * f h =
            (1 / (n : ℝ)) * (A ^ n * f h / ((n - 1).factorial : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity))
            (by positivity)
      _ ≤ 1 / (n : ℝ) := by
          rw [integral_const_mul]
          exact mul_le_of_le_one_right (by positivity)
            (incomplete_gamma_integral (by omega) hA_pos (by linarith))
  have hI3 : (Nat.choose N n : ℝ) * ∫ h in Ioi h₀, f h ≤ 1 / (n : ℝ) := by
    obtain ⟨hint_t, hftc⟩ := integral_Ioi_mul_exp_neg_sq (a := (n : ℝ)) (by positivity) hh₀_pos.le
    have hle_t : ∫ h in Ioi h₀, f h ≤ exp (-(n : ℝ) * h₀ ^ 2 / 2) / (n : ℝ) := by
      rw [← hftc]
      refine setIntegral_mono_on (hf_int.mono_set fun _ hx => hh₀_pos.trans hx) hint_t
        measurableSet_Ioi fun h hh => ?_
      have hb := stdNormalCDF_bounds h
      have h1 : (1 : ℝ) ≤ h := by linarith [show h₀ < h from hh]
      calc f h ≤ exp (-(n : ℝ) * h ^ 2 / 2) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hb.1 hb.2) (exp_pos _).le
        _ ≤ h * exp (-(n : ℝ) * h ^ 2 / 2) := by
            rw [mul_one]; exact le_mul_of_one_le_left (exp_pos _).le h1
    have hexp_h₀ : exp (-(n : ℝ) * h₀ ^ 2 / 2) = ((N : ℝ) ^ n)⁻¹ := by
      rw [hh₀_sq, show -(n : ℝ) * (2 * L) / 2 = -((n : ℝ) * L) by ring,
        exp_neg, exp_nat_mul, hexpL]
    calc (Nat.choose N n : ℝ) * ∫ h in Ioi h₀, f h
        ≤ ((N : ℝ) ^ n / (n.factorial : ℝ)) * (((N : ℝ) ^ n)⁻¹ / (n : ℝ)) :=
          mul_le_mul hchoose_le (hexp_h₀ ▸ hle_t)
            (setIntegral_nonneg measurableSet_Ioi fun h _ =>
              mul_nonneg (exp_pos _).le (pow_nonneg (stdNormalCDF_bounds h).1 _))
            (by positivity)
      _ = 1 / ((n.factorial : ℝ) * (n : ℝ)) := by
          have hne : (N : ℝ) ^ n ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ 1 / (n : ℝ) := by
          have hf1 : (1 : ℝ) ≤ (n.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos n)
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (le_mul_of_one_le_left (by positivity) hf1)
  have h12_nn : 0 ≤ (∫ h in Ioc (0 : ℝ) 1, f h) + (∫ h in Ioc (1 : ℝ) h₀, f h) :=
    add_nonneg (setIntegral_nonneg measurableSet_Ioc fun h _ =>
        mul_nonneg (exp_pos _).le (pow_nonneg (stdNormalCDF_bounds h).1 _))
      (setIntegral_nonneg measurableSet_Ioc fun h _ =>
        mul_nonneg (exp_pos _).le (pow_nonneg (stdNormalCDF_bounds h).1 _))
  have hcomb : (Nat.choose N n : ℝ) * ∫ h in Ioi (0 : ℝ), f h ≤
      (2 / (n : ℝ)) * (24 * h₀) ^ n + 1 / (n : ℝ) := by
    rw [hsplit, mul_add]
    have hfirst : (Nat.choose N n : ℝ) *
        ((∫ h in Ioc (0 : ℝ) 1, f h) + (∫ h in Ioc (1 : ℝ) h₀, f h)) ≤
        (2 / (n : ℝ)) * (24 * h₀) ^ n := by
      calc (Nat.choose N n : ℝ) * _
          ≤ (24 * h₀) ^ n * ((A ^ n / (n.factorial : ℝ)) * (∫ h in Ioc (0 : ℝ) 1, f h) +
              (A ^ n / (n.factorial : ℝ)) * (∫ h in Ioc (1 : ℝ) h₀, f h)) := by
            rw [← mul_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hchoose_A h12_nn
        _ ≤ (24 * h₀) ^ n * (1 / (n : ℝ) + 1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) (by positivity)
        _ = (2 / (n : ℝ)) * (24 * h₀) ^ n := by ring
    linarith
  exact expected_vertexCount_combine hn (by linarith) hcomb

private lemma integral_exp_mul_sq_gaussianReal {u : ℝ} (hu1 : u < 1) :
    ∫ z : ℝ, exp ((u / 2) * z ^ 2) ∂gaussianReal 0 1 = 1 / sqrt (1 - u) := by
  have hb : 0 < (1 - u) / 2 := by linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have hfn : (fun z : ℝ => (gaussianPDF 0 1 z).toReal • exp ((u / 2) * z ^ 2)) =
      fun z : ℝ => (sqrt (2 * Real.pi))⁻¹ * exp (-((1 - u) / 2) * z ^ 2) := by
    ext z; simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc, ← exp_add]; congr 2; ring
  rw [hfn, integral_const_mul, integral_gaussian ((1 - u) / 2)]
  have hdiv : Real.pi / ((1 - u) / 2) = 2 * Real.pi / (1 - u) := by
    field_simp [(show (1 - u) ≠ 0 by linarith)]
  rw [hdiv, sqrt_div (by positivity)]
  have hsp : 0 < sqrt (2 * Real.pi) := sqrt_pos.mpr (by positivity)
  have hsu : 0 < sqrt (1 - u) := sqrt_pos.mpr (by linarith)
  field_simp [hsp.ne', hsu.ne']

private lemma stdGaussianVec_normSq_tail {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (gaussVec n).real {z : Fin n → ℝ | (n : ℝ) + 2 * sqrt ((n : ℝ) * t) + 2 * t <
      normSq z} ≤ exp (-t) := by
  have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set x : ℝ := sqrt (t / (n : ℝ))
  have hxp : 0 < x := sqrt_pos.mpr (div_pos ht hnp)
  have hx_sq : x ^ 2 = t / (n : ℝ) := sq_sqrt (by positivity)
  set u : ℝ := 2 * x / (1 + 2 * x)
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1mu : 1 - u = 1 / (1 + 2 * x) := by
    simp only [u]; field_simp [(show 1 + 2 * x ≠ 0 by linarith)]; ring
  have hmgf : ∀ m : ℕ, ∫ z : Fin m → ℝ, exp ((u / 2) * normSq z) ∂gaussVec m =
        (1 / sqrt (1 - u)) ^ m := by
    intro m
    induction m with
    | zero =>
      let _ := isProb_gaussVec 0
      simp [normSq]
    | succ q ih =>
      have hi1 : Integrable (fun s : ℝ => exp ((u / 2) * s ^ 2)) (gaussianReal 0 1) := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          integrable_withDensity_iff (measurable_gaussianPDF 0 1)
            (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
        have hfn : (fun s : ℝ => exp ((u / 2) * s ^ 2) * (gaussianPDF 0 1 s).toReal) =
            fun s : ℝ => (sqrt (2 * Real.pi))⁻¹ * exp (-((1 - u) / 2) * s ^ 2) := by
          ext s; simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
          rw [ENNReal.toReal_ofReal (by positivity), mul_comm, mul_assoc, ← exp_add]
          congr 2; ring
        have : Integrable (fun s : ℝ =>
            (sqrt (2 * Real.pi))⁻¹ * exp (-((1 - u) / 2) * s ^ 2)) volume :=
          (integrable_exp_neg_mul_sq (by linarith : 0 < (1 - u) / 2)).const_mul _
        refine this.mono' ((continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
            (measurable_gaussianPDF 0 1).ennreal_toReal.aestronglyMeasurable)
          (Eventually.of_forall fun s => ?_)
        rw [Real.norm_of_nonneg (by positivity), congr_fun hfn s]
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (q + 1) => gaussianReal 0 1) 0).symm
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).symm
      change ∫ z, exp ((u / 2) * normSq z)
        ∂Measure.pi (fun _ : Fin (q + 1) => gaussianReal 0 1) = _
      rw [← hmp.integral_comp e.measurableEmbedding]
      have hsplit : ∀ p : ℝ × (Fin q → ℝ), exp ((u / 2) * normSq (e p)) =
            exp ((u / 2) * p.1 ^ 2) * exp ((u / 2) * normSq p.2) := fun p => by
        simp only [normSq, Fin.sum_univ_succ, e, mul_add, exp_add]; simp
      calc ∫ p, (exp ((u / 2) * normSq (e p)))
            ∂(gaussianReal 0 1).prod (Measure.pi fun _ : Fin q => gaussianReal 0 1)
          = ∫ p, (fun s : ℝ => exp ((u / 2) * s ^ 2)) p.1 *
              (fun y : Fin q → ℝ => exp ((u / 2) * normSq y)) p.2
            ∂(gaussianReal 0 1).prod (Measure.pi fun _ : Fin q => gaussianReal 0 1) :=
            integral_congr_ae (Eventually.of_forall hsplit)
        _ = (1 / sqrt (1 - u)) ^ (q + 1) := by
            rw [integral_prod_mul (μ := gaussianReal 0 1)
              (ν := Measure.pi fun _ : Fin q => gaussianReal 0 1)
              (fun s : ℝ => exp ((u / 2) * s ^ 2))
              (fun y : Fin q → ℝ => exp ((u / 2) * normSq y)),
              integral_exp_mul_sq_gaussianReal hu1]
            change _ * (∫ z, exp (u / 2 * normSq z) ∂gaussVec q) = _
            rw [ih, pow_succ']
  have hint_n : Integrable (fun z : Fin n → ℝ => exp ((u / 2) * normSq z))
      (gaussVec n) := by
    by_contra hni
    have h0 := integral_undef hni
    rw [hmgf n] at h0
    have hpos : 0 < (1 / sqrt (1 - u)) ^ n := by
      have : 0 < sqrt (1 - u) := sqrt_pos.mpr (by linarith)
      positivity
    linarith
  set a : ℝ := (n : ℝ) + 2 * sqrt ((n : ℝ) * t) + 2 * t
  let E : Set (Fin n → ℝ) := {z | a < normSq z}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2)
  let _ := isProb_gaussVec n
  have hmark : exp ((u / 2) * a) * (gaussVec n).real E ≤
      (1 / sqrt (1 - u)) ^ n := by
    rw [← hmgf n]
    have h1 : exp ((u / 2) * a) * (gaussVec n).real E =
        ∫ z, E.indicator (fun _ => exp ((u / 2) * a)) z ∂gaussVec n := by
      rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm]
    rw [h1]
    exact integral_mono ((integrable_const _).indicator hEm) hint_n fun z => by
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz) (by positivity))
      · rw [Set.indicator_of_notMem hz]; exact (exp_pos _).le
  have hlog_ineq : log (1 + 2 * x) ≤ 2 * x * (1 + x) / (1 + 2 * x) := by
    let φ : ℝ → ℝ := fun y => 2 * y * (1 + y) / (1 + 2 * y) - log (1 + 2 * y)
    have hd : ∀ y ∈ Icc (0 : ℝ) x,
        HasDerivAt φ (4 * y ^ 2 / (1 + 2 * y) ^ 2) y := fun y hy => by
      have hpos : 0 < 1 + 2 * y := by linarith [hy.1]
      have hnum : HasDerivAt (fun s : ℝ => 2 * s * (1 + s)) (2 + 4 * y) y := by
        have := ((hasDerivAt_id y).const_mul 2).mul ((hasDerivAt_id y).const_add 1)
        exact this.congr_deriv (by dsimp only [id]; ring)
      have hden : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 y := by
        simpa using ((hasDerivAt_id y).const_mul 2).const_add 1
      have hlg : HasDerivAt (fun s : ℝ => log (1 + 2 * s)) (2 / (1 + 2 * y)) y :=
        hden.log hpos.ne'
      refine ((hnum.div hden hpos.ne').sub hlg).congr_deriv ?_
      field_simp [hpos.ne']; ring
    have hmono : MonotoneOn φ (Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
        (fun y hy => by have := (interior_subset hy).1; positivity)
    have h0x : φ 0 ≤ φ x := hmono ⟨le_rfl, hxp.le⟩ ⟨hxp.le, le_rfl⟩ hxp.le
    simp only [φ, mul_zero, zero_mul, zero_div, add_zero, log_one, sub_zero] at h0x; linarith
  have hexp_cmp : (1 / sqrt (1 - u)) ^ n * exp (-((u / 2) * a)) ≤ exp (-t) := by
    have hpow : (1 / sqrt (1 - u)) ^ n = exp (((n : ℝ) / 2) * log (1 + 2 * x)) := by
      rw [h1mu, sqrt_div zero_le_one, sqrt_one, one_div_one_div,
        Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by linarith),
        rpow_def_of_pos (by linarith)]; congr 1; ring
    rw [hpow, ← exp_add]
    apply exp_le_exp.mpr
    have ha_eq : a = (n : ℝ) * (1 + 2 * x + 2 * x ^ 2) := by
      have hnt : sqrt ((n : ℝ) * t) = (n : ℝ) * x := by
        simp only [x]
        rw [sqrt_div ht.le, mul_div_assoc',
          show (n : ℝ) * sqrt t / sqrt (n : ℝ) = sqrt (n : ℝ) * sqrt t by
            have hsn : 0 < sqrt (n : ℝ) := sqrt_pos.mpr hnp
            field_simp [hsn.ne']; rw [sq_sqrt hnp.le],
          ← sqrt_mul hnp.le]
      have ht_eq : t = (n : ℝ) * x ^ 2 := by rw [hx_sq, mul_div_cancel₀ _ hnp.ne']
      simp only [a]; rw [hnt, ht_eq]; ring
    have halg : (u / 2) * a - t = ((n : ℝ) / 2) * (2 * x * (1 + x) / (1 + 2 * x)) := by
      have ht_eq : t = (n : ℝ) * x ^ 2 := by rw [hx_sq, mul_div_cancel₀ _ hnp.ne']
      rw [ha_eq, ht_eq]; simp only [u]
      field_simp [(show 1 + 2 * x ≠ 0 by linarith)]; ring
    have := mul_le_mul_of_nonneg_left hlog_ineq (show 0 ≤ (n : ℝ) / 2 by positivity)
    linarith
  have := mul_le_mul_of_nonneg_right hmark (exp_pos (-((u / 2) * a))).le
  rw [mul_comm (exp ((u / 2) * a)), mul_assoc, ← exp_add, add_neg_cancel,
    exp_zero, mul_one] at this
  exact this.trans hexp_cmp

private lemma exists_unit_sphere_net {n : ℕ} (_hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ F : Finset (Fin n → ℝ), (∀ w ∈ F, normSq w = 1) ∧ (F.card : ℝ) ≤ (3 / η) ^ n ∧
      ∀ u : Fin n → ℝ, normSq u = 1 →
        ∃ w ∈ F, eNorm (u - w) ≤ η := by
  let toE : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm
  have hnorm : ∀ x : Fin n → ℝ, ‖toE x‖ = eNorm x := fun x => by
    simp [EuclideanSpace.norm_eq, toE, eNorm, normSq]
  have hsub_n : ∀ x y : Fin n → ℝ, ‖toE x - toE y‖ = eNorm (x - y) := fun x y =>
    hnorm (x - y)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hcard_le : ∀ G : Finset (Fin n → ℝ), (∀ w ∈ G, normSq w = 1) →
      (∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → η < eNorm (w₁ - w₂)) →
      (G.card : ℝ) ≤ (3 / η) ^ n := by
    intro G hGu hGsep
    have := Classical.decEq (Fin n → ℝ)
    let r : ℝ := η / 2
    let R : ℝ := 1 + η / 2
    have hr : 0 < r := by positivity
    have hR : 0 < R := by positivity
    have hR_le : R ≤ 3 / 2 := by dsimp only [R]; linarith
    let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
    have hdisj : Set.PairwiseDisjoint (G : Set (Fin n → ℝ))
        (fun w => Metric.ball (toE w) r) := fun w₁ hw₁ w₂ hw₂ hne =>
      Set.disjoint_left.mpr fun z hz₁ hz₂ => by
        have h1 : dist z (toE w₁) < r := Metric.mem_ball.mp hz₁
        have h2 : dist z (toE w₂) < r := Metric.mem_ball.mp hz₂
        have h3 : dist (toE w₁) (toE w₂) < η := by
          calc dist (toE w₁) (toE w₂) ≤ dist (toE w₁) z + dist z (toE w₂) := dist_triangle _ _ _
            _ = dist z (toE w₁) + dist z (toE w₂) := by rw [dist_comm (toE w₁)]
            _ < r + r := add_lt_add h1 h2
            _ = η := by simp only [r]; ring
        rw [dist_eq_norm, hsub_n] at h3; linarith [hGsep w₁ hw₁ w₂ hw₂ hne]
    have hsub : (⋃ w ∈ (G : Set (Fin n → ℝ)), Metric.ball (toE w) r) ⊆ Metric.ball 0 R := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨w, hw, hzw⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hw1 : ‖toE w‖ = 1 := by rw [hnorm, eNorm, hGu w hw, sqrt_one]
      have hzw' : ‖z - toE w‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hzw
      calc ‖z‖ = ‖(z - toE w) + toE w‖ := by congr 1; abel
        _ ≤ ‖z - toE w‖ + ‖toE w‖ := norm_add_le _ _
        _ < r + 1 := by linarith
        _ = R := by simp [R, r, add_comm]
    have hvol : ∑ w ∈ G, μ (Metric.ball (toE w) r) ≤ μ (Metric.ball 0 R) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
      exact measure_mono hsub
    have hball_r : ∀ w : Fin n → ℝ,
        μ (Metric.ball (toE w) r) = ENNReal.ofReal (r ^ n) * μ (Metric.ball 0 1) := fun w => by
      rw [μ.addHaar_ball_of_pos (toE w) hr, hfinrank]
    have hball_R : μ (Metric.ball 0 R) = ENNReal.ofReal (R ^ n) * μ (Metric.ball 0 1) := by
      rw [μ.addHaar_ball_of_pos 0 hR, hfinrank]
    simp_rw [hball_r, hball_R] at hvol
    rw [sum_const, nsmul_eq_mul, ← mul_assoc] at hvol
    have hb0 : μ (Metric.ball 0 1) ≠ 0 := Metric.measure_ball_pos μ 0 zero_lt_one |>.ne'
    have hbt : μ (Metric.ball 0 1) ≠ ⊤ := (isCompact_closedBall 0 1).measure_lt_top.ne |> fun h =>
      ne_top_of_le_ne_top h (measure_mono Metric.ball_subset_closedBall)
    have hle_enn : (G.card : ℝ≥0∞) * ENNReal.ofReal (r ^ n) ≤ ENNReal.ofReal (R ^ n) :=
      (ENNReal.mul_le_mul_iff_left hb0 hbt).mp hvol
    have hle_r : (G.card : ℝ) * r ^ n ≤ R ^ n := by
      rw [show (G.card : ℝ≥0∞) = ENNReal.ofReal (G.card : ℝ) by simp,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle_enn
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    calc (G.card : ℝ) ≤ R ^ n / r ^ n := (le_div_iff₀ (by positivity)).mpr hle_r
      _ = (R / r) ^ n := (div_pow R r n).symm
      _ ≤ (3 / η) ^ n := pow_le_pow_left₀ (by positivity) (by
          calc R / r ≤ (3 / 2) / (η / 2) := div_le_div_of_nonneg_right hR_le hr.le
            _ = 3 / η := by field_simp [hη0.ne']) n
  let B : ℕ := Nat.floor ((3 / η) ^ n)
  have hbuild : ∀ k : ℕ, (∃ F : Finset (Fin n → ℝ), (∀ w ∈ F, normSq w = 1) ∧
        (∀ w₁ ∈ F, ∀ w₂ ∈ F, w₁ ≠ w₂ → η < eNorm (w₁ - w₂)) ∧
        ∀ u, normSq u = 1 → ∃ w ∈ F, eNorm (u - w) ≤ η) ∨
      (∃ G : Finset (Fin n → ℝ), G.card = k ∧ (∀ w ∈ G, normSq w = 1) ∧
        ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ → η < eNorm (w₁ - w₂)) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨∅, rfl, by simp, by simp⟩
    | succ k ih =>
      rcases ih with hdone | ⟨G, hGc, hGu, hGsep⟩
      · exact Or.inl hdone
      · by_cases hcov : ∀ u, normSq u = 1 → ∃ w ∈ G, eNorm (u - w) ≤ η
        · exact Or.inl ⟨G, hGu, hGsep, hcov⟩
        · have hex : ∃ u, normSq u = 1 ∧ ∀ w ∈ G, η < eNorm (u - w) := by
            by_contra hno
            apply hcov; intro u hu
            by_contra hnu
            exact hno ⟨u, hu, fun w hw => lt_of_not_ge fun hle => hnu ⟨w, hw, hle⟩⟩
          rcases hex with ⟨u, hu, hfar⟩
          have := Classical.decEq (Fin n → ℝ)
          have hunG : u ∉ G := fun h => by
            have := hfar u h; simp [eNorm, normSq] at this; linarith
          refine Or.inr ⟨insert u G, by rw [card_insert_of_notMem hunG, hGc],
            fun w hw => (mem_insert.mp hw).elim (fun h => h ▸ hu) (hGu w),
            fun w₁ hw₁ w₂ hw₂ hne => ?_⟩
          rcases mem_insert.mp hw₁ with h1 | h1 <;>
            rcases mem_insert.mp hw₂ with h2 | h2
          · exact False.elim (hne (h1.trans h2.symm))
          · rw [h1]; exact hfar w₂ h2
          · rw [h2]
            have hsymm : eNorm (w₁ - u) = eNorm (u - w₁) :=
              congr_arg sqrt (sum_congr rfl fun j _ =>
                show (w₁ j - u j) ^ 2 = (u j - w₁ j) ^ 2 by ring)
            rw [hsymm]; exact hfar w₁ h1
          · exact hGsep w₁ h1 w₂ h2 hne
  rcases hbuild (B + 1) with ⟨F, hFu, hFsep, hFcov⟩ | ⟨G, hGc, hGu, hGsep⟩
  · exact ⟨F, hFu, hcard_le F hFu hFsep, hFcov⟩
  · exfalso
    have h1 : ((B + 1 : ℕ) : ℝ) ≤ (3 / η) ^ n := hGc ▸ hcard_le G hGu hGsep
    have h2 : (3 / η) ^ n < (B : ℝ) + 1 := Nat.lt_floor_add_one ((3 / η) ^ n)
    push_cast at h1; linarith

private lemma gaussian_badCap_prob_le {n N : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu_pos : 0 < u)
    (hu_le : u ≤ 1 / 20) (hLge : 800 ≤ log (N : ℝ)) (hNpos : (0 : ℝ) < (N : ℝ))
    {r : ℝ} (hr_ge1 : 1 ≤ r) (hr_le : r ≤ sqrt (2 * log (N : ℝ)))
    (hr_sq : r ^ 2 = 2 * log (N : ℝ) - 2 * (n : ℝ) * log (3 / u) -
      4 * log (log (N : ℝ)) - 10)
    (F : Finset (Fin n → ℝ)) (hFu : ∀ w ∈ F, normSq w = 1)
    (hFcard : (F.card : ℝ) ≤ (3 / u) ^ n) :
    (gMeas n N).real {X | ∃ w ∈ F, ∀ i : Fin N, dot w (X i) ≤ r} ≤
      1 / log (N : ℝ) := by
  let _ := isProb_gaussVec n
  let _ := isProb_gMeas n N
  set L : ℝ := log (N : ℝ)
  set s : ℝ := log L
  have hLpos : 0 < L := by linarith
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog3u_pos : 0 < log (3 / u) := log_pos (by rw [one_lt_div hu_pos]; linarith)
  rw [show ({X : Fin N → Fin n → ℝ | ∃ w ∈ F, ∀ i : Fin N, dot w (X i) ≤ r}) =
    ⋃ w ∈ F, ⋂ i : Fin N, {X | dot w (X i) ≤ r} by ext X; simp]
  refine (measureReal_biUnion_finset_le F _).trans ?_
  have hterm : ∀ w ∈ F, (gMeas n N).real (⋂ i : Fin N, {X | dot w (X i) ≤ r}) ≤
        exp (-(N : ℝ) * (1 - stdNormalCDF r)) := fun w hw => by
    have hpi : (⋂ i : Fin N, {X : Fin N → Fin n → ℝ | dot w (X i) ≤ r}) =
        Set.univ.pi (fun _ : Fin N => {z : Fin n → ℝ | dot w z ≤ r}) := by ext X; simp
    rw [hpi, Measure.real, gaussianHalfspace_eq_pi, Measure.pi_pi,
      prob_dot_le_eq_stdNormalCDF (by omega) (hFu w hw), prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (stdNormalCDF_bounds r).1,
      ENNReal.toReal_ofReal (pow_nonneg (stdNormalCDF_bounds r).1 N)]
    have h1 : stdNormalCDF r ≤ exp (-(1 - stdNormalCDF r)) := by
      linarith [add_one_le_exp (-(1 - stdNormalCDF r))]
    exact (pow_le_pow_left₀ (stdNormalCDF_bounds r).1 h1 N).trans_eq
      (by rw [← exp_nat_mul]; congr 1; ring)
  have hexp_big : (n : ℝ) * log (3 / u) + s ≤ (N : ℝ) * (1 - stdNormalCDF r) := by
    have h1 : exp (L - r ^ 2 / 2) / (12 * sqrt (2 * L)) ≤
        (N : ℝ) * (1 - stdNormalCDF r) := by
      rw [exp_sub, exp_log hNpos,
        show (N : ℝ) / exp (r ^ 2 / 2) / (12 * sqrt (2 * L)) =
          (N : ℝ) * (exp (-r ^ 2 / 2) / (12 * sqrt (2 * L))) by
          rw [neg_div, exp_neg]; ring]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
          (by linarith)).trans (one_sub_stdNormalCDF_ge hr_ge1)) hNpos.le
    have halg : L - r ^ 2 / 2 = (n : ℝ) * log (3 / u) + 2 * s + 5 := by rw [hr_sq]; ring
    have he2s : exp (2 * s) = L ^ 2 := by
      rw [show (2 : ℝ) * s = ((2 : ℕ) : ℝ) * s by norm_num, exp_nat_mul, exp_log hLpos]
    rw [halg, exp_add, exp_add, he2s] at h1
    have h2 : exp ((n : ℝ) * log (3 / u)) * L ≤
        exp ((n : ℝ) * log (3 / u)) * L ^ 2 * exp 5 /
          (12 * sqrt (2 * L)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsL1 : 12 * sqrt (2 * L) ≤ L :=
        le_of_sq_le_sq (by rw [mul_pow, sq_sqrt (by positivity)]; nlinarith) hLpos.le
      have hLL : L * (12 * sqrt (2 * L)) ≤ L ^ 2 * exp 5 :=
        (mul_le_mul_of_nonneg_left hsL1 hLpos.le).trans
          (by rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg L) (one_le_exp (by norm_num)))
      linarith [mul_le_mul_of_nonneg_left hLL (exp_pos ((n : ℝ) * log (3 / u))).le]
    have hl : 1 ≤ log (3 / u) :=
      (log_exp 1).symm.le.trans (log_le_log (exp_pos 1) (by
        rw [le_div_iff₀ hu_pos]
        linarith [exp_one_lt, mul_le_mul_of_nonneg_left hu_le (exp_pos 1).le]))
    have hA : 2 ≤ exp ((n : ℝ) * log (3 / u)) := by
      linarith [add_one_le_exp ((n : ℝ) * log (3 / u)),
        mul_le_mul hnge2 hl zero_le_one (by linarith)]
    have ha : (n : ℝ) * log (3 / u) ≤ exp ((n : ℝ) * log (3 / u)) := by
      linarith [add_one_le_exp ((n : ℝ) * log (3 / u))]
    have hb : s ≤ L := (log_le_sub_one_of_pos hLpos).trans (by linarith)
    exact (show (n : ℝ) * log (3 / u) + s ≤
      exp ((n : ℝ) * log (3 / u)) * L by nlinarith).trans (h2.trans h1)
  calc ∑ w ∈ F, (gMeas n N).real (⋂ i : Fin N, {X | dot w (X i) ≤ r})
      ≤ ∑ _w ∈ F, exp (-(N : ℝ) * (1 - stdNormalCDF r)) :=
        sum_le_sum fun w hw => hterm w hw
    _ = (F.card : ℝ) * exp (-(N : ℝ) * (1 - stdNormalCDF r)) := by simp
    _ ≤ (3 / u) ^ n * exp (-((n : ℝ) * log (3 / u) + s)) :=
        mul_le_mul hFcard (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
    _ = 1 / L := by
        rw [neg_add, exp_add, exp_neg, exp_nat_mul,
          exp_log (by positivity : 0 < 3 / u), ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul, exp_neg, exp_log hLpos, one_div]

private lemma gaussian_shell_event_prob {n N : ℕ} (hn : 2 ≤ n)
    (hL : 400 * (n : ℝ) ≤ log (N : ℝ)) :
    ∃ E : Set (Fin N → Fin n → ℝ), MeasurableSet E ∧
      1 - 2 / log (N : ℝ) ≤ (gMeas n N).real E ∧
      ∀ X ∈ E, Bornology.IsBounded (hPoly X) ∧ (∃ ρm ρp : ℝ, 0 < ρm ∧ ρm < ρp ∧
          (∀ x : Fin n → ℝ, eNorm x ≤ ρm → x ∈ hPoly X) ∧
          (∀ x ∈ hPoly X, eNorm x ≤ ρp) ∧
          sqrt ((ρp / ρm) ^ 2 - 1) ≤
            5 * ((n : ℝ) / log (N : ℝ)) ^ (1 / 4 : ℝ)) := by
  let _ := isProb_gaussVec n
  let _ := isProb_gMeas n N
  set L : ℝ := log (N : ℝ)
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLge : 800 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => by
    simp [L, h0] at hLge; linarith)
  have hexpL : exp L = (N : ℝ) := exp_log hNpos
  set u : ℝ := sqrt ((n : ℝ) / L)
  have hu_pos : 0 < u := sqrt_pos.mpr (div_pos hnp hLpos)
  have hu_sq : u ^ 2 = (n : ℝ) / L := sq_sqrt (by positivity)
  have hu_le : u ≤ 1 / 20 := sqrt_le_iff.mpr ⟨by norm_num, by rw [div_le_iff₀ hLpos]; linarith⟩
  set s : ℝ := log L
  have hs_pos : 0 < s := log_pos (by linarith)
  have hsL : s / L ≤ (3 / 5) * u := by
    have h4 : s ≤ 4 * L ^ (1 / 4 : ℝ) := by
      have h1 : log (L ^ (1 / 4 : ℝ)) ≤ L ^ (1 / 4 : ℝ) :=
        (log_le_sub_one_of_pos (rpow_pos_of_pos hLpos _)).trans (by linarith)
      rw [log_rpow hLpos] at h1; linarith
    have hu_low : sqrt (2 / L) ≤ u :=
      sqrt_le_sqrt (div_le_div_of_nonneg_right hnge2 hLpos.le)
    have hstep : 4 * L ^ (1 / 4 : ℝ) / L ≤ (3 / 5) * sqrt (2 / L) := by
      rw [div_le_iff₀ hLpos]
      have hq : 4 * L ^ (1 / 4 : ℝ) ≤ (3 / 5) * sqrt 2 * L ^ (1 / 2 : ℝ) := by
        have h1 : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = L ^ (1 / 2 : ℝ) := by
          rw [← rpow_add hLpos]; norm_num
        have hL14 : (5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
          have : (5 : ℝ) ^ 4 ≤ (L ^ (1 / 4 : ℝ)) ^ 4 := by
            have heq : (L ^ (1 / 4 : ℝ)) ^ 4 = L := by
              rw [← rpow_natCast, ← rpow_mul hLpos.le]; norm_num
            rw [heq]; linarith
          by_contra hlt
          linarith [pow_lt_pow_left₀ (lt_of_not_ge hlt) (by positivity) (by norm_num : 4 ≠ 0)]
        have hs2 : (7 / 5 : ℝ) ≤ sqrt 2 := by rw [le_sqrt] <;> norm_num
        have : (4 : ℝ) ≤ (3 / 5) * sqrt 2 * L ^ (1 / 4 : ℝ) := by nlinarith
        calc 4 * L ^ (1 / 4 : ℝ)
            ≤ ((3 / 5) * sqrt 2 * L ^ (1 / 4 : ℝ)) * L ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = (3 / 5) * sqrt 2 * L ^ (1 / 2 : ℝ) := by rw [mul_assoc, h1]
      have hrhs : (3 / 5) * sqrt (2 / L) * L = (3 / 5) * sqrt 2 * L ^ (1 / 2 : ℝ) := by
        have hsl : 0 < sqrt L := sqrt_pos.mpr hLpos
        rw [sqrt_div (by norm_num), ← Real.sqrt_eq_rpow]
        field_simp [hsl.ne']; rw [sq_sqrt hLpos.le]
      linarith
    exact (div_le_div_of_nonneg_right h4 hLpos.le).trans (hstep.trans (by linarith))
  set Rm2 : ℝ := (n : ℝ) + 2 * sqrt ((n : ℝ) * (L + s)) + 2 * (L + s)
  have hRm2_pos : 0 < Rm2 := by positivity
  set Rm : ℝ := sqrt Rm2
  have hRm_pos : 0 < Rm := sqrt_pos.mpr hRm2_pos
  have hRm2_le : Rm2 ≤ 2 * L * (1 + 2 * u) := by
    have h1 : (n : ℝ) = L * u ^ 2 := by rw [hu_sq, mul_div_cancel₀ _ hLpos.ne']
    have h2 : s ≤ (3 / 5) * u * L := (div_le_iff₀ hLpos).mp hsL
    have h3 : sqrt ((n : ℝ) * (L + s)) ≤ L * u * (1 + (3 / 10) * u) := by
      rw [← sqrt_sq (by positivity : 0 ≤ L * u * (1 + (3 / 10) * u))]
      refine sqrt_le_sqrt ?_
      rw [h1]
      have : L + s ≤ L * (1 + (3 / 5) * u) := by linarith
      calc L * u ^ 2 * (L + s) ≤ L * u ^ 2 * (L * (1 + (3 / 5) * u)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (L * u) ^ 2 * (1 + (3 / 5) * u) := by ring
        _ ≤ (L * u) ^ 2 * (1 + (3 / 10) * u) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) (sq_nonneg _)
        _ = (L * u * (1 + (3 / 10) * u)) ^ 2 := by ring
    have h4 : Rm2 ≤ 2 * L + L * u * (u + 2 * (1 + (3 / 10) * u) + 6 / 5) := by
      have : Rm2 = L * u ^ 2 + 2 * sqrt ((n : ℝ) * (L + s)) + 2 * (L + s) := by
        simp only [Rm2]; rw [h1]
      linarith
    have h5 : L * u * (u + 2 * (1 + (3 / 10) * u) + 6 / 5) ≤ L * u * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hlog3u_pos : 0 < log (3 / u) := log_pos (by rw [one_lt_div hu_pos]; linarith)
  have hulog : u * log (3 / u) ≤ 1 := by
    have h1 : log (3 / u) ≤ 2 * sqrt (3 / u) := by
      have hsq : sqrt (3 / u) ^ 2 = 3 / u := sq_sqrt (by positivity)
      have hlg := log_le_sub_one_of_pos (sqrt_pos.mpr (show 0 < 3 / u by positivity))
      have hlp : log (3 / u) = 2 * log (sqrt (3 / u)) := by
        conv_lhs => rw [← hsq]
        rw [log_pow, Nat.cast_ofNat]
      linarith
    calc u * log (3 / u) ≤ u * (2 * sqrt (3 / u)) :=
          mul_le_mul_of_nonneg_left h1 hu_pos.le
      _ = 2 * sqrt (3 * u) := by
          have hsu : 0 < sqrt u := sqrt_pos.mpr hu_pos
          rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 3), sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
          field_simp [hsu.ne']; rw [sq_sqrt hu_pos.le]
      _ ≤ 1 := by
          have : sqrt (3 * u) ≤ 1 / 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
          linarith
  set r2 : ℝ := 2 * L - 2 * (n : ℝ) * log (3 / u) - 4 * s - 10
  have hr2_ge : 2 * L * (1 - 2 * u) ^ 2 ≤ r2 := by
    have hn_eq : (n : ℝ) = L * u ^ 2 := by rw [hu_sq, mul_div_cancel₀ _ hLpos.ne']
    have h1 : 2 * (n : ℝ) * log (3 / u) ≤ 2 * L * u := by
      rw [hn_eq, show 2 * (L * u ^ 2) * log (3 / u) = (2 * L * u) * (u * log (3 / u)) by
        ring]
      exact mul_le_of_le_one_right (by positivity) hulog
    have h2 : 4 * s ≤ (12 / 5) * L * u := by
      have := (div_le_iff₀ hLpos).mp hsL; linarith
    have h3 : (10 : ℝ) ≤ (1 / 2) * L * u := by
      have : (2 : ℝ) ≤ L * u ^ 2 := by linarith
      have : (2 : ℝ) ≤ (L * u) * (1 / 20) :=
        this.trans (by rw [show L * u ^ 2 = (L * u) * u by ring]; exact
          mul_le_mul_of_nonneg_left hu_le (by positivity))
      linarith
    have h5 : 2 * L * (1 - (1 - 2 * u) ^ 2) ≥ 5 * (L * u) := by
      have : 1 - (1 - 2 * u) ^ 2 ≥ (5 / 2) * u := by nlinarith [sq_nonneg u]
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * L by positivity)
      linarith
    linarith
  set r : ℝ := sqrt r2
  have hr2_nn : 0 ≤ r2 := le_trans (mul_nonneg (by positivity) (sq_nonneg _)) hr2_ge
  have hr_ge : sqrt (2 * L) * (1 - 2 * u) ≤ r := by
    rw [← sqrt_sq (show 0 ≤ 1 - 2 * u by linarith), ← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt hr2_ge
  have hr_ge1 : 1 ≤ r := by
    have hs2L : 40 ≤ sqrt (2 * L) := le_sqrt_of_sq_le (by linarith)
    have : (1 : ℝ) ≤ 40 * (1 - 2 * u) := by linarith
    exact this.trans ((mul_le_mul_of_nonneg_right hs2L (by linarith)).trans hr_ge)
  have hr_le : r ≤ sqrt (2 * L) :=
    sqrt_le_sqrt (by simp only [r2]; linarith [mul_pos hnp hlog3u_pos])
  set Rp : ℝ := r - u * Rm
  have hRp_ge : sqrt (2 * L) * (1 - 4 * u) ≤ Rp := by
    have hRm_le : Rm ≤ sqrt (2 * L) * (1 + u) := by
      rw [← sqrt_sq (by positivity : 0 ≤ 1 + u), ← sqrt_mul (by positivity)]
      exact sqrt_le_sqrt (hRm2_le.trans
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) (by positivity)))
    have hur : u * Rm ≤ sqrt (2 * L) * (2 * u) :=
      (mul_le_mul_of_nonneg_left hRm_le hu_pos.le).trans (by
        rw [← mul_assoc, mul_comm u, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sqrt_nonneg _))
    linarith
  have h1m4u : 0 < 1 - 4 * u := by linarith
  have hRp_pos : 0 < Rp := lt_of_lt_of_le (mul_pos (sqrt_pos.mpr (by positivity)) h1m4u) hRp_ge
  have hRp_lt_Rm : Rp < Rm := by
    have : r < Rm := sqrt_lt_sqrt hr2_nn
      (by simp only [r2, Rm2]; linarith [mul_pos hnp hlog3u_pos,
        sqrt_nonneg ((n : ℝ) * (L + s))])
    linarith [mul_pos hu_pos hRm_pos]
  have hDelta : sqrt (((1 / Rp) / (1 / Rm)) ^ 2 - 1) ≤ 5 * ((n : ℝ) / L) ^ (1 / 4 : ℝ) := by
    have hrat : (1 / Rp) / (1 / Rm) = Rm / Rp := by field_simp [hRp_pos.ne', hRm_pos.ne']
    have hu14 : sqrt u = ((n : ℝ) / L) ^ (1 / 4 : ℝ) := by
      simp only [u]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← rpow_mul (by positivity)]
      norm_num
    rw [hrat, ← hu14]
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt hu_pos.le]
    have h1 : (Rm / Rp) ^ 2 ≤ (1 + 2 * u) / (1 - 4 * u) ^ 2 := by
      rw [div_pow, sq_sqrt hRm2_pos.le]
      have hRp2 : 2 * L * (1 - 4 * u) ^ 2 ≤ Rp ^ 2 := by
        have := mul_self_le_mul_self (mul_nonneg (sqrt_nonneg _) h1m4u.le) hRp_ge
        rw [← sq, ← sq, mul_pow, sq_sqrt (by positivity)] at this; exact this
      exact (div_le_div_iff₀ (sq_pos_of_pos hRp_pos) (sq_pos_of_pos h1m4u)).mpr (by
          calc Rm2 * (1 - 4 * u) ^ 2 ≤ 2 * L * (1 + 2 * u) * (1 - 4 * u) ^ 2 :=
                mul_le_mul_of_nonneg_right hRm2_le (sq_nonneg _)
            _ = (1 + 2 * u) * (2 * L * (1 - 4 * u) ^ 2) := by ring
            _ ≤ (1 + 2 * u) * Rp ^ 2 := mul_le_mul_of_nonneg_left hRp2 (by positivity))
    have h2 : (1 + 2 * u) / (1 - 4 * u) ^ 2 - 1 ≤ (5 : ℝ) ^ 2 * u := by
      rw [sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos h1m4u)]
      have hlow : 1 - 8 * u ≤ (1 - 4 * u) ^ 2 := by linarith [sq_nonneg (4 * u)]
      have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ (5 : ℝ) ^ 2 * u + 1 by positivity)
      have hu2 : u * u ≤ (1 / 20) * u := mul_le_mul_of_nonneg_right hu_le hu_pos.le
      linarith
    linarith
  obtain ⟨F, hFu, hFcard, hFcov⟩ := exists_unit_sphere_net (by omega : 1 ≤ n) hu_pos (by linarith)
  let badNorm : Set (Fin N → Fin n → ℝ) := {X | ∃ i : Fin N, Rm2 < normSq (X i)}
  let badCap : Set (Fin N → Fin n → ℝ) := {X | ∃ w ∈ F, ∀ i : Fin N, dot w (X i) ≤ r}
  have hbn_m : MeasurableSet badNorm := by
    have : badNorm = ⋃ i : Fin N, {X | Rm2 < normSq (X i)} := by ext X; simp [badNorm]
    rw [this]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply k).comp (measurable_pi_apply i)).pow_const 2)
  have hbc_m : MeasurableSet badCap := by
    have : badCap = ⋃ w ∈ F, ⋂ i : Fin N, {X | dot w (X i) ≤ r} := by ext X; simp [badCap]
    rw [this]
    exact MeasurableSet.biUnion F.countable_toSet fun w _ => MeasurableSet.iInter fun i =>
      measurableSet_le (Finset.measurable_sum _ fun k _ =>
        measurable_const.mul ((measurable_pi_apply k).comp (measurable_pi_apply i)))
        measurable_const
  have hbn_prob : (gMeas n N).real badNorm ≤ 1 / L := by
    have hu_eq : badNorm = ⋃ i : Fin N, {X | Rm2 < normSq (X i)} := by ext X; simp [badNorm]
    rw [hu_eq]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hterm : ∀ i : Fin N, (gMeas n N).real {X | Rm2 < normSq (X i)} ≤
          exp (-(L + s)) := fun i => by
      have hmp : MeasurePreserving (fun X : Fin N → Fin n → ℝ => X i)
          (gMeas n N) (gaussVec n) :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin N => gaussVec n) i
      have hms : MeasurableSet {z : Fin n → ℝ | Rm2 < normSq z} :=
        measurableSet_lt measurable_const
          (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2)
      have heq : (gMeas n N).real {X | Rm2 < normSq (X i)} =
          (gaussVec n).real {z | Rm2 < normSq z} := by
        simp only [Measure.real, ← hmp.measure_preimage hms.nullMeasurableSet]; rfl
      rw [heq]; exact stdGaussianVec_normSq_tail (by omega) (by positivity : 0 < L + s)
    calc ∑ i : Fin N, (gMeas n N).real {X | Rm2 < normSq (X i)}
        ≤ ∑ _i : Fin N, exp (-(L + s)) := sum_le_sum fun i _ => hterm i
      _ = (N : ℝ) * exp (-(L + s)) := by simp
      _ = 1 / L := by
          rw [neg_add, exp_add, exp_neg, exp_neg, hexpL, exp_log hLpos,
            ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul, one_div]
  have hbc_prob : (gMeas n N).real badCap ≤ 1 / L :=
    gaussian_badCap_prob_le hn hu_pos hu_le hLge hNpos hr_ge1 hr_le
      (sq_sqrt hr2_nn) F hFu hFcard
  refine ⟨(badNorm ∪ badCap)ᶜ, (hbn_m.union hbc_m).compl, ?_, fun X hX => ?_⟩
  · rw [measureReal_compl (hbn_m.union hbc_m), real_univ_one _]
    have hun := (measureReal_union_le (μ := gMeas n N) badNorm badCap).trans
      (add_le_add hbn_prob hbc_prob)
    have h2L : 1 / L + 1 / L = 2 / L := by ring
    linarith
  · have hnorm_ok : ∀ i : Fin N, eNorm (X i) ≤ Rm := fun i => by
      have hle : normSq (X i) ≤ Rm2 := le_of_not_gt fun h => hX (Or.inl ⟨i, h⟩)
      exact sqrt_le_sqrt hle
    have hcap_ok : ∀ w ∈ F, ∃ i : Fin N, r < dot w (X i) := fun w hw => by
      by_contra hall
      exact hX (Or.inr ⟨w, hw, fun i => le_of_not_gt fun h => hall ⟨i, h⟩⟩)
    have hin : ∀ x : Fin n → ℝ, eNorm x ≤ 1 / Rm → x ∈ hPoly X := fun x hx i =>
      (dot_le_euclidNorm_mul x (X i)).trans <|
        (mul_le_mul hx (hnorm_ok i) (euclidNorm_nonneg _) (by positivity)).trans_eq
          (one_div_mul_cancel hRm_pos.ne')
    have hout : ∀ x ∈ hPoly X, eNorm x ≤ 1 / Rp := fun x hx => by
      by_cases hx0 : eNorm x = 0
      · rw [hx0]; positivity
      · have hxp : 0 < eNorm x := lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm hx0)
        let ux : Fin n → ℝ := (1 / eNorm x) • x
        have hux : normSq ux = 1 := by
          simp only [normSq, ux, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
          change (1 / eNorm x) ^ 2 * normSq x = 1
          rw [one_div, inv_pow, euclidNorm_sq, inv_mul_cancel₀
              (by have := sq_pos_of_pos hxp; rw [euclidNorm_sq] at this; exact this.ne')]
        obtain ⟨w, hwF, huw⟩ := hFcov ux hux
        obtain ⟨i, hi⟩ := hcap_ok w hwF
        have hux_gt : Rp < dot ux (X i) := by
          have hdiff : dot w (X i) - dot ux (X i) ≤ u * Rm := by
            have heq : dot w (X i) - dot ux (X i) = dot (w - ux) (X i) := by rw [dot_sub_left]
            have hsym : eNorm (w - ux) = eNorm (ux - w) := by
              unfold eNorm; congr 1; simp only [normSq, Pi.sub_apply]
              exact sum_congr rfl fun k _ => by ring
            rw [heq]
            exact (dot_le_euclidNorm_mul _ _).trans
              (mul_le_mul (hsym.le.trans huw) (hnorm_ok i) (euclidNorm_nonneg _) hu_pos.le)
          linarith
        have hle1 : dot ux (X i) ≤ 1 / eNorm x := by
          simp only [ux, dot_smul_left]; exact mul_le_of_le_one_right (by positivity) (hx i)
        have hlt : Rp < 1 / eNorm x := hux_gt.trans_le hle1
        exact (le_div_iff₀ hRp_pos).mpr ((mul_comm (eNorm x) Rp) ▸
          ((lt_div_iff₀ hxp).mp hlt).le)
    have hbdd : Bornology.IsBounded (hPoly X) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1 / Rp, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      refine le_trans ?_ (hout x hx)
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (single_le_sum (f := fun j => x j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    exact ⟨hbdd, 1 / Rm, 1 / Rp, by positivity,
      one_div_lt_one_div_of_lt hRp_pos hRp_lt_Rm, hin, hout, hDelta⟩

/-! ## Section 6: Main exported theorems (Complete Expansion Phase Diagram) -/

private lemma shell_nonexpander_event {n N : ℕ} (hn : 2 ≤ n)
    (hL : 400 * (n : ℝ) ≤ log (N : ℝ)) :
    ∃ E : Set (Fin N → Fin n → ℝ), NullMeasurableSet E (gMeas n N) ∧
      ENNReal.ofReal (1 - 3 / log (N : ℝ) ^ (1 / 8 : ℝ)) ≤ gMeas n N E ∧
      ∀ X ∈ E, IsCompact (hPoly X) ∧
        (∃ hfin : (polytopeVertices (hPoly X)).Finite,
          (polytopeSkeleton (hPoly X)).Connected ∧
          @IsRegularGraph _ hfin.fintype (polytopeSkeleton (hPoly X)) n ∧
          (1 / 5 : ℝ) * (log (N : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
            (@Fintype.card _ hfin.fintype : ℝ) ∧
          (@Fintype.card _ hfin.fintype : ℝ) ≤ (40 * log (N : ℝ)) ^ n ∧
          ∃ u v : polytopeVertices (hPoly X),
            (1 / 5 : ℝ) * (log (N : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
              ((polytopeSkeleton (hPoly X)).dist u v : ℝ)) ∧
        (∀ ε c : ℝ, 0 < ε → ε ≤ 1 / 2 →
          40 * (n : ℝ) ^ (5 / 4 : ℝ) * log (40 * log (N : ℝ)) ≤
            ε * log (N : ℝ) ^ (1 / 4 : ℝ) →
          40 * (n : ℝ) ^ (5 / 4 : ℝ) * log (40 * log (N : ℝ)) /
            (ε * log (N : ℝ) ^ (1 / 4 : ℝ)) ≤ c →
          ¬ IsPolytopeVertexExpander (hPoly X) ε c ∧
          ¬ IsPolytopeOpenNbhdExpander (hPoly X) ε (1 + c) ∧
          ¬ IsPolytopeEdgeExpander (hPoly X) ε ((n : ℝ) * c)) := by
  let _ := isProb_gMeas n N
  set L : ℝ := log (N : ℝ)
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  have hnge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLge : 800 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨Eshell, hEs_m, hEs_prob, hEs_spec⟩ := gaussian_shell_event_prob hn hL
  set Bv : ℝ := L ^ (1 / 8 : ℝ) * (40 * sqrt L) ^ n
  have hBv_pos : 0 < Bv := by positivity
  have hBv_le : Bv ≤ (40 * L) ^ n := by
    simp only [Bv]; rw [mul_pow, mul_pow, mul_comm (L ^ (1 / 8 : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hLpos.le,
      ← rpow_add hLpos, ← rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hvc_int := integrable_vertexCount n N
  let g0 : (Fin N → Fin n → ℝ) → ℝ := hvc_int.aestronglyMeasurable.mk (fun X => (vertexCount X : ℝ))
  have hgm : Measurable g0 := hvc_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgae : (fun X => (vertexCount X : ℝ)) =ᵐ[gMeas n N] g0 :=
    hvc_int.aestronglyMeasurable.ae_eq_mk
  let badVg : Set (Fin N → Fin n → ℝ) := {X | Bv < g0 X}
  have hbm : MeasurableSet badVg := measurableSet_lt measurable_const hgm
  have hmark : (gMeas n N).real badVg ≤ 1 / L ^ (1 / 8 : ℝ) := by
    have h1 : Bv * (gMeas n N).real badVg ≤
        ∫ X, (vertexCount X : ℝ) ∂gMeas n N := by
      have h2 : Bv * (gMeas n N).real badVg =
          ∫ X, badVg.indicator (fun _ => Bv) X ∂gMeas n N := by
        rw [integral_indicator_const _ hbm, smul_eq_mul, mul_comm]
      rw [h2]
      refine integral_mono_ae ((integrable_const Bv).indicator hbm) hvc_int ?_
      filter_upwards [hgae] with X hX
      by_cases hx : X ∈ badVg
      · rw [Set.indicator_of_mem hx, hX]; exact le_of_lt hx
      · rw [Set.indicator_of_notMem hx]; exact Nat.cast_nonneg _
    have hle := h1.trans (expected_vertexCount_le hn hL)
    rw [le_div_iff₀ (by positivity)]
    have hprod : (gMeas n N).real badVg * L ^ (1 / 8 : ℝ) *
        (40 * sqrt L) ^ n ≤ 1 * (40 * sqrt L) ^ n := by
      calc (gMeas n N).real badVg * L ^ (1 / 8 : ℝ) * (40 * sqrt L) ^ n
          = Bv * (gMeas n N).real badVg := by simp only [Bv]; ring
        _ ≤ 1 * (40 * sqrt L) ^ n := by rw [one_mul]; exact hle
    exact le_of_mul_le_mul_right hprod (by positivity)
  let Egood : Set (Fin N → Fin n → ℝ) :=
    (Eshell ∩ badVgᶜ) ∩ {X | PolytopeGP X ∧ (vertexCount X : ℝ) = g0 X}
  have hae_full : (Eshell ∩ badVgᶜ : Set (Fin N → Fin n → ℝ)) =ᵐ[gMeas n N]
      Egood := by
    filter_upwards [ae_polytopeGP n N, hgae] with X hgp hgx
    exact propext ⟨fun h => ⟨h, hgp, hgx⟩, And.left⟩
  have hprob_good : ENNReal.ofReal (1 - 3 / L ^ (1 / 8 : ℝ)) ≤
      gMeas n N Egood := by
    rw [← measure_congr hae_full]
    have hreal : 1 - 3 / L ^ (1 / 8 : ℝ) ≤
        (gMeas n N).real (Eshell ∩ badVgᶜ) := by
      have hsub : (Eshell ∩ badVgᶜ)ᶜ = Eshellᶜ ∪ badVg := by
        ext X; simp [Classical.or_iff_not_imp_left]
      have hm_inter : MeasurableSet (Eshell ∩ badVgᶜ) := hEs_m.inter hbm.compl
      rw [← compl_compl (Eshell ∩ badVgᶜ), measureReal_compl hm_inter.compl, real_univ_one _, hsub]
      have hun := measureReal_union_le (μ := gMeas n N) Eshellᶜ badVg
      have hec : (gMeas n N).real Eshellᶜ ≤ 2 / L := by
        rw [measureReal_compl hEs_m, real_univ_one _]; linarith
      have hpow18 : L ^ (1 / 8 : ℝ) ≤ L := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ L by linarith)
          (show (1 / 8 : ℝ) ≤ 1 by norm_num)
        rwa [rpow_one] at h1
      have hL18 : 2 / L ≤ 2 / L ^ (1 / 8 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow18
      have h3 : 2 / L ^ (1 / 8 : ℝ) + 1 / L ^ (1 / 8 : ℝ) = 3 / L ^ (1 / 8 : ℝ) := by ring
      linarith
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  refine ⟨Egood, (hEs_m.inter hbm.compl).nullMeasurableSet.congr hae_full, hprob_good,
    fun X ⟨⟨hXs, hXnv⟩, hgp, hgx⟩ => ?_⟩
  rcases hEs_spec X hXs with ⟨hbdd, ρm, ρp, hρm, hρlt, hin, hout, hDelta⟩
  have hclosed : IsClosed (hPoly X) := by
    rw [show hPoly X = ⋂ i : Fin N, {x : Fin n → ℝ | ∑ j : Fin n, x j * X i j ≤ 1} by
      ext x; simp [hPoly, halfspacePolytope, dot]]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).mul continuous_const)
      continuous_const
  have hcomp : IsCompact (hPoly X) :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hfin : (polytopeVertices (hPoly X)).Finite :=
    (finite_and_vertexCount_le_choose hgp).1
  have hcard_le : (@Fintype.card _ hfin.fintype : ℝ) ≤ (40 * L) ^ n := by
    have h1 : (vertexCount X : ℝ) ≤ Bv := le_of_not_gt fun h => hXnv (show Bv < g0 X by linarith)
    have h2 : vertexCount X = @Fintype.card _ hfin.fintype :=
      @Nat.card_eq_fintype_card _ hfin.fintype
    exact (h2 ▸ h1).trans hBv_le
  have hconn : (polytopeSkeleton (hPoly X)).Connected :=
    skeleton_connected_of_bounded (by omega) hgp hbdd
  have hreg : @IsRegularGraph _ hfin.fintype (polytopeSkeleton (hPoly X)) n :=
    skeleton_isRegular_of_bounded (by omega) hgp hbdd hfin
  have hinner_norm : ∀ i : Fin N, eNorm (X i) ≤ 1 / ρm := fun i => by
    by_cases h0 : eNorm (X i) = 0
    · rw [h0]; positivity
    · have hp : 0 < eNorm (X i) := lt_of_le_of_ne (euclidNorm_nonneg _) (Ne.symm h0)
      have hx : (ρm / eNorm (X i)) • X i ∈ hPoly X := hin _ (by
        have hsq : normSq ((ρm / eNorm (X i)) • X i) = ρm ^ 2 := by
          simp only [normSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
          change (ρm / eNorm (X i)) ^ 2 * normSq (X i) = ρm ^ 2
          rw [← euclidNorm_sq, div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hp).ne']
        rw [eNorm, hsq, sqrt_sq hρm.le])
      have hd := hx i
      rw [dot_smul_left, ← euclidNormSq_eq_dot, ← euclidNorm_sq, sq,
        div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at hd
      exact (le_div_iff₀' hρm).mpr hd
  obtain ⟨_, uV, vV, hreach_uv, hsh⟩ := shell_diameter_lower_bound hn hgp hρm hρlt hinner_norm hout
  have hdist_ge : (1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
      ((polytopeSkeleton (hPoly X)).dist uV vV : ℝ) := by
    refine le_trans ?_ hsh
    have hrad_pos : 0 < sqrt ((ρp / ρm) ^ 2 - 1) :=
      sqrt_pos.mpr (by have : 1 < ρp / ρm := (one_lt_div hρm).mpr hρlt; nlinarith)
    have hinv : (L / (n : ℝ)) ^ (1 / 4 : ℝ) * ((n : ℝ) / L) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show L / (n : ℝ) * ((n : ℝ) / L) = 1 by field_simp [hnp.ne', hLpos.ne'], Real.one_rpow]
    rw [le_div_iff₀ hrad_pos]
    calc (1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) * sqrt ((ρp / ρm) ^ 2 - 1)
        ≤ (1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) * (5 * ((n : ℝ) / L) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hDelta (by positivity)
      _ = (L / (n : ℝ)) ^ (1 / 4 : ℝ) * ((n : ℝ) / L) ^ (1 / 4 : ℝ) := by ring
      _ = 1 := hinv
  have hdist_le_card : ((polytopeSkeleton (hPoly X)).dist uV vV : ℝ) ≤
      (@Fintype.card _ hfin.fintype : ℝ) := by
    let _ := hfin.fintype
    obtain ⟨p, hp⟩ := hreach_uv.exists_walk_length_eq_dist
    have hsp := p.isPath_of_length_eq_dist hp
    have hnodup := hsp.support_nodup
    have hlen : p.length < Fintype.card (polytopeVertices (hPoly X)) := by
      have := hnodup.length_le_card
      rw [SimpleGraph.Walk.length_support] at this; omega
    rw [← hp]; exact_mod_cast hlen.le
  refine ⟨hcomp, ⟨hfin, hconn, hreg, hdist_ge.trans hdist_le_card, hcard_le, uV, vV, hdist_ge⟩,
    fun ε c hε0 hε1 hthresh hc => ?_⟩
  have hnot_v : ¬ IsPolytopeVertexExpander (hPoly X) ε c := by
    rintro ⟨hf', _, hexp⟩
    let _ : Fintype (polytopeVertices (hPoly X)) := hf'.fintype
    have hf_eq : Fintype.card (polytopeVertices (hPoly X)) =
        @Fintype.card _ hfin.fintype := @Fintype.card_congr _ _ _ hfin.fintype (Equiv.refl _)
    set rate : ℝ := 40 * (n : ℝ) ^ (5 / 4 : ℝ) * log (40 * L) / (ε * L ^ (1 / 4 : ℝ))
    have hlog40 : 1 ≤ log (40 * L) := (log_exp 1).symm.le.trans
        (log_le_log (exp_pos 1) (by linarith [exp_one_lt]))
    have hrate_pos : 0 < rate := by positivity
    have hrate_le1 : rate ≤ 1 := (div_le_one (by positivity)).mpr hthresh
    set c' : ℝ := min c 1
    have hc'_pos : 0 < c' := lt_min (hrate_pos.trans_le hc) zero_lt_one
    have hc'_le1 : c' ≤ 1 := min_le_right _ _
    have hrate_c' : rate ≤ c' := le_min hc hrate_le1
    have hexp' : IsVertexExpander (polytopeSkeleton (hPoly X)) ε c' :=
      fun S hSn hSc => (mul_le_mul_of_nonneg_right (min_le_left c 1) (Nat.cast_nonneg _)).trans
        (hexp S hSn hSc)
    set D : ℕ := (polytopeSkeleton (hPoly X)).dist uV vV
    have hD_low : (1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) ≤ (D : ℝ) := hdist_ge
    have hn54 : (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have : (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
        rw [← rpow_add hnp]; norm_num
      rwa [rpow_one, eq_comm] at this
    have hLn14 : (L / (n : ℝ)) ^ (1 / 4 : ℝ) = L ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.div_rpow hLpos.le hnp.le _
    have hD_6 : 6 / ε ≤ (D : ℝ) := by
      have h1 : 8 * (n : ℝ) * log (40 * L) / ε ≤
          (1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [hLn14, div_le_iff₀ hε0]
        have hn14p : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
        have := hthresh; rw [hn54] at this
        have h2 : 40 * (n : ℝ) * log (40 * L) ≤
            ε * (L ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hn14p]; linarith
        linarith
      refine (div_le_div_of_nonneg_right ?_ hε0.le).trans (h1.trans hD_low)
      nlinarith
    have hbound := vertexExpander_le_of_dist (G := polytopeSkeleton (hPoly X))
      hreach_uv rfl hε0 hε1 hc'_pos hc'_le1 hD_6 hexp'
    have hVpos : (0 : ℝ) < (Fintype.card (polytopeVertices (hPoly X)) : ℝ) :=
      lt_of_lt_of_le (by positivity) (hD_6.trans (hf_eq ▸ hdist_le_card))
    have hlogV : log (Fintype.card (polytopeVertices (hPoly X)) : ℝ) ≤
        (n : ℝ) * log (40 * L) := by
      have := log_le_log hVpos (hf_eq ▸ hcard_le)
      rwa [log_pow] at this
    have hle_rate : 8 * log (Fintype.card (polytopeVertices (hPoly X)) : ℝ) /
        (ε * (D : ℝ)) ≤ rate := by
      calc 8 * log (Fintype.card (polytopeVertices (hPoly X)) : ℝ) / (ε * (D : ℝ))
          ≤ (8 * ((n : ℝ) * log (40 * L))) /
              (ε * ((1 / 5 : ℝ) * (L / (n : ℝ)) ^ (1 / 4 : ℝ))) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity)
              (mul_le_mul_of_nonneg_left hD_low hε0.le)
        _ = rate := by
            simp only [rate]; rw [hLn14, hn54]
            have hn14 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
            have hL14 : 0 < L ^ (1 / 4 : ℝ) := by positivity
            field_simp [hε0.ne', hn14.ne', hL14.ne']; ring
    linarith
  have hnot_o : ¬ IsPolytopeOpenNbhdExpander (hPoly X) ε (1 + c) := by
    rintro ⟨hf', h1, ho⟩
    exact hnot_v ⟨hf', h1, @isVertexExpander_of_isOpenNbhdExpander _ hf'.fintype _ _ _ ho⟩
  have hnot_e : ¬ IsPolytopeEdgeExpander (hPoly X) ε ((n : ℝ) * c) := by
    rintro ⟨hf', h1, he⟩
    have hreg' : @IsRegularGraph _ hf'.fintype (polytopeSkeleton (hPoly X)) n := by
      convert hreg
    have hv := @isVertexExpander_of_isEdgeExpander_regular _ hf'.fintype _ n (by omega) hreg' _ _ he
    rw [mul_div_cancel_left₀ c hnp.ne'] at hv; exact hnot_v ⟨hf', h1, hv⟩
  exact ⟨hnot_v, hnot_o, hnot_e⟩

end Helpers
private lemma mo503252_rate_bound {m L : ℝ} (hm : 4 ≤ m) (hL1 : m ^ 6 ≤ L)
    (hL2 : L ≤ 2 * m ^ 6) :
    m ^ (5 / 4 : ℝ) * Real.log (40 * L) / L ^ (1 / 4 : ℝ) ≤ 80 * (m ^ (1 / 8 : ℝ))⁻¹ := by
  have hmp : 0 < m := by linarith
  have hLp : 0 < L := lt_of_lt_of_le (pow_pos hmp 6) hL1
  have hlg : Real.log (40 * L) ≤ 80 * m ^ (1 / 8 : ℝ) := by
    have h1 : Real.log (40 * L) ≤ Real.log 80 + 6 * Real.log m := by
      have h0 := Real.log_le_log (by positivity) (show 40 * L ≤ (80 : ℝ) * m ^ 6 by linarith)
      rw [Real.log_mul (by norm_num : (80 : ℝ) ≠ 0) (by positivity), Real.log_pow,
        Nat.cast_ofNat] at h0
      exact h0
    have hlm : Real.log m ≤ 8 * m ^ (1 / 8 : ℝ) := by
      have h0 : Real.log (m ^ (1 / 8 : ℝ)) ≤ m ^ (1 / 8 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hmp _)).trans (by linarith)
      rw [Real.log_rpow hmp] at h0; linarith
    have hl80 : Real.log 80 ≤ 32 * m ^ (1 / 8 : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have he8 : (80 : ℝ) ≤ Real.exp 8 := by
        have h8 : (2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt]) 8
        rw [← Real.exp_nat_mul] at h8; norm_num at h8; linarith
      have h80 : Real.log 80 ≤ 8 := (Real.log_le_log (by norm_num) he8).trans_eq (Real.log_exp 8)
      linarith [mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ 32 by norm_num)]
    linarith
  have hden : m ^ (3 / 2 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hL1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((6 : ℕ) : ℝ) * (1 / 4 : ℝ) = 3 / 2 by norm_num] at this
  calc m ^ (5 / 4 : ℝ) * Real.log (40 * L) / L ^ (1 / 4 : ℝ)
      ≤ (m ^ (5 / 4 : ℝ) * (80 * m ^ (1 / 8 : ℝ))) / m ^ (3 / 2 : ℝ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlg (by positivity))
          (by positivity) hden
    _ = 80 * m ^ (-1 / 8 : ℝ) := by
        rw [mul_left_comm, mul_div_assoc, ← Real.rpow_add (by positivity),
          ← Real.rpow_sub (by positivity)]; norm_num
    _ = 80 * (m ^ (1 / 8 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg (by positivity), show -(1 / 8 : ℝ) = -1 / 8 by ring]

private lemma expander_prob_lt_half {n N : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hc : 0 < c) (hLk : 400 * (n : ℝ) ≤ Real.log (N : ℝ))
    (hL6 : (6 : ℝ) ^ 8 < Real.log (N : ℝ))
    (hsk : (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (N : ℝ)) /
      Real.log (N : ℝ) ^ (1 / 4 : ℝ) < ε * min c 1 / 40) :
    gaussianHalfspaceMeasure n N
      {X | IsPolytopeVertexExpander (halfspacePolytope X) ε c} < 1 / 2 := by
  set L := Real.log (N : ℝ)
  let _ := isProb_gMeas n N
  have hLpos : 0 < L := lt_trans (by positivity) hL6
  have hc0 : 0 < min c 1 := lt_min hc zero_lt_one
  have hrc : 40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * L) /
      (ε * L ^ (1 / 4 : ℝ)) ≤ min c 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (show 0 < L ^ (1 / 4 : ℝ) by positivity)).mp hsk]
  have hth : 40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * L) ≤ ε * L ^ (1 / 4 : ℝ) :=
    (div_le_one (by positivity)).mp (hrc.trans (min_le_right c 1))
  obtain ⟨E, hEm, hEp, hEspec⟩ := shell_nonexpander_event hn hLk
  have hsubA : {X : Fin N → Fin n → ℝ | IsPolytopeVertexExpander (halfspacePolytope X) ε c} ⊆
      Eᶜ := fun X hXA hXE =>
    ((hEspec X hXE).2.2 ε (min c 1) hε0 hε1 hth hrc).1
      (let ⟨hf, h1, hv⟩ := hXA; ⟨hf, h1, fun S hSn hSc =>
        (mul_le_mul_of_nonneg_right (min_le_left c 1) (Nat.cast_nonneg _)).trans (hv S hSn hSc)⟩)
  have hL18 : (6 : ℝ) < L ^ (1 / 8 : ℝ) := by
    have := Real.rpow_lt_rpow (by positivity) hL6 (show (0 : ℝ) < 1 / 8 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at this
  have h3lt : 3 / L ^ (1 / 8 : ℝ) < 1 / 2 :=
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hgt : (1 / 2 : ℝ≥0∞) < gaussianHalfspaceMeasure n N E :=
    lt_of_lt_of_le (by
      rw [hhalf]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hEp
  have hadd : (1 : ℝ≥0∞) < 1 / 2 + gaussianHalfspaceMeasure n N E := by
    conv_lhs => rw [← ENNReal.add_halves (1 : ℝ≥0∞)]
    simp only [one_div] at hgt ⊢
    exact (ENNReal.add_lt_add_iff_left (ENNReal.inv_ne_top.mpr two_ne_zero)).mpr hgt
  exact ((measure_mono hsubA).trans_eq (prob_compl_eq_one_sub₀ hEm)).trans_lt
    (ENNReal.sub_lt_of_lt_add prob_le_one hadd)

private noncomputable def mo503252NSeq (k : ℕ) : ℕ :=
  Nat.ceil (Real.exp (((k + 2 : ℕ) : ℝ) ^ 6))

private lemma mo503252_log_bds (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) ^ 6 ≤ Real.log (mo503252NSeq k : ℝ) ∧
    Real.log (mo503252NSeq k : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) ^ 6 := by
  have hm : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
  have hpos : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 6 := pow_nonneg (by linarith) 6
  have hlow : Real.exp (((k + 2 : ℕ) : ℝ) ^ 6) ≤ (mo503252NSeq k : ℝ) := Nat.le_ceil _
  have hup : (mo503252NSeq k : ℝ) ≤ 2 * Real.exp (((k + 2 : ℕ) : ℝ) ^ 6) := by
    have h1 : (mo503252NSeq k : ℝ) ≤ Real.exp (((k + 2 : ℕ) : ℝ) ^ 6) + 1 :=
      (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    linarith [Real.one_le_exp hpos]
  refine ⟨(Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) hlow), ?_⟩
  have h1 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlow) hup
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h1
  linarith [log_two_bounds_elem.2, (one_le_pow₀ (by linarith) : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 6)]

private lemma tendsto_add_two_real : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_atTop.mpr fun B => eventually_atTop.mpr
    ⟨Nat.ceil B, fun k hk =>
      (Nat.le_ceil B).trans (by exact_mod_cast (by omega : Nat.ceil B ≤ k + 2))⟩

private lemma mo503252_inv_rpow_tendsto :
    Tendsto (fun k : ℕ => (80 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ))⁻¹) atTop (𝓝 0) := by
  have h2 : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_add_two_real
  simpa only [mul_zero, Function.comp_def] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h2)

private lemma mo503252_rate_tendsto :
    Tendsto (fun k : ℕ =>
      ((k + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (mo503252NSeq k : ℝ)) /
        Real.log (mo503252NSeq k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun k => ?_)
    ((eventually_ge_atTop 2).mono fun k hk => ?_) mo503252_inv_rpow_tendsto
  · have hm : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    have h64 : (64 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 6 :=
      (by norm_num : (64 : ℝ) ≤ 2 ^ 6).trans (pow_le_pow_left₀ zero_le_two hm 6)
    have hLk : (64 : ℝ) ≤ Real.log (mo503252NSeq k : ℝ) := h64.trans (mo503252_log_bds k).1
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.log_nonneg (by linarith))) (Real.rpow_nonneg (by linarith) _)
  · have hm : (4 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + 2)
    exact mo503252_rate_bound hm (mo503252_log_bds k).1 (mo503252_log_bds k).2

private lemma mo503252_witness_seq :
    ∃ nSeq NSeq : ℕ → ℕ, (∀ k, 2 ≤ nSeq k) ∧ Tendsto nSeq atTop atTop ∧
      Tendsto (fun k => (NSeq k : ℝ) / (nSeq k : ℝ)) atTop atTop ∧
      (∀ᶠ k in atTop, 400 * (nSeq k : ℝ) ≤ Real.log (NSeq k : ℝ)) ∧
      (∀ᶠ k in atTop, (6 : ℝ) ^ 8 < Real.log (NSeq k : ℝ)) ∧
      Tendsto (fun k =>
        (nSeq k : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (NSeq k : ℝ)) /
          Real.log (NSeq k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun k => k + 2, mo503252NSeq, fun k => Nat.le_add_left 2 k,
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun k hk => by omega⟩,
    ?_, ?_, ?_, mo503252_rate_tendsto⟩
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_add_two_real
    have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    rw [le_div_iff₀ (by linarith)]
    have hpow : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 6 := by
      rw [← sq]; exact pow_le_pow_right₀ h1 (by omega)
    have hexp : ((k + 2 : ℕ) : ℝ) ^ 6 ≤ Real.exp (((k + 2 : ℕ) : ℝ) ^ 6) := by
      linarith [Real.add_one_le_exp (((k + 2 : ℕ) : ℝ) ^ 6)]
    exact (hpow.trans hexp).trans (Nat.le_ceil _)
  · refine (eventually_ge_atTop 2).mono fun k hk => ?_
    have hm : (4 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + 2)
    have h5 : (400 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 5 :=
      (by norm_num : (400 : ℝ) ≤ 4 ^ 5).trans (pow_le_pow_left₀ (by norm_num) hm 5)
    have h6 : 400 * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 6 :=
      (mul_le_mul_of_nonneg_right h5 (by linarith)).trans_eq (by ring)
    exact h6.trans (mo503252_log_bds k).1
  · refine (eventually_ge_atTop 18).mono fun k hk => ?_
    have hm : (20 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ k + 2)
    have hlt : (6 : ℝ) ^ 8 < 20 ^ 6 := by norm_num
    exact (hlt.trans_le (pow_le_pow_left₀ (by norm_num) hm 6)).trans_le (mo503252_log_bds k).1

/-- **Theorem 1d (Canonical negative resolution of MathOverflow 503252)**:
There do NOT exist uniform constants `eps in (0, 1 / 2]` and `c > 0` such that along every jointly
growing superlinear regime `n_k >= 2`, `n_k -> infty`, `N_k / n_k -> infty`, the random Gaussian
halfspace polytope `P(X)` is an `(eps, c)`-vertex expander with probability at least `1 / 2`
frequently (in fact, along `n_k = k + 2`, `N_k = ceil(exp((k + 2)^6))`, the probability of
`(eps, c)`-vertex expansion tends to `0` for EVERY `eps in (0, 1 / 2]` and EVERY `c > 0`). -/
theorem mathoverflow_503252 :
    ¬ ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < c ∧
      ∀ nSeq NSeq : ℕ → ℕ,
        (∀ k, 2 ≤ nSeq k) →
        Tendsto nSeq atTop atTop →
        Tendsto (fun k => (NSeq k : ℝ) / (nSeq k : ℝ)) atTop atTop →
        ∃ᶠ k in atTop,
          (1 / 2 : ℝ≥0∞) ≤ gaussianHalfspaceMeasure (nSeq k) (NSeq k)
            {X | IsPolytopeVertexExpander (halfspacePolytope X) ε c} := by
  rintro ⟨ε, c, hε0, hε1, hc, hall⟩
  obtain ⟨nSeq, NSeq, hn2, hntop, hratio, hL_ev, hbigL, hrate⟩ := mo503252_witness_seq
  have hc0 : 0 < min c 1 := lt_min hc zero_lt_one
  have hev : ∀ᶠ k in atTop,
      gaussianHalfspaceMeasure (nSeq k) (NSeq k)
        {X | IsPolytopeVertexExpander (halfspacePolytope X) ε c} < 1 / 2 :=
    ((hL_ev.and ((tendsto_order.mp hrate).2 _ (by positivity))).and hbigL).mono
      fun k ⟨⟨hLk, hsk⟩, hL6⟩ => expander_prob_lt_half (hn2 k) hε0 hε1 hc hLk hL6 hsk
  obtain ⟨k, hgood, hbad⟩ := ((hall nSeq NSeq hn2 hntop hratio).and_eventually hev).exists
  exact not_lt_of_ge hgood hbad

end Mathoverflow503252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503252.main) :=
  Mathoverflow503252.mathoverflow_503252
