import OMAStatements.S_arxiv_2206_06881

/-!
# Conjecture 8.4 of *Combinatorial Derived Matroids* is false: the Fano matroid

Take `F = ZMod 2` and the Fano matrix `R ∈ F^{3×7}` whose column `j` is the binary expansion of
`j + 1`, and let `M = M(R)` be the Fano matroid. Over `ZMod 2` a set of columns is independent
exactly when no nonempty subset of it sums to zero, and the zero-sum subsets of the seven columns
are the 16 words of the Hamming code. So the circuits of `M` are the seven lines (weight 3) and
the seven line complements (weight 4), and the indicator vectors of the circuits are circuit
vectors of `R`.

With circuits `c0 = {0,1,2}`, `c2 = {1,2,3,4}`, `c3 = {1,3,5}`, `c6 = {2,4,5}`, `c7 = {0,1,3,6}`,
`c10 = {0,2,4,6}`, `c11 = {0,5,6}`:
* `{c3, c7, c11}`, `{c6, c10, c11}`, `{c2, c3, c6}` (supports of size 5, rank 3, nullity 2) and
  `{c0, c2, c7, c10}` (support of size 6, nullity 3) lie in `A₀`;
* `{c3, c6, c7, c10} = ({c3, c7, c11} ∪ {c6, c10, c11}) \ {c11}` lies in `A₁`, the intersection
  `{c11}` not being in `A₀`;
* `{c2, c3, c7, c10} = ({c2, c3, c6} ∪ {c3, c6, c7, c10}) \ {c6}` lies in `A₂`, the intersection
  `{c3, c6}` not being in `A₁`;
* `S = {c0, c2, c3, c7} = ({c0, c2, c7, c10} ∪ {c2, c3, c7, c10}) \ {c10}` lies in `A₃`, the
  intersection `{c2, c7, c10}` not being in `A₂`.

The non-memberships come from one invariant of all stages: every member has at least three
elements, and a member with exactly three elements has support of size at most 5 (the support
of `{c2, c7, c10}` has six elements). The invariant holds for `A₀` because ranks are at most 3
and two distinct circuits cover at least five points; `ε` preserves it because two distinct
3-sets of circuits sharing two circuits cannot both have supports of size at most 5. The
indicator vectors of `c0, c2, c3, c7` are linearly independent, so `S` is dependent in `δM` and
independent in `δ_OW(R)`. (A computer enumeration, not used here, shows more: `δM` has rank 3
while `δ_OW(R)` has rank 4, so every basis of `δ_OW(R)` is a counterexample.)
-/

namespace OMA.X_arxiv_2206_06881

open OMA.S_arxiv_2206_06881

/-! ## Linear independence over `ZMod 2` -/

lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide +kernel

/-- Over `ZMod 2`, a finite family is linearly independent iff no nonempty subfamily sums to
zero. -/
lemma linIndepOn_zmod2_iff {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module (ZMod 2) V]
    (v : ι → V) (s : Finset ι) :
    LinearIndepOn (ZMod 2) v (s : Set ι) ↔ ∀ t ∈ s.powerset, ∑ j ∈ t, v j = 0 → t = ∅ := by
  rw [linearIndepOn_finset_iff]
  constructor
  · intro h t hts ht
    rw [Finset.mem_powerset] at hts
    by_contra hne
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hsum : ∑ i ∈ s, (if i ∈ t then (1 : ZMod 2) else 0) • v i = 0 := by
      rw [← ht]
      simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    have := h _ hsum j (hts hj)
    simp [hj] at this
  · intro h f hf i hi
    have hsum : ∑ j ∈ s.filter (fun j => f j ≠ 0), v j = 0 := by
      rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases zmod2_cases (f j) with h0 | h1
      · simp [h0]
      · simp [h1]
    have ht := h _ (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hsum
    by_contra hfi
    have hmem : i ∈ s.filter (fun j => f j ≠ 0) := Finset.mem_filter.mpr ⟨hi, hfi⟩
    rw [ht] at hmem
    simp at hmem

/-! ## The matroid of a finite vector configuration -/

/-- Linear independence of a finite vector family satisfies the independence axioms. -/
noncomputable def vectorMatroid {α K V : Type} [Finite α] [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (v : α → V) : Matroid α := by
  classical
  letI := Fintype.ofFinite α
  exact (IndepMatroid.ofFinite (Set.toFinite (Set.univ : Set α))
    (fun S => LinearIndepOn K v S)
    (by exact linearIndependent_empty_type)
    (fun _ _ h hsub => h.mono hsub)
    (by
      intro I J hI hJ hcard
      have hex : ∃ e ∈ J, v e ∉ Submodule.span K (v '' I) := by
        by_contra hn
        push Not at hn
        have hle : Submodule.span K (v '' J) ≤ Submodule.span K (v '' I) :=
          Submodule.span_le.mpr (by rintro _ ⟨e, he, rfl⟩; exact hn e he)
        have hdim := Submodule.finrank_mono hle
        have hi := finrank_span_eq_card hI
        have hj := finrank_span_eq_card hJ
        have hrI : Set.range (fun i : I => v i) = v '' I := by ext; simp
        have hrJ : Set.range (fun i : J => v i) = v '' J := by ext; simp
        rw [hrI] at hi
        rw [hrJ] at hj
        rw [hi, hj] at hdim
        simp only [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hcard
        omega
      obtain ⟨e, heJ, he⟩ := hex
      refine ⟨e, heJ, ?_, hI.insert he⟩
      intro hei
      exact he (Submodule.subset_span ⟨e, hei, rfl⟩))
    (fun _ _ => Set.subset_univ _)).matroid

/-! ## The Fano matrix and its matroid -/

/-- The Fano matrix over `ZMod 2`: column `j` is the binary expansion of `j + 1`. -/
def R : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0, 1;
     0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 1, 1, 1, 1]

/-- The columns of `R`. -/
def col : Fin 7 → Fin 3 → ZMod 2 := fun e i => R i e

/-- The Fano matroid `M(R)`. -/
noncomputable def fano : Matroid (Fin 7) := vectorMatroid (K := ZMod 2) col

lemma fano_indep (I : Set (Fin 7)) : fano.Indep I ↔ LinearIndepOn (ZMod 2) col I := Iff.rfl

lemma fano_rep : IsRepresentation fano R := ⟨rfl, fun _ => Iff.rfl⟩

/-- The sets of columns with zero sum: the 16 words of the Hamming code. -/
def codewords : Finset (Finset (Fin 7)) :=
  {∅, {0,1,2}, {0,3,4}, {1,2,3,4}, {1,3,5}, {0,2,3,5}, {0,1,4,5}, {2,4,5}, {0,1,3,6}, {2,3,6},
   {1,4,6}, {0,2,4,6}, {0,5,6}, {1,2,5,6}, {3,4,5,6}, Finset.univ}

/-- The 14 circuits of the Fano matroid. -/
def circList : Finset (Finset (Fin 7)) :=
  {{0,1,2}, {0,3,4}, {1,2,3,4}, {1,3,5}, {0,2,3,5}, {0,1,4,5}, {2,4,5}, {0,1,3,6}, {2,3,6},
   {1,4,6}, {0,2,4,6}, {0,5,6}, {1,2,5,6}, {3,4,5,6}}

set_option maxRecDepth 100000 in
lemma zeroSum_iff : ∀ t : Finset (Fin 7), (∑ j ∈ t, col j = 0) ↔ t ∈ codewords := by decide +kernel

set_option maxRecDepth 100000 in
lemma circ_union_card : ∀ a ∈ circList, ∀ b ∈ circList, a ≠ b → 5 ≤ (a ∪ b).card := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma five_set_circuits : ∀ X : Finset (Fin 7), X.card = 5 →
    (circList.filter (· ⊆ X)).card ≤ 3 := by decide +kernel

set_option maxRecDepth 100000 in
lemma circ_minimal : ∀ c ∈ circList, ∀ t ∈ codewords, t ⊂ c → t = ∅ := by decide +kernel

set_option maxRecDepth 100000 in
lemma codeword_circ : ∀ c ∈ codewords, c ≠ ∅ → c ≠ Finset.univ → c ∈ circList := by decide +kernel

set_option maxRecDepth 100000 in
lemma circ_codeword : ∀ c ∈ circList, c ∈ codewords ∧ c ≠ ∅ := by decide +kernel

lemma indep_iff (s : Finset (Fin 7)) :
    fano.Indep (s : Set (Fin 7)) ↔ ∀ t ∈ s.powerset, t ∈ codewords → t = ∅ := by
  rw [fano_indep, linIndepOn_zmod2_iff]
  simp only [zeroSum_iff]

lemma not_indep_of_codeword {t : Finset (Fin 7)} (ht : t ∈ codewords) (hne : t ≠ ∅) :
    ¬ fano.Indep (t : Set (Fin 7)) := by
  rw [indep_iff]
  intro h
  exact hne (h t (Finset.mem_powerset_self t) ht)

lemma circuit_iff (C : Finset (Fin 7)) : fano.IsCircuit (C : Set (Fin 7)) ↔ C ∈ circList := by
  rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.dep_iff]
  constructor
  · rintro ⟨⟨hdep, -⟩, hmin⟩
    rw [indep_iff] at hdep
    push Not at hdep
    obtain ⟨t, htC, htw, htne⟩ := hdep
    rw [Finset.mem_powerset] at htC
    have htC' : t = C := by
      by_contra hne
      have hss : (t : Set (Fin 7)) ⊂ C := Finset.coe_ssubset.mpr (Finset.ssubset_iff_subset_ne.mpr
        ⟨htC, hne⟩)
      exact not_indep_of_codeword htw htne.ne_empty (hmin hss)
    subst htC'
    refine codeword_circ t htw htne.ne_empty ?_
    rintro rfl
    have hss : ((({0, 1, 2} : Finset (Fin 7)) : Set (Fin 7))) ⊂ (Finset.univ : Finset (Fin 7)) :=
      Finset.coe_ssubset.mpr (by decide +kernel)
    exact not_indep_of_codeword (by decide +kernel) (by decide +kernel) (hmin hss)
  · intro hC
    obtain ⟨hcw, hne⟩ := circ_codeword C hC
    refine ⟨⟨not_indep_of_codeword hcw hne, Set.subset_univ _⟩, ?_⟩
    intro I hI
    obtain ⟨u, rfl⟩ := (Set.toFinite I).exists_finset_coe
    have huC : u ⊂ C := Finset.coe_ssubset.mp hI
    rw [indep_iff]
    intro t htu htw
    exact circ_minimal C hC t htw
      (lt_of_le_of_lt (Finset.mem_powerset.mp htu) huC)

/-! ## Circuit vectors: the indicator vectors -/

/-- The indicator vector of a circuit. -/
def qv (C : Circuits fano) : Fin 7 → ZMod 2 := fun e => if e ∈ C.1 then 1 else 0

lemma mulVec_indicator (C : Finset (Fin 7)) :
    R.mulVec (fun e => if e ∈ C then (1 : ZMod 2) else 0) = ∑ j ∈ C, col j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_apply, col]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma qv_valid (C : Circuits fano) : IsCircuitVector R C.1 (qv C) := by
  have hC : C.1 ∈ circList := (circuit_iff C.1).mp C.2
  refine ⟨?_, fun e => ?_⟩
  · change R.mulVec (fun e => if e ∈ C.1 then (1 : ZMod 2) else 0) = 0
    rw [mulVec_indicator, zeroSum_iff]
    exact (circ_codeword _ hC).1
  · unfold qv
    split_ifs with h <;> simp [h]

/-! ## Ranks -/

lemma rank_le_three (S : Finset (Fin 7)) : rank fano S ≤ 3 := by
  classical
  unfold rank
  apply Finset.sup_le
  intro T hT
  have hTi : LinearIndepOn (ZMod 2) col (T : Set (Fin 7)) := (Finset.mem_filter.mp hT).2
  have h := hTi.fintype_card_le_finrank
  simpa [Module.finrank_fin_fun] using h

lemma le_rank {S T : Finset (Fin 7)} (hTS : T ⊆ S) (hT : fano.Indep (T : Set (Fin 7))) :
    T.card ≤ rank fano S := by
  classical
  unfold rank
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTS, hT⟩)

lemma rank_lt_of_circuit (C : Finset (Fin 7)) (hC : fano.IsCircuit (C : Set (Fin 7))) :
    rank fano C < C.card := by
  have hne : C.Nonempty := by
    obtain ⟨_, hne⟩ := circ_codeword C ((circuit_iff C).mp hC)
    exact Finset.nonempty_iff_ne_empty.mpr hne
  have hdep : ¬ fano.Indep (C : Set (Fin 7)) := hC.dep.not_indep
  classical
  unfold rank
  rw [Finset.sup_lt_iff (by simpa using hne.card_pos)]
  intro T hT
  obtain ⟨hTC, hTi⟩ := Finset.mem_filter.mp hT
  have hTC' : T ⊆ C := Finset.mem_powerset.mp hTC
  have hne' : T ≠ C := by rintro rfl; exact hdep hTi
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTC', hne'⟩)

/-! ## The invariant of the stages -/

/-- Every member of every stage has at least three elements, and a member with exactly three
elements has support of size at most 5. -/
def Good (A : Finset (Circuits fano)) : Prop :=
  3 ≤ A.card ∧ (A.card = 3 → (support A).card ≤ 5)

lemma good_initial (A : Finset (Circuits fano)) (h : A ∈ initial fano) : Good A := by
  have h' : nullity fano (support A) < A.card := h
  have hr := rank_le_three (support A)
  unfold nullity at h'
  refine ⟨?_, fun h3 => by omega⟩
  by_contra hlt
  push Not at hlt
  interval_cases hA : A.card
  · omega
  · obtain ⟨C, rfl⟩ := Finset.card_eq_one.mp hA
    have hs : support ({C} : Finset (Circuits fano)) = C.1 := by simp [support]
    rw [hs] at h'
    have := rank_lt_of_circuit C.1 C.2
    omega
  · obtain ⟨C, D, hCD, rfl⟩ := Finset.card_eq_two.mp hA
    have hs : support ({C, D} : Finset (Circuits fano)) = C.1 ∪ D.1 := by simp [support]
    rw [hs] at h' hr
    have h5 := circ_union_card C.1 ((circuit_iff C.1).mp C.2) D.1 ((circuit_iff D.1).mp D.2)
      (fun h => hCD (Subtype.ext h))
    omega

lemma subset_support {A : Finset (Circuits fano)} {C : Circuits fano} (h : C ∈ A) :
    C.1 ⊆ support A := Finset.subset_biUnion_of_mem (fun C : Circuits fano => C.1) h

/-- Two 3-sets of circuits sharing exactly two circuits cannot both have supports of size at
most 5: the two shared circuits already cover five points, so all four circuits would lie in
one 5-set, which contains at most three circuits. -/
lemma no_two_triples (A₁ A₂ : Finset (Circuits fano)) (h₁ : A₁.card = 3) (h₂ : A₂.card = 3)
    (hI : (A₁ ∩ A₂).card = 2) (hs₁ : (support A₁).card ≤ 5) (hs₂ : (support A₂).card ≤ 5) :
    False := by
  obtain ⟨a, b, hab, hIab⟩ := Finset.card_eq_two.mp hI
  have hd₁ : (A₁ \ A₂).card = 1 := by
    have := Finset.card_sdiff_add_card_inter A₁ A₂
    omega
  have hd₂ : (A₂ \ A₁).card = 1 := by
    have := Finset.card_sdiff_add_card_inter A₂ A₁
    rw [Finset.inter_comm] at this
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hd₁
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hd₂
  have hxA : x ∈ A₁ \ A₂ := by rw [hx]; exact Finset.mem_singleton_self x
  have hyA : y ∈ A₂ \ A₁ := by rw [hy]; exact Finset.mem_singleton_self y
  rw [Finset.mem_sdiff] at hxA hyA
  have haI : a ∈ A₁ ∩ A₂ := by rw [hIab]; simp
  have hbI : b ∈ A₁ ∩ A₂ := by rw [hIab]; simp
  rw [Finset.mem_inter] at haI hbI
  have mem := fun C : Circuits fano => (circuit_iff C.1).mp C.2
  have hne : ∀ {u v : Circuits fano}, u ≠ v → u.1 ≠ v.1 := fun h h' => h (Subtype.ext h')
  have hab' : a.1 ≠ b.1 := hne hab
  have hax : a.1 ≠ x.1 := hne (fun h => hxA.2 (h ▸ haI.2))
  have hbx : b.1 ≠ x.1 := hne (fun h => hxA.2 (h ▸ hbI.2))
  have hay : a.1 ≠ y.1 := hne (fun h => hyA.2 (h ▸ haI.1))
  have hby : b.1 ≠ y.1 := hne (fun h => hyA.2 (h ▸ hbI.1))
  have hxy : x.1 ≠ y.1 := hne (fun h => hyA.2 (h ▸ hxA.1))
  have hab5 := circ_union_card a.1 (mem a) b.1 (mem b) hab'
  -- `x` and `y` lie inside the 5-set `a ∪ b`.
  have inside : ∀ z ∈ A₁ ∪ A₂, (support A₁).card ≤ 5 → (support A₂).card ≤ 5 →
      z.1 ⊆ (if z ∈ A₁ then support A₁ else support A₂) → z.1 ⊆ a.1 ∪ b.1 ∧
        (a.1 ∪ b.1).card = 5 := by
    intro z hz h₁' h₂' hzs
    have hsub : a.1 ∪ b.1 ⊆ a.1 ∪ b.1 ∪ z.1 := Finset.subset_union_left
    have hle : (a.1 ∪ b.1 ∪ z.1).card ≤ 5 := by
      by_cases hz₁ : z ∈ A₁
      · rw [if_pos hz₁] at hzs
        exact le_trans (Finset.card_le_card (Finset.union_subset (Finset.union_subset
          (subset_support haI.1) (subset_support hbI.1)) hzs)) h₁'
      · rw [if_neg hz₁] at hzs
        exact le_trans (Finset.card_le_card (Finset.union_subset (Finset.union_subset
          (subset_support haI.2) (subset_support hbI.2)) hzs)) h₂'
    have hcard := Finset.card_le_card hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨?_, by omega⟩
    rw [heq]
    exact Finset.subset_union_right
  have hxs := inside x (Finset.mem_union_left _ hxA.1) hs₁ hs₂
    (by rw [if_pos hxA.1]; exact subset_support hxA.1)
  have hys := inside y (Finset.mem_union_right _ hyA.1) hs₁ hs₂
    (by rw [if_neg hyA.2]; exact subset_support hyA.1)
  have hfour : ({a.1, b.1, x.1, y.1} : Finset (Finset (Fin 7))) ⊆
      circList.filter (· ⊆ a.1 ∪ b.1) := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Finset.mem_filter]
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨mem a, Finset.subset_union_left⟩
    · exact ⟨mem b, Finset.subset_union_right⟩
    · exact ⟨mem x, hxs.1⟩
    · exact ⟨mem y, hys.1⟩
  have hcard4 : ({a.1, b.1, x.1, y.1} : Finset (Finset (Fin 7))).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab', hax, hay]),
      Finset.card_insert_of_notMem (by simp [hbx, hby]), Finset.card_pair hxy]
  have := Finset.card_le_card hfour
  have := five_set_circuits _ hxs.2
  omega

lemma good_epsilon (D : Set (Finset (Circuits fano))) (hD : ∀ A ∈ D, Good A) :
    ∀ W ∈ epsilon D, Good W := by
  rintro W (hW | ⟨A₁, h₁, A₂, h₂, hI, C, hC, rfl⟩)
  · exact hD W hW
  have h12 : ¬ A₁ ⊆ A₂ := fun h => hI (by rw [Finset.inter_eq_left.mpr h]; exact h₁)
  have h21 : ¬ A₂ ⊆ A₁ := fun h => hI (by rw [Finset.inter_eq_right.mpr h]; exact h₂)
  have hCu : C ∈ A₁ ∪ A₂ := Finset.mem_union_left _ (Finset.mem_inter.mp hC).1
  have hW := Finset.card_erase_add_one hCu
  have hlt₂ : A₂.card < (A₁ ∪ A₂).card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun h =>
      h12 (h ▸ Finset.subset_union_left)⟩)
  have hlt₁ : A₁.card < (A₁ ∪ A₂).card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h =>
      h21 (h ▸ Finset.subset_union_right)⟩)
  obtain ⟨g₁, g₁'⟩ := hD A₁ h₁
  obtain ⟨g₂, g₂'⟩ := hD A₂ h₂
  refine ⟨by omega, fun h3 => ?_⟩
  have hc₁ : A₁.card = 3 := by omega
  have hc₂ : A₂.card = 3 := by omega
  have hui := Finset.card_union_add_card_inter A₁ A₂
  exact (no_two_triples A₁ A₂ hc₁ hc₂ (by omega) (g₁' hc₁) (g₂' hc₂)).elim

lemma good_upClosure (D : Set (Finset (Circuits fano))) (hD : ∀ A ∈ D, Good A) :
    ∀ A ∈ upClosure D, Good A := by
  rintro A ⟨A', hA', hsub⟩
  obtain ⟨g, g'⟩ := hD A' hA'
  have hle := Finset.card_le_card hsub
  refine ⟨by omega, fun h3 => ?_⟩
  have heq : A' = A := Finset.eq_of_subset_of_card_le hsub (by omega)
  subst heq
  exact g' h3

lemma good_stage : ∀ i, ∀ A ∈ stage fano i, Good A
  | 0 => good_initial
  | i + 1 => good_upClosure _ (good_epsilon _ (good_stage i))

lemma not_mem_small (i : ℕ) (A : Finset (Circuits fano)) (h : A.card < 3) :
    A ∉ stage fano i := fun hA => by have := (good_stage i A hA).1; omega

lemma not_mem_triple (i : ℕ) (A : Finset (Circuits fano)) (h3 : A.card = 3)
    (hs : 5 < (support A).card) : A ∉ stage fano i := fun hA => by
  have := (good_stage i A hA).2 h3; omega

/-! ## The derivation -/

lemma stage_mono (i : ℕ) {A : Finset (Circuits fano)} (h : A ∈ stage fano i) :
    A ∈ stage fano (i + 1) := ⟨A, Or.inl h, Finset.Subset.refl A⟩

lemma stage_step (i : ℕ) {A₁ A₂ W : Finset (Circuits fano)} (C : Circuits fano)
    (h₁ : A₁ ∈ stage fano i) (h₂ : A₂ ∈ stage fano i) (hI : A₁ ∩ A₂ ∉ stage fano i)
    (hC : C ∈ A₁ ∩ A₂) (hW : (A₁ ∪ A₂).erase C = W) : W ∈ stage fano (i + 1) :=
  ⟨W, Or.inr ⟨A₁, h₁, A₂, h₂, hI, C, hC, hW.symm⟩, Finset.Subset.refl W⟩

lemma mem_initial (A : Finset (Circuits fano)) (S T : Finset (Fin 7)) (hS : support A = S)
    (hTS : T ⊆ S) (hT : ∀ t ∈ T.powerset, t ∈ codewords → t = ∅)
    (hlt : S.card < A.card + T.card) : A ∈ stage fano 0 := by
  have hr := le_rank hTS ((indep_iff T).mpr hT)
  have hTS' := Finset.card_le_card hTS
  show nullity fano (support A) < A.card
  unfold nullity
  rw [hS]
  omega

/-- A circuit, from its membership in `circList`. -/
def mk (C : Finset (Fin 7)) (h : C ∈ circList) : Circuits fano := ⟨C, (circuit_iff C).mpr h⟩

def c0 : Circuits fano := mk {0, 1, 2} (by decide +kernel)
def c2 : Circuits fano := mk {1, 2, 3, 4} (by decide +kernel)
def c3 : Circuits fano := mk {1, 3, 5} (by decide +kernel)
def c6 : Circuits fano := mk {2, 4, 5} (by decide +kernel)
def c7 : Circuits fano := mk {0, 1, 3, 6} (by decide +kernel)
def c10 : Circuits fano := mk {0, 2, 4, 6} (by decide +kernel)
def c11 : Circuits fano := mk {0, 5, 6} (by decide +kernel)

set_option maxRecDepth 100000 in
lemma B1 : ({c3, c7, c11} : Finset (Circuits fano)) ∈ stage fano 0 :=
  mem_initial _ {0, 1, 3, 5, 6} {0, 1, 3} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
lemma B2 : ({c6, c10, c11} : Finset (Circuits fano)) ∈ stage fano 0 :=
  mem_initial _ {0, 2, 4, 5, 6} {0, 2, 4} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
lemma B3 : ({c2, c3, c6} : Finset (Circuits fano)) ∈ stage fano 0 :=
  mem_initial _ {1, 2, 3, 4, 5} {1, 2, 3} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
lemma B4 : ({c0, c2, c7, c10} : Finset (Circuits fano)) ∈ stage fano 0 :=
  mem_initial _ {0, 1, 2, 3, 4, 6} {0, 1, 3} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
lemma W1 : ({c3, c6, c7, c10} : Finset (Circuits fano)) ∈ stage fano 1 :=
  stage_step 0 c11 B1 B2 (not_mem_small 0 _ (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma W2 : ({c2, c3, c7, c10} : Finset (Circuits fano)) ∈ stage fano 2 :=
  stage_step 1 c6 (stage_mono 0 B3) W1 (not_mem_small 1 _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- The counterexample set: `{c0, c2, c3, c7}` is dependent in `δM`. -/
def S : Finset (Circuits fano) := {c0, c2, c3, c7}

set_option maxRecDepth 100000 in
lemma S_stage : S ∈ stage fano 3 :=
  stage_step 2 c10 (stage_mono 1 (stage_mono 0 B4)) W2
    (not_mem_triple 2 _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

lemma S_derived : DerivedDependent fano S := ⟨3, S_stage⟩

set_option maxRecDepth 100000 in
lemma S_indicators : ∀ t ∈ S.powerset, ∑ C ∈ t, qv C = 0 → t = ∅ := by decide +kernel

/-- `S` is independent in `δ_OW(R)`. -/
lemma S_ow_independent : ¬ OWDependent qv S := by
  intro h
  apply h
  exact (linIndepOn_zmod2_iff qv S).mpr S_indicators

end OMA.X_arxiv_2206_06881

open OMA.S_arxiv_2206_06881 OMA.X_arxiv_2206_06881 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_06881.main) := by
  intro hmain
  exact S_ow_independent
    (hmain (ZMod 2) (Fin 7) fano 3 R fano_rep qv qv_valid S S_derived)
