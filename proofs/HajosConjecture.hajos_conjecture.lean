import FormalConjectures.Wikipedia.HajosConjecture

/-!
# Disproof of Hajós' conjecture via Catlin's 13-vertex graph

The 13-vertex blow-up of the 5-cycle has chromatic number at least 7, while a cut
through the two neighboring bags obstructs every proposed subdivision of K_7.
-/

open SimpleGraph HajosConjecture

namespace CatlinBaseProof

private theorem internal_of_mem {X : Type*} {H : SimpleGraph X} {a b x : X}
    (p : H.Walk a b) (hx : x ∈ p.support) (ha : x ≠ a) (hb : x ≠ b) :
    x ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp_all
  | cons e q =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    have hq := hx.resolve_left ha
    rw [← q.dropLast_support_concat] at hq
    exact (List.mem_append.mp hq).resolve_right (by simpa only [List.mem_singleton] using hb)

theorem baseColorBound (G : SimpleGraph (Fin 13))
    (ht : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) :
    (7 : ℕ∞) ≤ G.chromaticNumber := by
  apply le_chromaticNumber_iff_coloring.mpr
  intro m C
  by_contra! hm
  have hsize : Fintype.card (Fin m) * 2 < Fintype.card (Fin 13) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun v => C v) hsize
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  rcases ht a b c hab hac hbc with h | h | h
  · exact C.valid h (ha.trans hb.symm)
  · exact C.valid h (ha.trans hc.symm)
  · exact C.valid h (hb.trans hc.symm)

-- Choose one internal cut vertex per edge. Internal disjointness makes the choice injective.
private theorem cut_bound {n : ℕ} {V : Type*}
    {G : SimpleGraph V} {f : Fin n → V}
    {P : ∀ a b, (completeGraph (Fin n)).Adj a b → G.Walk (f a) (f b)}
    (M : IsSubdivisionModel (completeGraph (Fin n)) G f P)
    (E : Finset (V × V)) (C : Finset V)
    (branch : ∀ e ∈ E, e.1 ∈ Set.range f ∧ e.2 ∈ Set.range f)
    (norev : ∀ e ∈ E, (e.2,e.1) ∉ E)
    (hit : ∀ a b (h : (completeGraph (Fin n)).Adj a b), (f a, f b) ∈ E →
      ∃ x ∈ C, x ∈ (P a b h).support.tail.dropLast) : E.card ≤ C.card := by
  classical
  choose a ha using fun e : E => (branch e e.property).1
  choose b hb using fun e : E => (branch e e.property).2
  have edge (e : E) : (completeGraph (Fin n)).Adj (a e) (b e) := by
    intro eq
    have h := (ha e).symm.trans ((congrArg f eq).trans (hb e))
    apply norev e e.property
    simpa only [← h] using (show (e.val.1, e.val.2) ∈ E from e.property)
  have endpoints (e : E) : (f (a e), f (b e)) ∈ E := by
    rw [ha e, hb e]
    exact e.property
  choose x hx hx' using fun e : E => hit _ _ (edge e) (endpoints e)
  apply Finset.card_le_card_of_injective (f := fun e : E => (⟨x e, hx e⟩ : C))
  intro u v eq
  have huv : s(a u, b u) = s(a v, b v) := by
    by_contra h
    have hxuv := M.internal_disjoint _ _ (edge u) _ _ (edge v) h _ (hx' u)
    have hxu : x u = x v := congrArg Subtype.val eq
    exact hxuv (hxu.symm ▸ hx' v)
  apply Subtype.ext
  rcases Sym2.eq_iff.mp huv with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Prod.ext ((ha u).symm.trans ((congrArg f h₁).trans (ha v)))
      ((hb u).symm.trans ((congrArg f h₂).trans (hb v)))
  · have h₃ := (ha u).symm.trans ((congrArg f h₁).trans (hb v))
    have h₄ := (hb u).symm.trans ((congrArg f h₂).trans (ha v))
    apply (norev u u.property _).elim
    simpa only [h₃, h₄] using (show (v.val.1, v.val.2) ∈ E from v.property)

private def bag (v : Fin 13) : Fin 5 :=
  if v < 3 then 0 else if v < 6 then 1 else if v < 8 then 2 else if v < 11 then 3 else 4

private def near (i j : Fin 5) : Bool := decide (i + 1 = j ∨ j + 1 = i)

def baseGraph : SimpleGraph (Fin 13) where
  Adj u v := u ≠ v ∧ (bag u = bag v ∨ near (bag u) (bag v))
  symm := ⟨by
    rintro u v ⟨huv, h | h⟩
    · exact ⟨huv.symm, Or.inl h.symm⟩
    · exact ⟨huv.symm, Or.inr (by simpa [near, or_comm] using h)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem baseTriple : ∀ a b c : Fin 13, a ≠ b → a ≠ c → b ≠ c →
    baseGraph.Adj a b ∨ baseGraph.Adj a c ∨ baseGraph.Adj b c := by
  unfold baseGraph
  decide +kernel

private def leftSide (B : Finset (Fin 13)) (i : Fin 5) := B.filter (fun v => bag v = i)

private def rightSide (B : Finset (Fin 13)) (i : Fin 5) :=
  B.filter (fun v => bag v ≠ i ∧ near i (bag v) = false)

private def boundary (B : Finset (Fin 13)) (i : Fin 5) :=
  (Finset.univ \ B).filter (fun v => near i (bag v) = true)

-- Any walk from a bag to a non-neighboring bag must enter a neighboring bag.
private theorem walk_exit {a b : Fin 13} (p : baseGraph.Walk a b) (i : Fin 5)
    (ha : bag a = i) (hb : bag b ≠ i) :
    ∃ x ∈ p.support, near i (bag x) = true := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a v b h p ih =>
    by_cases hv : bag v = i
    · obtain ⟨x, hx, hn⟩ := ih hv hb
      exact ⟨x, List.mem_cons_of_mem _ hx, hn⟩
    · refine ⟨v, List.mem_cons_of_mem _ p.start_mem_support, ?_⟩
      exact ha ▸ (h.2.resolve_left (fun he => hv (he.symm.trans ha)))

-- Check the five possible cuts for every placement of the seven branch vertices.
set_option maxRecDepth 60000 in
set_option maxHeartbeats 3000000 in
private theorem cut_exists : ∀ B ∈ (Finset.univ : Finset (Fin 13)).powersetCard 7,
    ∃ i : Fin 5, (boundary B i).card < (leftSide B i).card * (rightSide B i).card := by
  refine @of_decide_eq_true _ Finset.decidableDforallFinset ?_
  decide +kernel

private theorem base_no_subdivision : ¬ ContainsSubdivision (completeGraph (Fin 7)) baseGraph := by
  classical
  rintro ⟨f, P, M⟩
  let B := Finset.univ.image f
  have hcard : B.card = 7 := by simp [B, Finset.card_image_of_injective _ M.injective]
  have hB (x) : x ∈ B ↔ x ∈ Set.range f := by simp [B, Set.mem_range]
  obtain ⟨i, hi⟩ := cut_exists B (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)
  let E := (leftSide B i) ×ˢ (rightSide B i)
  have bound := cut_bound M E (boundary B i) (by
    rintro ⟨a,b⟩ he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp he
    exact ⟨(hB a).mp (Finset.mem_filter.mp ha).1, (hB b).mp (Finset.mem_filter.mp hb).1⟩)
    (by
      rintro ⟨a,b⟩ he hr
      have ha := (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hr).2).2.1 ha)
    (by
      intro a b h he
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp he
      have ha := (Finset.mem_filter.mp hl).2
      obtain ⟨hb,hfar⟩ := (Finset.mem_filter.mp hr).2
      obtain ⟨x,hx,hn⟩ := walk_exit (P a b h) i ha hb
      have hself : ∀ j : Fin 5, near j j = false := by decide
      have hint := internal_of_mem (P a b h) hx (by
        rintro rfl
        simp [ha, hself] at hn) (by rintro rfl; simp [hfar] at hn)
      have hfree := M.internal_avoid _ _ _ _ hint
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hmem => hfree ((hB x).mp hmem)⟩, hn⟩, hint⟩)
  exact (Nat.not_lt_of_ge (by simpa [E] using bound)) hi


end CatlinBaseProof

open CatlinBaseProof

theorem OMA.solution : type_of% @HajosConjecture.hajos_conjecture := by
  intro h
  exact base_no_subdivision (h baseGraph 7 (baseColorBound _ baseTriple))
