import FormalConjectures.Wikipedia.HajosConjecture

/-!
# Catlin counterexamples to Hajós' conjecture

In the thirteen-v graph, a cut through the two neighbors of a bag obstructs
every proposed subdivision of the seven-v complete graph. Adding universal
vertices then gives the counterexamples for all larger chromatic numbers.
-/

open SimpleGraph HajosConjecture

namespace CP

variable {V : Type*}

def cn (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | some a, some b => G.Adj a b
    | none, none => False
    | _, _ => True
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact G.symm.symm _ _ h⟩
  loopless := ⟨by rintro (_ | a) <;> first | exact id | exact G.loopless.irrefl _⟩

private theorem sw {G : SimpleGraph V} {u v : Option V}
    (p : (cn G).Walk u v) (hp : none ∉ p.support) :
    ∀ a b, some a = u → some b = v → ∃ q : G.Walk a b, q.support.map some = p.support := by
  induction p with
  | nil =>
    rintro a b rfl h
    obtain rfl := Option.some.inj h
    exact ⟨.nil, rfl⟩
  | @cons u w v e p ih =>
    rintro a b rfl hb
    have ht : none ∉ p.support := fun h => hp (List.mem_cons_of_mem _ h)
    cases w with
    | none => exact (ht p.start_mem_support).elim
    | some c =>
      obtain ⟨q, hq⟩ := ih ht c b rfl hb
      exact ⟨q.cons e, congrArg (List.cons (some a)) hq⟩

private theorem im {X : Type*} {H : SimpleGraph X} {a b x : X}
    (p : H.Walk a b) (hx : x ∈ p.support) (ha : x ≠ a) (hb : x ≠ b) :
    x ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp_all
  | cons e q =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    have hq := hx.resolve_left ha
    rw [← q.dropLast_support_concat] at hq
    exact (List.mem_append.mp hq).resolve_right (by simpa only [List.mem_singleton] using hb)

-- Omit the apex if it is a b, or an endpoint of an ed using it internally.
private theorem ov {n : ℕ} {G : SimpleGraph V} {f : Fin (n + 1) → Option V}
    {P : ∀ a b, (completeGraph _).Adj a b → (cn G).Walk (f a) (f b)}
    (M : IsSubdivisionModel (completeGraph _) (cn G) f P) :
    ∃ d, (∀ a, a ≠ d → f a ≠ none) ∧ ∀ a b h, a ≠ d → b ≠ d →
      none ∉ (P a b h).support.tail.dropLast := by
  classical
  by_cases hf : ∃ a, f a = none
  · obtain ⟨d, hd⟩ := hf
    exact ⟨d, fun a ha h => ha (M.injective (h.trans hd.symm)),
      fun a b h _ _ hx => M.internal_avoid a b h none hx ⟨d, hd⟩⟩
  push Not at hf
  by_cases he : ∃ a b h, none ∈ (P a b h).support.tail.dropLast
  · obtain ⟨d, e, h, hm⟩ := he
    refine ⟨d, fun a _ => hf a, fun a b h' ha hb => ?_⟩
    apply M.internal_disjoint d e h a b h' _ none hm
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨e₁, _⟩ | ⟨e₂, _⟩
    · exact ha e₁.symm
    · exact hb e₂.symm
  · exact ⟨0, fun a _ => hf a, fun a b h _ _ hm => he ⟨a, b, h, hm⟩⟩

theorem uc {n : ℕ} {G : SimpleGraph V} :
    ContainsSubdivision (completeGraph (Fin (n + 1))) (cn G) →
    ContainsSubdivision (completeGraph (Fin n)) G := by
  classical
  rintro ⟨f, P, M⟩
  obtain ⟨d, hf, hP⟩ := ov M
  let j := d.succAbove
  have hj : Function.Injective j := Fin.succAbove_right_injective
  have hn (a) : j a ≠ d := Fin.succAbove_ne _ _
  have hs (a) : ∃ v, some v = f (j a) := by
    cases e : f (j a) with
    | none => exact (hf _ (hn a) e).elim
    | some v => exact ⟨v, rfl⟩
  choose g hg using hs
  let ed {a b : Fin n} (h : (completeGraph _).Adj a b) :
      (completeGraph _).Adj (j a) (j b) := fun he => h (hj he)
  have hq (a b) (h : (completeGraph _).Adj a b) :
      ∃ q : G.Walk (g a) (g b), q.support.map some = (P (j a) (j b) (ed h)).support := by
    apply sw _ _ _ _ (hg a) (hg b)
    intro hx
    apply hP _ _ _ (hn a) (hn b)
    exact im _ hx (hf _ (hn a)).symm (hf _ (hn b)).symm
  choose Q hQ using hq
  have mem (a b) (h : (completeGraph _).Adj a b) (x : V)
      (hx : x ∈ (Q a b h).support.tail.dropLast) :
      some x ∈ (P (j a) (j b) (ed h)).support.tail.dropLast := by
    rw [← hQ a b h]
    simpa only [List.map_tail, List.map_dropLast] using List.mem_map_of_mem (f := some) hx
  refine ⟨g, Q, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a b eq
    exact hj (M.injective ((hg a).symm.trans ((congrArg some eq).trans (hg b))))
  · intro a b h
    have hp := (M.isPath (j a) (j b) (ed h)).support_nodup
    rw [← hQ a b h] at hp
    exact (Walk.isPath_def _).mpr (List.Nodup.of_map _ hp)
  · rintro a b h x hx ⟨c, rfl⟩
    exact M.internal_avoid _ _ _ _ (mem _ _ _ _ hx) ⟨j c, (hg c).symm⟩
  · intro a b h c e h' hne x hx hx'
    apply M.internal_disjoint _ _ _ _ _ _ _ _ (mem _ _ h x hx) (mem _ _ h' x hx')
    simpa [Sym2.eq_iff, hj.eq_iff] using hne

theorem bc (G : SimpleGraph (Fin 13))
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

theorem cc {V : Type*} {G : SimpleGraph V} (H : SimpleGraph (Option V))
    (ha : ∀ x : V, H.Adj (some x) none)
    (he : ∀ {x y}, G.Adj x y → H.Adj (some x) (some y))
    {n : ℕ} (hn : (n : ℕ∞) ≤ G.chromaticNumber) :
    ((n + 1 : ℕ) : ℕ∞) ≤ H.chromaticNumber := by
  apply le_chromaticNumber_iff_coloring.mpr
  intro m C
  cases m with
  | zero => exact Fin.elim0 (C none)
  | succ m =>
    let e := (finSuccAboveEquiv (C none)).symm
    have hcolor := Coloring.mk (G := G)
      (fun x => e ⟨C (some x), C.valid (ha x)⟩)
      (fun {x y} h heq => C.valid (he h) (congrArg Subtype.val (e.injective heq)))
    exact Nat.succ_le_succ (le_chromaticNumber_iff_coloring.mp hn m hcolor)

-- Choose one internal cut v per ed. Internal disjointness makes the choice injective.
private theorem cb {n : ℕ} {V : Type*}
    {G : SimpleGraph V} {f : Fin n → V}
    {P : ∀ a b, (completeGraph (Fin n)).Adj a b → G.Walk (f a) (f b)}
    (M : IsSubdivisionModel (completeGraph (Fin n)) G f P)
    (E : Finset (V × V)) (C : Finset V)
    (b : ∀ e ∈ E, e.1 ∈ Set.range f ∧ e.2 ∈ Set.range f)
    (norev : ∀ e ∈ E, (e.2,e.1) ∉ E)
    (hit : ∀ a b (h : (completeGraph (Fin n)).Adj a b), (f a, f b) ∈ E →
      ∃ x ∈ C, x ∈ (P a b h).support.tail.dropLast) : E.card ≤ C.card := by
  classical
  choose a ha using fun e : E => (b e e.property).1
  choose b hb using fun e : E => (b e e.property).2
  have ed (e : E) : (completeGraph (Fin n)).Adj (a e) (b e) := by
    intro eq
    have h := (ha e).symm.trans ((congrArg f eq).trans (hb e))
    apply norev e e.property
    simpa only [← h] using (show (e.val.1, e.val.2) ∈ E from e.property)
  have endpoints (e : E) : (f (a e), f (b e)) ∈ E := by
    rw [ha e, hb e]
    exact e.property
  choose x hx hx' using fun e : E => hit _ _ (ed e) (endpoints e)
  apply Finset.card_le_card_of_injective (f := fun e : E => (⟨x e, hx e⟩ : C))
  intro u v eq
  have huv : s(a u, b u) = s(a v, b v) := by
    by_contra h
    have hxuv := M.internal_disjoint _ _ (ed u) _ _ (ed v) h _ (hx' u)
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

private def n (i j : Fin 5) : Bool := decide (i + 1 = j ∨ j + 1 = i)

def bg : SimpleGraph (Fin 13) where
  Adj u v := u ≠ v ∧ (bag u = bag v ∨ n (bag u) (bag v))
  symm := ⟨by
    rintro u v ⟨huv, h | h⟩
    · exact ⟨huv.symm, Or.inl h.symm⟩
    · exact ⟨huv.symm, Or.inr (by simpa [n, or_comm] using h)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem bt : ∀ a b c : Fin 13, a ≠ b → a ≠ c → b ≠ c →
    bg.Adj a b ∨ bg.Adj a c ∨ bg.Adj b c := by
  unfold bg
  decide +kernel

private def ls (B : Finset (Fin 13)) (i : Fin 5) := B.filter (fun v => bag v = i)

private def rs (B : Finset (Fin 13)) (i : Fin 5) :=
  B.filter (fun v => bag v ≠ i ∧ n i (bag v) = false)

private def bd (B : Finset (Fin 13)) (i : Fin 5) :=
  (Finset.univ \ B).filter (fun v => n i (bag v) = true)

-- Any walk from a bag to a non-neighboring bag must enter a neighboring bag.
private theorem we {a b : Fin 13} (p : bg.Walk a b) (i : Fin 5)
    (ha : bag a = i) (hb : bag b ≠ i) :
    ∃ x ∈ p.support, n i (bag x) = true := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a v b h p ih =>
    by_cases hv : bag v = i
    · obtain ⟨x, hx, hn⟩ := ih hv hb
      exact ⟨x, List.mem_cons_of_mem _ hx, hn⟩
    · refine ⟨v, List.mem_cons_of_mem _ p.start_mem_support, ?_⟩
      exact ha ▸ (h.2.resolve_left (fun he => hv (he.symm.trans ha)))

-- Check the five possible cuts for every placement of the seven b vertices.
set_option maxRecDepth 60000 in
set_option maxHeartbeats 3000000 in
private theorem ce : ∀ B ∈ (Finset.univ : Finset (Fin 13)).powersetCard 7,
    ∃ i : Fin 5, (bd B i).card < (ls B i).card * (rs B i).card := by
  refine @of_decide_eq_true _ Finset.decidableDforallFinset ?_
  decide +kernel

private theorem bn : ¬ ContainsSubdivision (completeGraph (Fin 7)) bg := by
  classical
  rintro ⟨f, P, M⟩
  let B := Finset.univ.image f
  have hcard : B.card = 7 := by simp [B, Finset.card_image_of_injective _ M.injective]
  have hB (x) : x ∈ B ↔ x ∈ Set.range f := by simp [B, Set.mem_range]
  obtain ⟨i, hi⟩ := ce B (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)
  let E := (ls B i) ×ˢ (rs B i)
  have bound := cb M E (bd B i) (by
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
      obtain ⟨x,hx,hn⟩ := we (P a b h) i ha hb
      have hself : ∀ j : Fin 5, n j j = false := by decide
      have hint := im (P a b h) hx (by
        rintro rfl
        simp [ha, hself] at hn) (by rintro rfl; simp [hfar] at hn)
      have hfree := M.internal_avoid _ _ _ _ hint
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hmem => hfree ((hB x).mp hmem)⟩, hn⟩, hint⟩)
  exact (Nat.not_lt_of_ge (by simpa [E] using bound)) hi

end CP

open CP

theorem OMA.solution : type_of% @HajosConjecture.hajos_conjecture.variants.catlin := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨Fin 13, inferInstance, bg, bc _ bt, bn⟩
  | succ n hn ih =>
    obtain ⟨V, _, G, hc, hs⟩ := ih
    exact ⟨Option V, inferInstance, cn G, cc _ (fun _ => trivial) (fun h => h) hc,
      fun h => hs (uc h)⟩
