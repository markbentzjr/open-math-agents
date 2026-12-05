import FormalConjectures.Wikipedia.PetersenColoringConjecture

open SimpleGraph Finset PetersenColoringConjecture

def L : Sym2 PetersenVertex → Fin 5 :=
  Sym2.lift ⟨fun x y => ((List.finRange 5).find? (fun i => decide (i ∉ x.1 ∧ i ∉ y.1))).getD 0,
    fun _ _ => by simp only [and_comm]⟩

def E (x : PetersenVertex) (i : Fin 5) : Sym2 PetersenVertex :=
  let s := (insert i x.1)ᶜ; s(x, if h : s.card = 2 then ⟨s, h⟩ else x)

lemma a1 : ∀ x : PetersenVertex, ∀ e ∈ petersenGraph.incidenceFinset x, E x (L e) = e := by
  decide +kernel

lemma a2 : ∀ x : PetersenVertex, ∀ i ∈ x.1ᶜ, L (E x i) = i := by decide +kernel

lemma a3 : ∀ x : PetersenVertex, (petersenGraph.incidenceFinset x).image L = x.1ᶜ := by
  decide +kernel

lemma a4 : ∀ x : PetersenVertex, x.1ᶜ.image (E x) = petersenGraph.incidenceFinset x := by
  decide +kernel

lemma a5 : ∀ x y : PetersenVertex, ∀ e ∈ petersenGraph.incidenceFinset x,
    e ∈ petersenGraph.incidenceFinset y → (x.1ᶜ ∪ y.1ᶜ).card = 3 ∨ (x.1ᶜ ∪ y.1ᶜ).card = 5 := by
  decide +kernel

lemma a6 : ∀ x y : PetersenVertex, ∀ i ∈ x.1ᶜ, i ∈ y.1ᶜ →
    ((x.1ᶜ ∪ y.1ᶜ).card = 3 ∨ (x.1ᶜ ∪ y.1ᶜ).card = 5) → E x i = E y i := by
  decide +kernel

theorem OMA.solution :
    type_of% @PetersenColoringConjecture.petersen_coloring_conjecture.variants.normal_five_edge_coloring := by
  intro V _ _ G _ U
  classical
  have I (u : V) (e : Sym2 V) : e ∈ G.incidenceFinset u ↔ e ∈ G.edgeFinset ∧ u ∈ e := by
    rw [incidenceFinset_eq_filter]; exact mem_filter
  have J (u v : V) : (G.edgeFinset.filter fun f => ∃ w, w ∈ s(u, v) ∧ w ∈ f) =
      G.incidenceFinset u ∪ G.incidenceFinset v := by
    ext f; simp only [mem_filter, Sym2.mem_iff, mem_union, I]; grind
  constructor
  · rintro ⟨φ, T⟩
    choose w W using T
    have K (v : V) : (G.incidenceFinset v).image (L ∘ φ) = (w v).1ᶜ := by
      rw [← image_image, (W v).1, a3]
    have M (v : V) (e : Sym2 V) (he : e ∈ G.incidenceFinset v) :=
      (W v).1 ▸ mem_image_of_mem φ he
    refine ⟨L ∘ φ, ?_, ?_⟩
    · rintro e he f hf hne ⟨v, hve, hvf⟩ hef
      have he' := (I v e).2 ⟨he, hve⟩; have hf' := (I v f).2 ⟨hf, hvf⟩
      exact hne ((W v).2 he' hf' ((a1 _ _ (M v e he')).symm.trans
        ((congrArg (E (w v)) hef).trans (a1 _ _ (M v f hf')))))
    · intro e; induction e using Sym2.inductionOn with
      | _ u v =>
        intro he; rw [J, image_union, K, K]
        exact a5 _ _ _ (M u _ ((I ..).2 ⟨he, Sym2.mem_mk_left ..⟩))
          (M v _ ((I ..).2 ⟨he, Sym2.mem_mk_right ..⟩))
  · rintro ⟨c, S, R⟩
    have P (v : V) : Set.InjOn c (G.incidenceFinset v : Set (Sym2 V)) :=
      fun e he f hf h => by_contra fun hne =>
        S e ((I v e).1 he).1 f ((I v f).1 hf).1 hne
          ⟨v, ((I v e).1 he).2, ((I v f).1 hf).2⟩ h
    let A (v : V) := (G.incidenceFinset v).image c
    have Q (v : V) : (A v).card = 3 := by
      rw [card_image_of_injOn (P v), card_incidenceFinset_eq_degree, U]
    let w (v : V) : PetersenVertex := ⟨(A v)ᶜ, by simp [card_compl, Q]⟩
    have W (v : V) : (w v).1ᶜ = A v := compl_compl _
    let φ (e : Sym2 V) := E (w e.out.1) (c e)
    have T (v : V) (e : Sym2 V) (he : e ∈ G.incidenceFinset v) : φ e = E (w v) (c e) := by
      let u := e.out.1; have hu : u ∈ e := Sym2.out_fst_mem e
      obtain ⟨heG, hv⟩ := (I v e).1 he
      by_cases huv : u = v
      · simp [φ, u, huv]
      refine a6 _ _ _ (W u ▸ mem_image_of_mem c ((I u e).2 ⟨heG, hu⟩))
        (W v ▸ mem_image_of_mem c he) ?_
      rw [W, W]; have H := R e heG
      rwa [(Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩, J, image_union] at H
    refine ⟨φ, fun v => ⟨w v, ?_, fun e he f hf h => P v he hf ?_⟩⟩
    · calc _ = (G.incidenceFinset v).image (E (w v) ∘ c) := image_congr (T v)
        _ = (A v).image (E (w v)) := (image_image ..).symm
        _ = _ := W v ▸ a4 (w v)
    · rw [T v e he, T v f hf] at h
      exact (a2 _ _ (W v ▸ mem_image_of_mem c he)).symm.trans
        ((congrArg L h).trans (a2 _ _ (W v ▸ mem_image_of_mem c hf)))
