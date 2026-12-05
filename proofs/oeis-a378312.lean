import OMAStatements.S_oeis_a378312

/-!
# Proof of OEIS A378312: Cyclic edge cuts of the n-Moebius ladder vs the n-prism graph

For n >= 3, we prove `cyclicCutCount (moebius n) = cyclicCutCount (prism n) - 1`:
1. Represent `moebius n` on `ZMod n × Fin 2` as `twistedPrism n (n - 1)`, which agrees with
   `prism n` on all rungs and all gaps except gap `n - 1`, where the two rail edges cross.
2. Any proper subset of a cycle `ZMod m` (`m >= 3`) induces an acyclic graph, because cutting the
   cycle at an omitted vertex embeds the induced graph into a path, yielding fewer edges than
   vertices. Consequently, every cyclic cut of `moebius n` and every cyclic cut of `prism n`
   other than the two full rails `{p | p.2 = 0}` and `{p | p.2 = 1}` has an empty rung
   `(k, 0) ∉ S ∧ (k, 1) ∉ S`.
3. Whenever rung `k` is empty for `S`, twisting gap `k` leaves `induce S` unchanged, preserves
   connectedness of `induce Sᶜ` (via the rung edge `(k, 0) ~ (k, 1)`), and preserves the edge
   count of `induce Sᶜ` (via an involution on gap-`k` edges), hence preserves cyclicity by
   `SimpleGraph.isTree_iff_connected_and_card`.
4. Flipping the second coordinate on all rungs strictly after the first empty rung `k(S)` gives
   an involutive isomorphism from `twistedPrism n k(S)` to `twistedPrism n (n - 1)` that fixes
   the set of empty rungs and hence fixes `k(S)`. This yields an explicit bijection between
   non-rail cyclic cuts of `prism n` and cyclic cuts of `moebius n`, giving
   `#cyclicCuts (prism n) = #cyclicCuts (moebius n) + 2`.
-/

namespace OMA.A378312

open OMA.S_oeis_a378312

/-- Ordered cyclic cuts of a simple graph. -/
private def cyclicCuts {V : Type*} (G : SimpleGraph V) : Set (Set V) :=
  {S : Set V | (G.induce S).Connected ∧ (G.induce Sᶜ).Connected ∧
    ¬ (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).IsAcyclic}

/-- Flip a bit in `Fin 2`. -/
private def flipBit (b : Fin 2) : Fin 2 := ⟨1 - b.val, by omega⟩

private lemma flipBit_flipBit (b : Fin 2) : flipBit (flipBit b) = b := by
  fin_cases b <;> rfl

private lemma flipBit_ne (b : Fin 2) : flipBit b ≠ b := by
  fin_cases b <;> decide

private lemma flipBit_eq_iff (a b : Fin 2) : flipBit a = flipBit b ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma flipBit_ne_iff (a b : Fin 2) : flipBit a ≠ b ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma eq_flipBit_iff (a b : Fin 2) : a = flipBit b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod_one_ne_zero {m : ℕ} (hm : 3 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have : Fact (1 < m) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one, ZMod.val_zero] at hv
  omega

private lemma zmod_two_ne_zero {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  have h2 : (2 : ZMod m).val = 2 := by
    rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  rw [h2, ZMod.val_zero] at hv
  omega

private lemma zmod_add_one_ne_self {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) : x + 1 ≠ x := by
  intro h
  have : (1 : ZMod m) = 0 := by linear_combination h
  exact zmod_one_ne_zero hm this

private lemma zmod_not_both_succ {m : ℕ} (hm : 3 ≤ m) (x y : ZMod m) :
    ¬ (y = x + 1 ∧ x = y + 1) := by
  rintro ⟨h1, h2⟩
  have : (2 : ZMod m) = 0 := by linear_combination -h1 - h2
  exact zmod_two_ne_zero hm this

private lemma zmod_val_add_one {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) :
    (x + 1).val = if x.val + 1 < m then x.val + 1 else 0 := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hx : x.val < m := ZMod.val_lt x
  rw [ZMod.val_add, ZMod.val_one]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : x.val + 1 = m := by omega
    rw [this, Nat.mod_self]

/-! ### General graph helpers -/

private lemma connected_and_not_isAcyclic_of_same_card {W : Type*} [Finite W]
    {G₁ G₂ : SimpleGraph W}
    (hconn : G₁.Connected ↔ G₂.Connected)
    (heq : Nat.card G₁.edgeSet = Nat.card G₂.edgeSet) :
    (G₁.Connected ∧ ¬ G₁.IsAcyclic) ↔ (G₂.Connected ∧ ¬ G₂.IsAcyclic) := by
  have h1 : G₁.Connected → (G₁.IsAcyclic ↔ Nat.card G₁.edgeSet + 1 = Nat.card W) := by
    intro hc
    have ht := SimpleGraph.isTree_iff_connected_and_card (G := G₁)
    exact ⟨fun ha => (ht.mp ⟨hc, ha⟩).2, fun hcard => (ht.mpr ⟨hc, hcard⟩).isAcyclic⟩
  have h2 : G₂.Connected → (G₂.IsAcyclic ↔ Nat.card G₂.edgeSet + 1 = Nat.card W) := by
    intro hc
    have ht := SimpleGraph.isTree_iff_connected_and_card (G := G₂)
    exact ⟨fun ha => (ht.mp ⟨hc, ha⟩).2, fun hcard => (ht.mpr ⟨hc, hcard⟩).isAcyclic⟩
  constructor
  · rintro ⟨hc1, ha1⟩
    have hc2 : G₂.Connected := hconn.mp hc1
    refine ⟨hc2, ?_⟩
    rw [h2 hc2, ← heq, ← h1 hc1]
    exact ha1
  · rintro ⟨hc2, ha2⟩
    have hc1 : G₁.Connected := hconn.mpr hc2
    refine ⟨hc1, ?_⟩
    rw [h1 hc1, heq, ← h2 hc2]
    exact ha2

private lemma iso_connected_and_not_isAcyclic {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    (G.Connected ∧ ¬ G.IsAcyclic) ↔ (H.Connected ∧ ¬ H.IsAcyclic) := by
  have hV : Nat.card V = Nat.card W := Nat.card_congr φ.toEquiv
  have hE : Nat.card G.edgeSet = Nat.card H.edgeSet := Nat.card_congr φ.mapEdgeSet
  have hconn : G.Connected ↔ H.Connected := φ.connected_iff
  have h1 : G.Connected → (G.IsAcyclic ↔ Nat.card G.edgeSet + 1 = Nat.card V) := by
    intro hc
    have ht := SimpleGraph.isTree_iff_connected_and_card (G := G)
    exact ⟨fun ha => (ht.mp ⟨hc, ha⟩).2, fun h => (ht.mpr ⟨hc, h⟩).isAcyclic⟩
  have h2 : H.Connected → (H.IsAcyclic ↔ Nat.card H.edgeSet + 1 = Nat.card W) := by
    intro hc
    have ht := SimpleGraph.isTree_iff_connected_and_card (G := H)
    exact ⟨fun ha => (ht.mp ⟨hc, ha⟩).2, fun h => (ht.mpr ⟨hc, h⟩).isAcyclic⟩
  constructor
  · rintro ⟨hc1, ha1⟩
    have hc2 := hconn.mp hc1
    refine ⟨hc2, ?_⟩
    rw [h2 hc2, ← hE, ← hV, ← h1 hc1]
    exact ha1
  · rintro ⟨hc2, ha2⟩
    have hc1 := hconn.mpr hc2
    refine ⟨hc1, ?_⟩
    rw [h1 hc1, hE, hV, ← h2 hc2]
    exact ha2

private lemma mem_cyclicCuts_image_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (S : Set V) :
    φ '' S ∈ cyclicCuts H ↔ S ∈ cyclicCuts G := by
  have hbijS : Set.BijOn φ S (φ '' S) := φ.injective.injOn.bijOn_image
  have hcompl : (φ '' S)ᶜ = φ '' Sᶜ := (Set.image_compl_eq φ.bijective).symm
  have hbijSc : Set.BijOn φ Sᶜ (φ '' S)ᶜ := by
    rw [hcompl]
    exact φ.injective.injOn.bijOn_image
  have hS := iso_connected_and_not_isAcyclic (φ.induce hbijS)
  have hSc := iso_connected_and_not_isAcyclic (φ.induce hbijSc)
  change ((H.induce (φ '' S)).Connected ∧ (H.induce (φ '' S)ᶜ).Connected ∧
      ¬ (H.induce (φ '' S)).IsAcyclic ∧ ¬ (H.induce (φ '' S)ᶜ).IsAcyclic) ↔
    ((G.induce S).Connected ∧ (G.induce Sᶜ).Connected ∧
      ¬ (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).IsAcyclic)
  tauto

private lemma ncard_cyclicCuts_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    (cyclicCuts G).ncard = (cyclicCuts H).ncard := by
  have hImg : (fun S : Set V => φ '' S) '' cyclicCuts G = cyclicCuts H := by
    ext T
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact (mem_cyclicCuts_image_iso φ S).mpr hS
    · intro hT
      refine ⟨φ.symm '' T, ?_, ?_⟩
      · have h1 := (mem_cyclicCuts_image_iso φ (φ.symm '' T)).mp
        have heq : φ '' (φ.symm '' T) = T := by
          ext w
          simp
        rw [heq] at h1
        exact h1 hT
      · ext w; simp
  rw [← hImg]
  refine (Set.ncard_image_of_injective (cyclicCuts G) ?_).symm
  intro S₁ S₂ h
  ext v
  have hv := Set.ext_iff.mp h (φ v)
  simpa [φ.injective.eq_iff] using hv

private lemma connected_iff_of_adj_reachable {W : Type*} {G₁ G₂ : SimpleGraph W}
    (h12 : ∀ u v, G₁.Adj u v → G₂.Reachable u v)
    (h21 : ∀ u v, G₂.Adj u v → G₁.Reachable u v) :
    G₁.Connected ↔ G₂.Connected := by
  have hreach : ∀ {A B : SimpleGraph W}, (∀ u v, A.Adj u v → B.Reachable u v) →
      ∀ u v, A.Reachable u v → B.Reachable u v := by
    intro A B hab u v ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c h _ ih => exact (hab a b h).trans ih
  exact ⟨fun hc => by have := hc.nonempty; exact ⟨fun u v => hreach h12 u v (hc u v)⟩,
    fun hc => by have := hc.nonempty; exact ⟨fun u v => hreach h21 u v (hc u v)⟩⟩

private lemma isAcyclic_of_connected_of_embed_path {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected) (f : W → ℕ) (hf : Function.Injective f)
    (hadj : ∀ u v, H.Adj u v → f u + 1 = f v ∨ f v + 1 = f u) : H.IsAcyclic := by
  have : Nonempty W := hconn.nonempty
  obtain ⟨w₀, _, hw₀_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let maxEnd : Sym2 W → W :=
    Sym2.lift ⟨fun u v => if f u < f v then v else u, fun u v => by
      dsimp only
      by_cases h : f u < f v
      · rw [if_pos h, if_neg (by omega)]
      · by_cases h' : f v < f u
        · rw [if_neg h, if_pos h']
        · have heq : f u = f v := by omega
          rw [if_neg h, if_neg h', hf heq]⟩
  have hmax_adj : ∀ u v, H.Adj u v →
      (maxEnd s(u, v) = v ∧ f u + 1 = f v) ∨ (maxEnd s(u, v) = u ∧ f v + 1 = f u) := by
    intro u v huv
    rcases hadj u v huv with h | h
    · left
      refine ⟨?_, h⟩
      change (if f u < f v then v else u) = v
      rw [if_pos (by omega)]
    · right
      refine ⟨?_, h⟩
      change (if f u < f v then v else u) = u
      rw [if_neg (by omega)]
  let g : H.edgeSet → {w : W // w ≠ w₀} := fun e =>
    ⟨maxEnd e.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases hmax_adj u v he with ⟨hm, hstep⟩ | ⟨hm, hstep⟩
        · rw [hm]
          intro hEq
          have := hw₀_min u (Finset.mem_univ u)
          rw [← hEq] at this
          omega
        · rw [hm]
          intro hEq
          have := hw₀_min v (Finset.mem_univ v)
          rw [← hEq] at this
          omega⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    have hval : maxEnd e₁ = maxEnd e₂ := congrArg Subtype.val hEq
    have he_eq : e₁ = e₂ := by
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          rcases hmax_adj u₁ v₁ he₁ with ⟨hm₁, hs₁⟩ | ⟨hm₁, hs₁⟩ <;>
          rcases hmax_adj u₂ v₂ he₂ with ⟨hm₂, hs₂⟩ | ⟨hm₂, hs₂⟩
          · have hv : v₁ = v₂ := by rw [← hm₁, ← hm₂, hval]
            have hu : u₁ = u₂ := hf (by rw [hv] at hs₁; omega)
            rw [hu, hv]
          · have hv : v₁ = u₂ := by rw [← hm₁, ← hm₂, hval]
            have hu : u₁ = v₂ := hf (by rw [hv] at hs₁; omega)
            rw [hu, hv, Sym2.eq_swap]
          · have hu : u₁ = v₂ := by rw [← hm₁, ← hm₂, hval]
            have hv : v₁ = u₂ := hf (by rw [hu] at hs₁; omega)
            rw [hu, hv, Sym2.eq_swap]
          · have hu : u₁ = u₂ := by rw [← hm₁, ← hm₂, hval]
            have hv : v₁ = v₂ := hf (by rw [hu] at hs₁; omega)
            rw [hu, hv]
    exact Subtype.ext he_eq
  have hcard_le : Nat.card H.edgeSet ≤ Nat.card {w : W // w ≠ w₀} :=
    Nat.card_le_card_of_injective g hg_inj
  have hcard_sub : Nat.card {w : W // w ≠ w₀} + 1 = Nat.card W := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hne : Fintype.card {w : W // w ≠ w₀} = Fintype.card W - 1 := by
      simp [Fintype.card_subtype_compl]
    have hpos : 0 < Fintype.card W := Fintype.card_pos
    omega
  have hconn_le := hconn.card_vert_le_card_edgeSet_add_one
  have hcard_eq : Nat.card H.edgeSet + 1 = Nat.card W := by omega
  exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_eq⟩).isAcyclic

private lemma isAcyclic_proper_subset_zmod_cycle {m : ℕ} (hm : 3 ≤ m)
    {T : Set (ZMod m)} {H : SimpleGraph T} (hconn : H.Connected)
    (hprop : ∃ x₀ : ZMod m, x₀ ∉ T)
    (hadj : ∀ u v : T, H.Adj u v → v.val = u.val + 1 ∨ u.val = v.val + 1) :
    H.IsAcyclic := by
  have : NeZero m := ⟨by omega⟩
  classical
  obtain ⟨x₀, hx₀⟩ := hprop
  let f : T → ℕ := fun u => (u.val - x₀).val
  have hf_inj : Function.Injective f := by
    intro u v h
    dsimp only [f] at h
    apply Subtype.ext
    have h1 : u.val - x₀ = v.val - x₀ := by
      rw [← ZMod.natCast_zmod_val (u.val - x₀), ← ZMod.natCast_zmod_val (v.val - x₀), h]
    linear_combination h1
  have hf_pos : ∀ u : T, 0 < f u := by
    intro u
    have hne : u.val - x₀ ≠ 0 := fun h => hx₀ (by
      have : u.val = x₀ := sub_eq_zero.mp h
      exact this ▸ u.property)
    have hv : (u.val - x₀).val ≠ 0 := fun h => hne (by
      rw [← ZMod.natCast_zmod_val (u.val - x₀), h]; simp)
    dsimp only [f]
    omega
  have hstep : ∀ u v : T, v.val = u.val + 1 → f u + 1 = f v := by
    intro u v huv
    have hsub : v.val - x₀ = (u.val - x₀) + 1 := by rw [huv]; ring
    have hv := zmod_val_add_one hm (u.val - x₀)
    rw [← hsub] at hv
    have hpos := hf_pos v
    dsimp only [f] at hpos ⊢
    split_ifs at hv with hlt
    · exact hv.symm
    · omega
  refine isAcyclic_of_connected_of_embed_path hconn f hf_inj fun u v huv => ?_
  rcases hadj u v huv with h | h
  · exact Or.inl (hstep u v h)
  · exact Or.inr (hstep v u h)

/-! ### Adjacency characterizations and twisted prism -/

private lemma prism_adj_iff {n : ℕ} (hn : 3 ≤ n) (a b : ZMod n × Fin 2) :
    (prism n).Adj a b ↔
      (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) := by
  simp only [prism, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩
    · exact Or.inl ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
    · refine ⟨fun heq => h2 (congrArg Prod.snd heq), Or.inl (Or.inr ⟨h1.symm, h2.symm⟩)⟩
    · refine ⟨fun heq => zmod_add_one_ne_self hn a.1 (by rw [← h2, heq]),
        Or.inl (Or.inl ⟨h1.symm, h2⟩)⟩
    · refine ⟨fun heq => zmod_add_one_ne_self hn b.1 (by rw [← h2, heq]),
        Or.inr (Or.inl ⟨h1, h2⟩)⟩

private lemma moebius_adj_iff {n : ℕ} (hn : 3 ≤ n) (a b : ZMod (2 * n)) :
    (moebius n).Adj a b ↔ b = a + 1 ∨ a = b + 1 ∨ b = a + (n : ZMod (2 * n)) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hn_ne : (n : ZMod (2 * n)) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have h2n : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
    have h0 : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
    have h1 : ((2 * n : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) + (n : ZMod (2 * n)) := by
      rw [two_mul, Nat.cast_add]
    exact h1.symm.trans h0
  simp only [moebius, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (h | h) | (h | h)⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ?_)
      calc b = b + ((n : ZMod (2 * n)) + (n : ZMod (2 * n))) := by rw [h2n, add_zero]
        _ = (b + (n : ZMod (2 * n))) + (n : ZMod (2 * n)) := by ring
        _ = a + (n : ZMod (2 * n)) := by rw [← h]
  · rintro (h | h | h)
    · exact ⟨fun heq => zmod_add_one_ne_self (by omega) a (by rw [← h, heq]), Or.inl (Or.inl h)⟩
    · exact ⟨fun heq => zmod_add_one_ne_self (by omega) b (by rw [← h, heq]), Or.inr (Or.inl h)⟩
    · refine ⟨fun heq => hn_ne (by rw [heq] at h; linear_combination -h), Or.inl (Or.inr h)⟩

/-- Prism on `ZMod n × Fin 2` with the single gap between `k` and `k + 1` twisted. -/
private def twistedPrism (n : ℕ) (k : ZMod n) : SimpleGraph (ZMod n × Fin 2) :=
  SimpleGraph.fromRel fun a b =>
    (b.1 = a.1 ∧ b.2 ≠ a.2) ∨
    (b.1 = a.1 + 1 ∧ ((a.1 ≠ k ∧ b.2 = a.2) ∨ (a.1 = k ∧ b.2 ≠ a.2)))

private lemma twistedPrism_adj_iff {n : ℕ} (hn : 3 ≤ n) (k : ZMod n) (a b : ZMod n × Fin 2) :
    (twistedPrism n k).Adj a b ↔
      (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
      (b.1 = a.1 + 1 ∧ ((a.1 ≠ k ∧ b.2 = a.2) ∨ (a.1 = k ∧ b.2 ≠ a.2))) ∨
      (a.1 = b.1 + 1 ∧ ((b.1 ≠ k ∧ a.2 = b.2) ∨ (b.1 = k ∧ a.2 ≠ b.2))) := by
  simp only [twistedPrism, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (⟨h1, h2⟩ | h) | (⟨h1, h2⟩ | h)⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr h)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun heq => h2 (congrArg Prod.snd heq), Or.inl (Or.inl ⟨h1.symm, h2.symm⟩)⟩
    · exact ⟨fun heq => zmod_add_one_ne_self hn a.1 (by rw [← h1, heq]), Or.inl (Or.inr ⟨h1, h2⟩)⟩
    · exact ⟨fun heq => zmod_add_one_ne_self hn b.1 (by rw [← h1, heq]), Or.inr (Or.inr ⟨h1, h2⟩)⟩

/-! ### Graph isomorphisms `twistedPrism n (n - 1) ≃g moebius n` and `flipAfter` -/

private lemma fin2_val_cases (b : Fin 2) : b.val = 0 ∨ b.val = 1 := by
  omega

private def moebiusToFun (n : ℕ) (p : ZMod n × Fin 2) : ZMod (2 * n) :=
  ((p.1.val + p.2.val * n : ℕ) : ZMod (2 * n))

private lemma moebius_step_iff {n : ℕ} (hn : 3 ≤ n) (a b : ZMod n × Fin 2) :
    moebiusToFun n b = moebiusToFun n a + 1 ↔
      b.1 = a.1 + 1 ∧
        ((a.1 ≠ ((n - 1 : ℕ) : ZMod n) ∧ b.2 = a.2) ∨
          (a.1 = ((n - 1 : ℕ) : ZMod n) ∧ b.2 ≠ a.2)) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have ha1 : a.1.val < n := ZMod.val_lt a.1
  have hb1 : b.1.val < n := ZMod.val_lt b.1
  have hea_lt : a.1.val + a.2.val * n < 2 * n := by
    rcases fin2_val_cases a.2 with h | h <;> rw [h] <;> omega
  have heb_lt : b.1.val + b.2.val * n < 2 * n := by
    rcases fin2_val_cases b.2 with h | h <;> rw [h] <;> omega
  have hea_val : (moebiusToFun n a).val = a.1.val + a.2.val * n := by
    dsimp only [moebiusToFun]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hea_lt]
  have heb_val : (moebiusToFun n b).val = b.1.val + b.2.val * n := by
    dsimp only [moebiusToFun]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt heb_lt]
  have hlast_iff : a.1 = ((n - 1 : ℕ) : ZMod n) ↔ a.1.val = n - 1 := by
    constructor
    · intro h
      rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · intro h
      rw [← ZMod.natCast_zmod_val a.1, h]
  have hval_eq : moebiusToFun n b = moebiusToFun n a + 1 ↔
      (moebiusToFun n b).val = (moebiusToFun n a + 1).val :=
    ⟨fun h => congrArg ZMod.val h, fun h => by
      rw [← ZMod.natCast_zmod_val (moebiusToFun n b),
        ← ZMod.natCast_zmod_val (moebiusToFun n a + 1), h]⟩
  have hb1_eq : b.1 = a.1 + 1 ↔ b.1.val = (a.1 + 1).val :=
    ⟨fun h => congrArg ZMod.val h, fun h => by
      rw [← ZMod.natCast_zmod_val b.1, ← ZMod.natCast_zmod_val (a.1 + 1), h]⟩
  rw [hval_eq, zmod_val_add_one (by omega), hea_val, heb_val, hb1_eq, zmod_val_add_one hn]
  simp only [ne_eq, hlast_iff, Fin.ext_iff]
  rcases fin2_val_cases a.2 with ha2' | ha2' <;>
  rcases fin2_val_cases b.2 with hb2' | hb2' <;>
  rw [ha2', hb2'] <;> split_ifs <;>
    simp only [zero_mul, one_mul, add_zero, Nat.zero_ne_one, Nat.one_ne_zero, not_false_eq_true,
      not_true_eq_false, and_true, and_false, or_false, false_or] <;>
    constructor <;> intro h <;> first | omega | (refine ⟨?_, ?_⟩ <;> omega)

private lemma moebius_rung_iff {n : ℕ} (hn : 3 ≤ n) (a b : ZMod n × Fin 2) :
    moebiusToFun n b = moebiusToFun n a + (n : ZMod (2 * n)) ↔
      (a.1 = b.1 ∧ a.2 ≠ b.2) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  dsimp only [moebiusToFun]
  have ha1 : a.1.val < n := ZMod.val_lt a.1
  have hb1 : b.1.val < n := ZMod.val_lt b.1
  have heb_lt : b.1.val + b.2.val * n < 2 * n := by
    rcases fin2_val_cases b.2 with h | h <;> rw [h] <;> omega
  have hval_iff : ((b.1.val + b.2.val * n : ℕ) : ZMod (2 * n)) =
      ((a.1.val + a.2.val * n + n : ℕ) : ZMod (2 * n)) ↔
      b.1.val + b.2.val * n = (a.1.val + a.2.val * n + n) % (2 * n) := by
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt heb_lt] at hv
      exact hv
    · intro h
      rw [← ZMod.natCast_zmod_val ((b.1.val + b.2.val * n : ℕ) : ZMod (2 * n)),
        ← ZMod.natCast_zmod_val ((a.1.val + a.2.val * n + n : ℕ) : ZMod (2 * n)),
        ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt heb_lt, h]
  have hcast : ((a.1.val + a.2.val * n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)) =
      ((a.1.val + a.2.val * n + n : ℕ) : ZMod (2 * n)) := by push_cast; ring
  rw [hcast, hval_iff]
  have ha1_eq : a.1 = b.1 ↔ a.1.val = b.1.val :=
    ⟨fun h => congrArg ZMod.val h, fun h => by
      rw [← ZMod.natCast_zmod_val a.1, ← ZMod.natCast_zmod_val b.1, h]⟩
  simp only [ne_eq, ha1_eq, Fin.ext_iff]
  rcases fin2_val_cases a.2 with ha2' | ha2' <;>
  rcases fin2_val_cases b.2 with hb2' | hb2' <;>
  rw [ha2', hb2']
  · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨by intro h; omega, by intro h; omega⟩
  · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨by intro h; omega, by intro h; omega⟩
  · have hmod : (a.1.val + 1 * n + n) % (2 * n) = a.1.val := by
      rw [show a.1.val + 1 * n + n = a.1.val + 1 * (2 * n) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; exact ⟨by intro h; omega, by intro h; omega⟩
  · have hmod : (a.1.val + 1 * n + n) % (2 * n) = a.1.val := by
      rw [show a.1.val + 1 * n + n = a.1.val + 1 * (2 * n) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; exact ⟨by intro h; omega, by intro h; omega⟩

private def moebiusIso (n : ℕ) (hn : 3 ≤ n) :
    twistedPrism n ((n - 1 : ℕ) : ZMod n) ≃g moebius n where
  toFun := moebiusToFun n
  invFun x :=
    have : NeZero (2 * n) := ⟨by omega⟩
    (((x.val % n : ℕ) : ZMod n),
      ⟨x.val / n, Nat.div_lt_of_lt_mul (by have := ZMod.val_lt x; omega)⟩)
  left_inv p := by
    have : NeZero n := ⟨by omega⟩
    have : NeZero (2 * n) := ⟨by omega⟩
    have hp1 : p.1.val < n := ZMod.val_lt p.1
    have hlt : p.1.val + p.2.val * n < 2 * n := by
      rcases fin2_val_cases p.2 with h | h <;> rw [h] <;> omega
    have hv : (moebiusToFun n p).val = p.1.val + p.2.val * n := by
      dsimp only [moebiusToFun]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · dsimp only
      rw [hv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp1, ZMod.natCast_zmod_val]
    · dsimp only
      rw [hv, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp1, zero_add]
  right_inv x := by
    have : NeZero n := ⟨by omega⟩
    have : NeZero (2 * n) := ⟨by omega⟩
    dsimp only [moebiusToFun]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)),
      Nat.mod_add_div', ZMod.natCast_zmod_val]
  map_rel_iff' {a b} := by
    change (moebius n).Adj (moebiusToFun n a) (moebiusToFun n b) ↔
      (twistedPrism n ((n - 1 : ℕ) : ZMod n)).Adj a b
    rw [moebius_adj_iff hn, twistedPrism_adj_iff hn, moebius_step_iff hn a b,
      moebius_step_iff hn b a, moebius_rung_iff hn a b]
    tauto

/-- Flip the second coordinate on all rungs strictly after `k`. -/
private def flipAfter (n : ℕ) (k : Fin n) (p : ZMod n × Fin 2) : ZMod n × Fin 2 :=
  (p.1, if k.val < p.1.val then flipBit p.2 else p.2)

private lemma flipAfter_invol (n : ℕ) (k : Fin n) (p : ZMod n × Fin 2) :
    flipAfter n k (flipAfter n k p) = p := by
  dsimp only [flipAfter]
  split_ifs
  · exact Prod.ext rfl (flipBit_flipBit p.2)
  · rfl

private lemma flipAfter_step_iff {n : ℕ} (hn : 3 ≤ n) (k : Fin n)
    (a b : ZMod n × Fin 2) (hstep : b.1 = a.1 + 1) :
    ((a.1 ≠ ((n - 1 : ℕ) : ZMod n) ∧ (flipAfter n k b).2 = (flipAfter n k a).2) ∨
      (a.1 = ((n - 1 : ℕ) : ZMod n) ∧ (flipAfter n k b).2 ≠ (flipAfter n k a).2)) ↔
    ((a.1 ≠ (k.val : ZMod n) ∧ b.2 = a.2) ∨ (a.1 = (k.val : ZMod n) ∧ b.2 ≠ a.2)) := by
  have : NeZero n := ⟨by omega⟩
  have ha1 : a.1.val < n := ZMod.val_lt a.1
  have hk : k.val < n := k.isLt
  have hb1 : b.1.val = if a.1.val + 1 < n then a.1.val + 1 else 0 := by
    rw [hstep, zmod_val_add_one hn]
  have hlast : a.1 = ((n - 1 : ℕ) : ZMod n) ↔ a.1.val = n - 1 := by
    constructor
    · intro h; rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · intro h; rw [← ZMod.natCast_zmod_val a.1, h]
  have hk_eq : a.1 = (k.val : ZMod n) ↔ a.1.val = k.val := by
    constructor
    · intro h; rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    · intro h; rw [← ZMod.natCast_zmod_val a.1, h]
  dsimp only [flipAfter]
  rw [hb1]
  simp only [ne_eq, hlast, hk_eq]
  by_cases ha_last : a.1.val = n - 1
  · have hlt_false : ¬ (a.1.val + 1 < n) := by omega
    rw [if_neg hlt_false, if_neg (by omega : ¬ k.val < 0)]
    simp only [ha_last, not_true_eq_false, false_and, true_and, false_or]
    by_cases hk_last : k.val = n - 1
    · rw [if_neg (by omega : ¬ k.val < n - 1), hk_last]
      simp
    · rw [if_pos (by omega : k.val < n - 1)]
      have hne : ¬ (n - 1 = k.val) := fun h => hk_last h.symm
      simp only [hne, not_false_eq_true, true_and, false_and, or_false]
      rcases a with ⟨_, a2⟩; rcases b with ⟨_, b2⟩
      dsimp only
      fin_cases a2 <;> fin_cases b2 <;> decide
  · have hlt_true : a.1.val + 1 < n := by omega
    rw [if_pos hlt_true]
    simp only [ha_last, not_false_eq_true, true_and, false_and, or_false]
    by_cases hak : a.1.val = k.val
    · rw [if_pos (by omega : k.val < a.1.val + 1), if_neg (by omega : ¬ k.val < a.1.val)]
      simp only [hak, not_true_eq_false, false_and, true_and, false_or]
      rcases a with ⟨_, a2⟩; rcases b with ⟨_, b2⟩
      dsimp only
      fin_cases a2 <;> fin_cases b2 <;> decide
    · have hiff : k.val < a.1.val + 1 ↔ k.val < a.1.val := by omega
      simp only [hak, not_false_eq_true, true_and, false_and, or_false]
      by_cases hka : k.val < a.1.val
      · rw [if_pos (hiff.mpr hka), if_pos hka]
        exact flipBit_eq_iff b.2 a.2
      · rw [if_neg (mt hiff.mp hka), if_neg hka]

private def flipAfterIso (n : ℕ) (hn : 3 ≤ n) (k : Fin n) :
    twistedPrism n (k.val : ZMod n) ≃g twistedPrism n ((n - 1 : ℕ) : ZMod n) where
  toFun := flipAfter n k
  invFun := flipAfter n k
  left_inv := flipAfter_invol n k
  right_inv := flipAfter_invol n k
  map_rel_iff' {a b} := by
    change (twistedPrism n ((n - 1 : ℕ) : ZMod n)).Adj (flipAfter n k a) (flipAfter n k b) ↔
      (twistedPrism n (k.val : ZMod n)).Adj a b
    rw [twistedPrism_adj_iff hn, twistedPrism_adj_iff hn]
    have h1a : (flipAfter n k a).1 = a.1 := rfl
    have h1b : (flipAfter n k b).1 = b.1 := rfl
    rw [h1a, h1b]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left
        refine ⟨h1, ?_⟩
        dsimp only [flipAfter] at h2
        rw [h1] at h2
        split_ifs at h2
        · exact mt (flipBit_eq_iff a.2 b.2).mpr h2
        · exact h2
      · exact Or.inr (Or.inl ⟨h1, (flipAfter_step_iff hn k a b h1).mp h2⟩)
      · exact Or.inr (Or.inr ⟨h1, (flipAfter_step_iff hn k b a h1).mp h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left
        refine ⟨h1, ?_⟩
        dsimp only [flipAfter]
        rw [h1]
        split_ifs
        · exact mt (flipBit_eq_iff a.2 b.2).mp h2
        · exact h2
      · exact Or.inr (Or.inl ⟨h1, (flipAfter_step_iff hn k a b h1).mpr h2⟩)
      · exact Or.inr (Or.inr ⟨h1, (flipAfter_step_iff hn k b a h1).mpr h2⟩)

/-! ### Twisting at an empty rung preserves cyclic cuts -/

private lemma twist_empty_rung_iff {n : ℕ} (hn : 3 ≤ n) (k : ZMod n)
    {S : Set (ZMod n × Fin 2)} (hk0 : (k, 0) ∉ S) (hk1 : (k, 1) ∉ S) :
    S ∈ cyclicCuts (prism n) ↔ S ∈ cyclicCuts (twistedPrism n k) := by
  have : NeZero n := ⟨by omega⟩
  let Sc : Set (ZMod n × Fin 2) := Sᶜ
  have hk_mem : ∀ b : Fin 2, (k, b) ∈ Sc := by
    intro b
    fin_cases b
    · exact hk0
    · exact hk1
  have hindS : (prism n).induce S = (twistedPrism n k).induce S := by
    ext u v
    change (prism n).Adj u.val v.val ↔ (twistedPrism n k).Adj u.val v.val
    rw [prism_adj_iff hn, twistedPrism_adj_iff hn]
    have hu : u.val.1 ≠ k := fun h => hk_mem u.val.2 (by
      have : u.val = (k, u.val.2) := Prod.ext h rfl
      exact this ▸ u.property)
    have hv : v.val.1 ≠ k := fun h => hk_mem v.val.2 (by
      have : v.val = (k, v.val.2) := Prod.ext h rfl
      exact this ▸ v.property)
    simp only [hu, hv, false_and, or_false]
    tauto
  have hconnSc : ((prism n).induce Sc).Connected ↔ ((twistedPrism n k).induce Sc).Connected := by
    refine connected_iff_of_adj_reachable ?_ ?_
    · intro u v huv
      change (prism n).Adj u.val v.val at huv
      rw [prism_adj_iff hn] at huv
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
      · refine SimpleGraph.Adj.reachable ?_
        change (twistedPrism n k).Adj u.val v.val
        rw [twistedPrism_adj_iff hn]
        exact Or.inl ⟨h1, h2⟩
      · by_cases huk : u.val.1 = k
        · let u' : Sc := ⟨(k, flipBit u.val.2), hk_mem (flipBit u.val.2)⟩
          have hstep1 : ((twistedPrism n k).induce Sc).Adj u u' := by
            change (twistedPrism n k).Adj u.val u'.val
            rw [twistedPrism_adj_iff hn]
            exact Or.inl ⟨huk, (flipBit_ne u.val.2).symm⟩
          have hstep2 : ((twistedPrism n k).induce Sc).Adj u' v := by
            change (twistedPrism n k).Adj u'.val v.val
            rw [twistedPrism_adj_iff hn]
            refine Or.inr (Or.inl ⟨by dsimp [u']; rw [← huk, h2], Or.inr ⟨rfl, ?_⟩⟩)
            dsimp [u']; rw [← h1]; exact (flipBit_ne u.val.2).symm
          exact hstep1.reachable.trans hstep2.reachable
        · refine SimpleGraph.Adj.reachable ?_
          change (twistedPrism n k).Adj u.val v.val
          rw [twistedPrism_adj_iff hn]
          exact Or.inr (Or.inl ⟨h2, Or.inl ⟨huk, h1.symm⟩⟩)
      · by_cases hvk : v.val.1 = k
        · let v' : Sc := ⟨(k, flipBit v.val.2), hk_mem (flipBit v.val.2)⟩
          have hstep1 : ((twistedPrism n k).induce Sc).Adj u v' := by
            change (twistedPrism n k).Adj u.val v'.val
            rw [twistedPrism_adj_iff hn]
            refine Or.inr (Or.inr ⟨by dsimp [v']; rw [← hvk, h2], Or.inr ⟨rfl, ?_⟩⟩)
            dsimp [v']; rw [h1]; exact (flipBit_ne v.val.2).symm
          have hstep2 : ((twistedPrism n k).induce Sc).Adj v' v := by
            change (twistedPrism n k).Adj v'.val v.val
            rw [twistedPrism_adj_iff hn]
            exact Or.inl ⟨hvk.symm, flipBit_ne v.val.2⟩
          exact hstep1.reachable.trans hstep2.reachable
        · refine SimpleGraph.Adj.reachable ?_
          change (twistedPrism n k).Adj u.val v.val
          rw [twistedPrism_adj_iff hn]
          exact Or.inr (Or.inr ⟨h2, Or.inl ⟨hvk, h1⟩⟩)
    · intro u v huv
      change (twistedPrism n k).Adj u.val v.val at huv
      rw [twistedPrism_adj_iff hn] at huv
      rcases huv with ⟨h1, h2⟩ | ⟨h1, ⟨_, h2⟩ | ⟨huk, h2⟩⟩ | ⟨h1, ⟨_, h2⟩ | ⟨hvk, h2⟩⟩
      · refine SimpleGraph.Adj.reachable ?_
        change (prism n).Adj u.val v.val
        rw [prism_adj_iff hn]
        exact Or.inl ⟨h1, h2⟩
      · refine SimpleGraph.Adj.reachable ?_
        change (prism n).Adj u.val v.val
        rw [prism_adj_iff hn]
        exact Or.inr ⟨h2.symm, Or.inl h1⟩
      · let u' : Sc := ⟨(k, flipBit u.val.2), hk_mem (flipBit u.val.2)⟩
        have hstep1 : ((prism n).induce Sc).Adj u u' := by
          change (prism n).Adj u.val u'.val
          rw [prism_adj_iff hn]
          exact Or.inl ⟨huk, (flipBit_ne u.val.2).symm⟩
        have hstep2 : ((prism n).induce Sc).Adj u' v := by
          change (prism n).Adj u'.val v.val
          rw [prism_adj_iff hn]
          refine Or.inr ⟨?_, Or.inl (by dsimp [u']; rw [← huk, h1])⟩
          dsimp [u']
          exact ((eq_flipBit_iff v.val.2 u.val.2).mpr h2).symm
        exact hstep1.reachable.trans hstep2.reachable
      · refine SimpleGraph.Adj.reachable ?_
        change (prism n).Adj u.val v.val
        rw [prism_adj_iff hn]
        exact Or.inr ⟨h2, Or.inr h1⟩
      · let v' : Sc := ⟨(k, flipBit v.val.2), hk_mem (flipBit v.val.2)⟩
        have hstep1 : ((prism n).induce Sc).Adj u v' := by
          change (prism n).Adj u.val v'.val
          rw [prism_adj_iff hn]
          refine Or.inr ⟨?_, Or.inr (by dsimp [v']; rw [← hvk, h1])⟩
          dsimp [v']
          exact (eq_flipBit_iff u.val.2 v.val.2).mpr h2
        have hstep2 : ((prism n).induce Sc).Adj v' v := by
          change (prism n).Adj v'.val v.val
          rw [prism_adj_iff hn]
          exact Or.inl ⟨hvk.symm, flipBit_ne v.val.2⟩
        exact hstep1.reachable.trans hstep2.reachable
  have hcardSc : Nat.card ((prism n).induce Sc).edgeSet =
      Nat.card ((twistedPrism n k).induce Sc).edgeSet := by
    classical
    let swapPair : Sc → Sc → Sym2 Sc := fun u v =>
      if u.val.1 = k ∧ v.val.1 = k + 1 then
        s(⟨(k, flipBit u.val.2), hk_mem (flipBit u.val.2)⟩, v)
      else if v.val.1 = k ∧ u.val.1 = k + 1 then
        s(u, ⟨(k, flipBit v.val.2), hk_mem (flipBit v.val.2)⟩)
      else
        s(u, v)
    have hsymm : ∀ u v : Sc, swapPair u v = swapPair v u := by
      intro u v
      dsimp only [swapPair]
      by_cases h1 : u.val.1 = k ∧ v.val.1 = k + 1
      · have h2 : ¬ (v.val.1 = k ∧ u.val.1 = k + 1) := by
          rintro ⟨hv, _⟩
          exact zmod_add_one_ne_self hn k (h1.2.symm.trans hv)
        rw [if_pos h1, if_neg h2, if_pos h1, Sym2.eq_swap]
      · by_cases h2 : v.val.1 = k ∧ u.val.1 = k + 1
        · rw [if_neg h1, if_pos h2, if_pos h2, Sym2.eq_swap]
        · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, Sym2.eq_swap]
    let swapEdge : Sym2 Sc → Sym2 Sc := Sym2.lift ⟨swapPair, hsymm⟩
    have hswap_invol : ∀ e : Sym2 Sc, swapEdge (swapEdge e) = e := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        change swapEdge (swapPair u v) = s(u, v)
        dsimp only [swapPair]
        by_cases h1 : u.val.1 = k ∧ v.val.1 = k + 1
        · rw [if_pos h1]
          change swapPair ⟨(k, flipBit u.val.2), _⟩ v = s(u, v)
          dsimp only [swapPair]
          rw [if_pos ⟨rfl, h1.2⟩]
          have hu' : (⟨(k, flipBit (flipBit u.val.2)), hk_mem _⟩ : Sc) = u := by
            apply Subtype.ext
            exact Prod.ext h1.1.symm (flipBit_flipBit u.val.2)
          rw [hu']
        · by_cases h2 : v.val.1 = k ∧ u.val.1 = k + 1
          · rw [if_neg h1, if_pos h2]
            change swapPair u ⟨(k, flipBit v.val.2), _⟩ = s(u, v)
            dsimp only [swapPair]
            have h1' : ¬ (u.val.1 = k ∧ (k : ZMod n) = k + 1) :=
              fun hc => zmod_add_one_ne_self hn k hc.2.symm
            rw [if_neg h1', if_pos ⟨rfl, h2.2⟩]
            have hv' : (⟨(k, flipBit (flipBit v.val.2)), hk_mem _⟩ : Sc) = v := by
              apply Subtype.ext
              exact Prod.ext h2.1.symm (flipBit_flipBit v.val.2)
            rw [hv']
          · rw [if_neg h1, if_neg h2]
            change swapPair u v = s(u, v)
            dsimp only [swapPair]
            rw [if_neg h1, if_neg h2]
    have hswap_mem : ∀ e : Sym2 Sc,
        e ∈ ((prism n).induce Sc).edgeSet ↔ swapEdge e ∈ ((twistedPrism n k).induce Sc).edgeSet := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        change (prism n).Adj u.val v.val ↔ swapPair u v ∈ ((twistedPrism n k).induce Sc).edgeSet
        dsimp only [swapPair]
        by_cases h1 : u.val.1 = k ∧ v.val.1 = k + 1
        · rw [if_pos h1]
          change (prism n).Adj u.val v.val ↔
            (twistedPrism n k).Adj (k, flipBit u.val.2) v.val
          rw [prism_adj_iff hn, twistedPrism_adj_iff hn]
          have hne_kk1 : k ≠ k + 1 := (zmod_add_one_ne_self hn k).symm
          have hne_k1k : k ≠ k + 1 + 1 := fun h =>
            zmod_two_ne_zero hn (by linear_combination -h)
          simp only [ne_eq, h1.1, h1.2, hne_kk1, hne_k1k, not_true_eq_false,
            true_and, false_and, or_false, false_or, and_true]
          exact ⟨fun h => by rw [← h]; exact (flipBit_ne u.val.2).symm,
            fun h => (flipBit_ne_iff u.val.2 v.val.2).mp (Ne.symm h)⟩
        · by_cases h2 : v.val.1 = k ∧ u.val.1 = k + 1
          · rw [if_neg h1, if_pos h2]
            change (prism n).Adj u.val v.val ↔
              (twistedPrism n k).Adj u.val (k, flipBit v.val.2)
            rw [prism_adj_iff hn, twistedPrism_adj_iff hn]
            have hne_kk1 : k + 1 ≠ k := zmod_add_one_ne_self hn k
            have hne_k1k : k ≠ k + 1 + 1 := fun h =>
              zmod_two_ne_zero hn (by linear_combination -h)
            simp only [ne_eq, h2.1, h2.2, hne_kk1, hne_k1k, not_true_eq_false, not_false_eq_true,
              true_and, false_and, or_false, false_or, and_true]
            exact ⟨fun h => by rw [h]; exact (flipBit_ne v.val.2).symm,
              fun h => ((flipBit_ne_iff v.val.2 u.val.2).mp (Ne.symm h)).symm⟩
          · rw [if_neg h1, if_neg h2]
            change (prism n).Adj u.val v.val ↔ (twistedPrism n k).Adj u.val v.val
            rw [prism_adj_iff hn, twistedPrism_adj_iff hn]
            have hnot1 : ¬ (v.val.1 = u.val.1 + 1 ∧ u.val.1 = k) := by
              rintro ⟨hv, hu⟩; exact h1 ⟨hu, hu ▸ hv⟩
            have hnot2 : ¬ (u.val.1 = v.val.1 + 1 ∧ v.val.1 = k) := by
              rintro ⟨hu, hv⟩; exact h2 ⟨hv, hv ▸ hu⟩
            constructor
            · rintro (h | ⟨hb, hv | hu⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨hv, Or.inl ⟨fun hu => hnot1 ⟨hv, hu⟩, hb.symm⟩⟩)
              · exact Or.inr (Or.inr ⟨hu, Or.inl ⟨fun hv => hnot2 ⟨hu, hv⟩, hb⟩⟩)
            · rintro (h | ⟨hv, ⟨_, hb⟩ | ⟨hu, _⟩⟩ | ⟨hu, ⟨_, hb⟩ | ⟨hv, _⟩⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hb.symm, Or.inl hv⟩
              · exact False.elim (hnot1 ⟨hv, hu⟩)
              · exact Or.inr ⟨hb, Or.inr hu⟩
              · exact False.elim (hnot2 ⟨hu, hv⟩)
    refine Nat.card_congr
      { toFun := fun e => ⟨swapEdge e.val, (hswap_mem e.val).mp e.property⟩
        invFun := fun e => ⟨swapEdge e.val, (hswap_mem (swapEdge e.val)).mpr (by
          rw [hswap_invol]; exact e.property)⟩
        left_inv := fun e => Subtype.ext (hswap_invol e.val)
        right_inv := fun e => Subtype.ext (hswap_invol e.val) }
  have hSc := connected_and_not_isAcyclic_of_same_card hconnSc hcardSc
  change (((prism n).induce S).Connected ∧ ((prism n).induce Sc).Connected ∧
      ¬ ((prism n).induce S).IsAcyclic ∧ ¬ ((prism n).induce Sc).IsAcyclic) ↔
    (((twistedPrism n k).induce S).Connected ∧ ((twistedPrism n k).induce Sc).Connected ∧
      ¬ ((twistedPrism n k).induce S).IsAcyclic ∧ ¬ ((twistedPrism n k).induce Sc).IsAcyclic)
  rw [hindS]
  tauto

/-! ### Empty-rung characterization for prism and Moebius ladder -/

private def railSet (n : ℕ) (b : Fin 2) : Set (ZMod n × Fin 2) := {p | p.2 = b}

private def hasEmptyRung {n : ℕ} (S : Set (ZMod n × Fin 2)) : Prop :=
  ∃ i : ZMod n, (i, 0) ∉ S ∧ (i, 1) ∉ S

private lemma rail_connected_and_not_isAcyclic {n : ℕ} (hn : 3 ≤ n) (b : Fin 2) :
    ((prism n).induce (railSet n b)).Connected ∧ ¬ ((prism n).induce (railSet n b)).IsAcyclic := by
  have : NeZero n := ⟨by omega⟩
  have hconn : ((prism n).induce (railSet n b)).Connected := by
    have hreach0 : ∀ m : ℕ, ((prism n).induce (railSet n b)).Reachable
        ⟨((0 : ZMod n), b), rfl⟩ ⟨((m : ZMod n), b), rfl⟩ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        refine ih.trans (SimpleGraph.Adj.reachable ?_)
        change (prism n).Adj ((m : ZMod n), b) (((m + 1 : ℕ) : ZMod n), b)
        rw [prism_adj_iff hn]
        exact Or.inr ⟨rfl, Or.inl (by push_cast; rfl)⟩
    have : Nonempty (railSet n b) := ⟨⟨(0, b), rfl⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu : ((prism n).induce (railSet n b)).Reachable ⟨(0, b), rfl⟩ u := by
      have h := hreach0 u.val.1.val
      have hu_eq : (⟨((u.val.1.val : ZMod n), b), rfl⟩ : railSet n b) = u := by
        apply Subtype.ext
        exact Prod.ext (ZMod.natCast_zmod_val u.val.1) u.property.symm
      rwa [hu_eq] at h
    have hv : ((prism n).induce (railSet n b)).Reachable ⟨(0, b), rfl⟩ v := by
      have h := hreach0 v.val.1.val
      have hv_eq : (⟨((v.val.1.val : ZMod n), b), rfl⟩ : railSet n b) = v := by
        apply Subtype.ext
        exact Prod.ext (ZMod.natCast_zmod_val v.val.1) v.property.symm
      rwa [hv_eq] at h
    exact hu.symm.trans hv
  refine ⟨hconn, ?_⟩
  intro hacyc
  have htree := (SimpleGraph.isTree_iff_connected_and_card.mp ⟨hconn, hacyc⟩).2
  have hcardV : Nat.card (railSet n b) = n := by
    have eV : railSet n b ≃ ZMod n :=
      { toFun := fun u => u.val.1
        invFun := fun i => ⟨(i, b), rfl⟩
        left_inv := fun u => Subtype.ext (Prod.ext rfl u.property.symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eV, Nat.card_zmod]
  let fE : ZMod n → ((prism n).induce (railSet n b)).edgeSet := fun i =>
    ⟨s(⟨(i, b), rfl⟩, ⟨(i + 1, b), rfl⟩), by
      change (prism n).Adj (i, b) (i + 1, b)
      rw [prism_adj_iff hn]
      exact Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have hfE_inj : Function.Injective fE := by
    intro i j h
    have hs : s((⟨(i, b), rfl⟩ : railSet n b), ⟨(i + 1, b), rfl⟩) =
        s(⟨(j, b), rfl⟩, ⟨(j + 1, b), rfl⟩) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact congrArg (fun x : railSet n b => x.val.1) h1
    · have hi : i = j + 1 := congrArg (fun x : railSet n b => x.val.1) h1
      have hj : i + 1 = j := congrArg (fun x : railSet n b => x.val.1) h2
      exact False.elim (zmod_not_both_succ hn i j ⟨hj.symm, hi⟩)
  have hcardE : n ≤ Nat.card ((prism n).induce (railSet n b)).edgeSet := by
    have := Nat.card_le_card_of_injective fE hfE_inj
    rwa [Nat.card_zmod] at this
  omega

private lemma rail_mem_cyclicCuts_prism {n : ℕ} (hn : 3 ≤ n) (b : Fin 2) :
    railSet n b ∈ cyclicCuts (prism n) := by
  have hcompl : (railSet n b)ᶜ = railSet n (flipBit b) := by
    ext p
    change p.2 ≠ b ↔ p.2 = flipBit b
    exact (eq_flipBit_iff p.2 b).symm
  have h1 := rail_connected_and_not_isAcyclic hn b
  have h2 := rail_connected_and_not_isAcyclic hn (flipBit b)
  refine ⟨h1.1, ?_, h1.2, ?_⟩
  · rw [hcompl]; exact h2.1
  · rw [hcompl]; exact h2.2

private lemma rail0_ne_rail1 {n : ℕ} (_hn : 3 ≤ n) : railSet n 0 ≠ railSet n 1 := by
  intro h
  have hmem : ((0 : ZMod n), (0 : Fin 2)) ∈ railSet n 0 := rfl
  rw [h] at hmem
  exact (by decide : (0 : Fin 2) ≠ 1) hmem

private lemma prism_nonrail_hasEmptyRung {n : ℕ} (hn : 3 ≤ n) {S : Set (ZMod n × Fin 2)}
    (hS : S ∈ cyclicCuts (prism n)) (h0 : S ≠ railSet n 0) (h1 : S ≠ railSet n 1) :
    hasEmptyRung S := by
  have : NeZero n := ⟨by omega⟩
  let Sc : Set (ZMod n × Fin 2) := Sᶜ
  by_contra hno
  simp only [hasEmptyRung, not_exists, not_and_or, not_not] at hno
  have hsc_one : ∀ u v : Sc, u.val.1 = v.val.1 → u = v := by
    intro u v huv
    apply Subtype.ext
    apply Prod.ext huv
    by_contra hne
    have h01 : (u.val.1, (0 : Fin 2)) ∈ S ∨ (u.val.1, (1 : Fin 2)) ∈ S := hno u.val.1
    have hu2 : u.val.2 = 0 ∨ u.val.2 = 1 := by
      rcases u with ⟨⟨_, ub⟩, _⟩; fin_cases ub <;> simp
    have hv2 : v.val.2 = 0 ∨ v.val.2 = 1 := by
      rcases v with ⟨⟨_, vb⟩, _⟩; fin_cases vb <;> simp
    rcases hu2 with hu0 | hu1 <;> rcases hv2 with hv0 | hv1
    · exact hne (hu0.trans hv0.symm)
    · rcases h01 with hs | hs
      · exact u.property (by have : u.val = (u.val.1, 0) := Prod.ext rfl hu0; exact this ▸ hs)
      · exact v.property (by have : v.val = (u.val.1, 1) := Prod.ext huv.symm hv1; exact this ▸ hs)
    · rcases h01 with hs | hs
      · exact v.property (by have : v.val = (u.val.1, 0) := Prod.ext huv.symm hv0; exact this ▸ hs)
      · exact u.property (by have : u.val = (u.val.1, 1) := Prod.ext rfl hu1; exact this ▸ hs)
    · exact hne (hu1.trans hv1.symm)
  have hconnSc : ((prism n).induce Sc).Connected := hS.2.1
  have hnotAcycSc : ¬ ((prism n).induce Sc).IsAcyclic := hS.2.2.2
  have hadj_snd : ∀ u v : Sc, ((prism n).induce Sc).Adj u v →
      u.val.2 = v.val.2 ∧ (v.val.1 = u.val.1 + 1 ∨ u.val.1 = v.val.1 + 1) := by
    intro u v huv
    change (prism n).Adj u.val v.val at huv
    rw [prism_adj_iff hn] at huv
    rcases huv with ⟨h1', h2'⟩ | h
    · exact False.elim (h2' (congrArg (fun x : Sc => x.val.2) (hsc_one u v h1')))
    · exact h
  obtain ⟨u₀⟩ := hconnSc.nonempty
  let b₀ : Fin 2 := u₀.val.2
  have hall_b : ∀ v : Sc, v.val.2 = b₀ := by
    intro v
    obtain ⟨w⟩ := hconnSc u₀ v
    have hwalk : ∀ {x y : Sc} (p : ((prism n).induce Sc).Walk x y), x.val.2 = y.val.2 := by
      intro x y p
      induction p with
      | nil => rfl
      | @cons a b c h _ ih => exact (hadj_snd a b h).1.trans ih
    exact (hwalk w).symm
  have hprop : ∃ i₀ : ZMod n, (i₀, b₀) ∉ Sc := by
    by_contra hall
    push Not at hall
    have hSc_eq : Sc = railSet n b₀ := by
      ext p
      constructor
      · intro hp; exact hall_b ⟨p, hp⟩
      · intro hp
        have : p = (p.1, b₀) := Prod.ext rfl hp
        exact this ▸ hall p.1
    have hS_eq : S = railSet n (flipBit b₀) := by
      rw [← compl_compl S]
      change Scᶜ = railSet n (flipBit b₀)
      rw [hSc_eq]
      ext p
      change p.2 ≠ b₀ ↔ p.2 = flipBit b₀
      exact (eq_flipBit_iff p.2 b₀).symm
    rcases fin2_val_cases b₀ with hb | hb
    · have hb0 : b₀ = 0 := Fin.ext hb
      rw [hb0] at hS_eq
      exact h1 hS_eq
    · have hb1 : b₀ = 1 := Fin.ext hb
      rw [hb1] at hS_eq
      exact h0 hS_eq
  obtain ⟨i₀, hi₀⟩ := hprop
  let T : Set (ZMod n) := {i | (i, b₀) ∈ Sc}
  let eT : Sc ≃ T :=
    { toFun := fun u => ⟨u.val.1, by
        change (u.val.1, b₀) ∈ Sc
        have : (u.val.1, b₀) = u.val := Prod.ext rfl (hall_b u).symm
        exact this ▸ u.property⟩
      invFun := fun i => ⟨(i.val, b₀), i.property⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl (hall_b u).symm)
      right_inv := fun _ => rfl }
  let H : SimpleGraph T := SimpleGraph.comap eT.symm ((prism n).induce Sc)
  have hIso : ((prism n).induce Sc) ≃g H :=
    { toEquiv := eT
      map_rel_iff' := by
        intro u v
        change ((prism n).induce Sc).Adj (eT.symm (eT u)) (eT.symm (eT v)) ↔ _
        simp }
  have hH_conn : H.Connected := hIso.connected_iff.mp hconnSc
  have hH_acyc : H.IsAcyclic :=
    isAcyclic_proper_subset_zmod_cycle hn hH_conn ⟨i₀, hi₀⟩ fun u v huv =>
      (hadj_snd (eT.symm u) (eT.symm v) huv).2
  have hSc_acyc : ((prism n).induce Sc).IsAcyclic := by
    have := (iso_connected_and_not_isAcyclic hIso).mp
    by_contra hna
    exact (this ⟨hconnSc, hna⟩).2 hH_acyc
  exact hnotAcycSc hSc_acyc

private lemma moebius_hasEmptyRung {n : ℕ} (hn : 3 ≤ n) {S : Set (ZMod n × Fin 2)}
    (hS : S ∈ cyclicCuts (twistedPrism n ((n - 1 : ℕ) : ZMod n))) :
    hasEmptyRung S := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  let φ := moebiusIso n hn
  let M : Set (ZMod (2 * n)) := φ '' S
  let Mc : Set (ZMod (2 * n)) := Mᶜ
  have hM : M ∈ cyclicCuts (moebius n) := (mem_cyclicCuts_image_iso φ S).mpr hS
  by_contra hno
  simp only [hasEmptyRung, not_exists, not_and_or, not_not] at hno
  have hno_rung : ∀ u v : Mc, v.val ≠ u.val + (n : ZMod (2 * n)) := by
    intro u v huv
    rcases hp : φ.symm u.val with ⟨p1, p2⟩
    have h01 : (p1, (0 : Fin 2)) ∈ S ∨ (p1, (1 : Fin 2)) ∈ S := hno p1
    have hφ_p : φ (p1, p2) = u.val := by rw [← hp, φ.apply_symm_apply]
    have hφ_flip : φ (p1, flipBit p2) = u.val + (n : ZMod (2 * n)) := by
      rw [← hφ_p]
      fin_cases p2
      · change ((p1.val + 1 * n : ℕ) : ZMod (2 * n)) =
            ((p1.val + 0 * n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n))
        push_cast; ring
      · change ((p1.val + 0 * n : ℕ) : ZMod (2 * n)) =
            ((p1.val + 1 * n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n))
        have h2n : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
        have hsum : ((p1.val + 1 * n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)) =
            ((p1.val + 0 * n : ℕ) : ZMod (2 * n)) + ((2 * n : ℕ) : ZMod (2 * n)) := by
          push_cast; ring
        rw [hsum, h2n, add_zero]
    have hmem_pair : u.val ∈ M ∨ v.val ∈ M := by
      rcases h01 with hs | hs
      · fin_cases p2
        · left; rw [← hφ_p]; exact ⟨(p1, 0), hs, rfl⟩
        · right; rw [huv, ← hφ_flip]; exact ⟨(p1, 0), hs, rfl⟩
      · fin_cases p2
        · right; rw [huv, ← hφ_flip]; exact ⟨(p1, 1), hs, rfl⟩
        · left; rw [← hφ_p]; exact ⟨(p1, 1), hs, rfl⟩
    rcases hmem_pair with hu | hv
    · exact u.property hu
    · exact v.property hv
  obtain ⟨x₀⟩ := hM.1.nonempty
  have hprop : ∃ x : ZMod (2 * n), x ∉ Mc := ⟨x₀.val, not_not.mpr x₀.property⟩
  have hacyc : ((moebius n).induce Mc).IsAcyclic :=
    isAcyclic_proper_subset_zmod_cycle (by omega) hM.2.1 hprop fun u v huv => by
      change (moebius n).Adj u.val v.val at huv
      rw [moebius_adj_iff hn] at huv
      rcases huv with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hno_rung u v h)
  exact hM.2.2.2 hacyc

/-! ### Involution bijection between non-rail prism cuts and Moebius cuts -/

private lemma flipAfter_empty_rung_iff {n : ℕ} (k : Fin n) (S : Set (ZMod n × Fin 2))
    (i : ZMod n) :
    ((i, (0 : Fin 2)) ∉ flipAfter n k '' S ∧ (i, (1 : Fin 2)) ∉ flipAfter n k '' S) ↔
      ((i, (0 : Fin 2)) ∉ S ∧ (i, (1 : Fin 2)) ∉ S) := by
  have hmem : ∀ b : Fin 2, (i, b) ∈ flipAfter n k '' S ↔
      (i, if k.val < i.val then flipBit b else b) ∈ S := by
    intro b
    constructor
    · rintro ⟨p, hp, hpeq⟩
      have hinv := congrArg (flipAfter n k) hpeq
      rw [flipAfter_invol] at hinv
      dsimp only [flipAfter] at hinv
      exact hinv ▸ hp
    · intro hp
      refine ⟨flipAfter n k (i, b), hp, flipAfter_invol n k (i, b)⟩
  rw [hmem 0, hmem 1]
  split_ifs
  · exact ⟨fun ⟨h0, h1⟩ => ⟨h1, h0⟩, fun ⟨h0, h1⟩ => ⟨h1, h0⟩⟩
  · rfl

private lemma ncard_cyclicCuts_eq {n : ℕ} (hn : 3 ≤ n) :
    (cyclicCuts (prism n)).ncard = (cyclicCuts (moebius n)).ncard + 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [← ncard_cyclicCuts_iso (moebiusIso n hn)]
  let A : Set (Set (ZMod n × Fin 2)) := cyclicCuts (prism n) \ {railSet n 0, railSet n 1}
  let B : Set (Set (ZMod n × Fin 2)) := cyclicCuts (twistedPrism n ((n - 1 : ℕ) : ZMod n))
  have hsub : ({railSet n 0, railSet n 1} : Set (Set (ZMod n × Fin 2))) ⊆ cyclicCuts (prism n) := by
    intro S hS
    rcases hS with rfl | rfl
    · exact rail_mem_cyclicCuts_prism hn 0
    · exact rail_mem_cyclicCuts_prism hn 1
  have hprism_card : (cyclicCuts (prism n)).ncard = A.ncard + 2 := by
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    have hpair : ({railSet n 0, railSet n 1} : Set (Set (ZMod n × Fin 2))).ncard = 2 :=
      Set.ncard_pair (rail0_ne_rail1 hn)
    dsimp only [A]
    omega
  rw [hprism_card]
  congr 1
  change A.ncard = B.ncard
  classical
  let firstEmpty (S : Set (ZMod n × Fin 2)) : Fin n :=
    if h : ∃ j : ℕ, j < n ∧ ((j : ZMod n), (0 : Fin 2)) ∉ S ∧ ((j : ZMod n), (1 : Fin 2)) ∉ S then
      ⟨Nat.find h, (Nat.find_spec h).1⟩
    else
      ⟨0, by omega⟩
  have hfirst_spec : ∀ S : Set (ZMod n × Fin 2), hasEmptyRung S →
      (((firstEmpty S).val : ZMod n), (0 : Fin 2)) ∉ S ∧
      (((firstEmpty S).val : ZMod n), (1 : Fin 2)) ∉ S := by
    intro S ⟨i, hi0, hi1⟩
    have hex : ∃ j : ℕ, j < n ∧ ((j : ZMod n), (0 : Fin 2)) ∉ S ∧ ((j : ZMod n), (1 : Fin 2)) ∉ S :=
      ⟨i.val, ZMod.val_lt i, by rwa [ZMod.natCast_zmod_val], by rwa [ZMod.natCast_zmod_val]⟩
    dsimp only [firstEmpty]
    rw [dif_pos hex]
    exact (Nat.find_spec hex).2
  have hfirst_flip : ∀ (k : Fin n) (S : Set (ZMod n × Fin 2)),
      firstEmpty (flipAfter n k '' S) = firstEmpty S := by
    intro k S
    dsimp only [firstEmpty]
    have hpred : (fun j : ℕ => j < n ∧ ((j : ZMod n), (0 : Fin 2)) ∉ flipAfter n k '' S ∧
        ((j : ZMod n), (1 : Fin 2)) ∉ flipAfter n k '' S) =
        (fun j : ℕ => j < n ∧ ((j : ZMod n), (0 : Fin 2)) ∉ S ∧ ((j : ZMod n), (1 : Fin 2)) ∉ S) := by
      ext j
      exact and_congr_right fun _ => flipAfter_empty_rung_iff k S (j : ZMod n)
    simp only [hpred]
  let Φ : Set (ZMod n × Fin 2) → Set (ZMod n × Fin 2) := fun S =>
    flipAfter n (firstEmpty S) '' S
  have hΦ_invol : ∀ S, Φ (Φ S) = S := by
    intro S
    dsimp only [Φ]
    rw [hfirst_flip]
    ext p
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      rwa [flipAfter_invol]
    · intro hp
      exact ⟨flipAfter n (firstEmpty S) p, ⟨p, hp, rfl⟩, flipAfter_invol _ _ _⟩
  have hΦ_maps : ∀ S, S ∈ A → Φ S ∈ B := by
    intro S ⟨hS, hnot⟩
    have h0 : S ≠ railSet n 0 := fun h => hnot (Or.inl h)
    have h1 : S ≠ railSet n 1 := fun h => hnot (Or.inr h)
    have hempty := prism_nonrail_hasEmptyRung hn hS h0 h1
    have hspec := hfirst_spec S hempty
    have htw := (twist_empty_rung_iff hn ((firstEmpty S).val : ZMod n) hspec.1 hspec.2).mp hS
    exact (mem_cyclicCuts_image_iso (flipAfterIso n hn (firstEmpty S)) S).mpr htw
  have hΦ_maps_back : ∀ S, S ∈ B → Φ S ∈ A := by
    intro S hS
    have hempty := moebius_hasEmptyRung hn hS
    have hspec := hfirst_spec S hempty
    have htw : Φ S ∈ cyclicCuts (twistedPrism n ((firstEmpty S).val : ZMod n)) := by
      have h1 := (mem_cyclicCuts_image_iso (flipAfterIso n hn (firstEmpty S)) (Φ S)).mp
      have hΦΦ : flipAfter n (firstEmpty S) '' Φ S = S := by
        have := hΦ_invol S
        dsimp only [Φ] at this ⊢
        rwa [hfirst_flip] at this
      exact h1 (hΦΦ.symm ▸ hS)
    have hspec' := (flipAfter_empty_rung_iff (firstEmpty S) S
      ((firstEmpty S).val : ZMod n)).mpr hspec
    have hpr := (twist_empty_rung_iff hn ((firstEmpty S).val : ZMod n) hspec'.1 hspec'.2).mpr htw
    refine ⟨hpr, ?_⟩
    rintro (h0 | h1)
    · dsimp only [Φ] at h0
      exact hspec'.1 (by rw [h0]; rfl)
    · have h1' : flipAfter n (firstEmpty S) '' S = railSet n 1 := h1
      exact hspec'.2 (by rw [h1']; rfl)
  have hImg : Φ '' A = B := by
    ext T
    constructor
    · rintro ⟨S, hS, rfl⟩; exact hΦ_maps S hS
    · intro hT; exact ⟨Φ T, hΦ_maps_back T hT, hΦ_invol T⟩
  rw [← hImg]
  refine (Set.ncard_image_of_injective A ?_).symm
  intro S₁ S₂ h
  have := congrArg Φ h
  rwa [hΦ_invol, hΦ_invol] at this

end OMA.A378312

theorem OMA.solution : type_of% @OMA.S_oeis_a378312.main := by
  intro n hn
  simp only [OMA.S_oeis_a378312.cyclicCutCount]
  change (OMA.A378312.cyclicCuts (OMA.S_oeis_a378312.moebius n)).ncard / 2 =
    (OMA.A378312.cyclicCuts (OMA.S_oeis_a378312.prism n)).ncard / 2 - 1
  rw [OMA.A378312.ncard_cyclicCuts_eq hn]
  omega
