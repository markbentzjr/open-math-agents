import FormalConjectures.ErdosProblems.«593»

/-! # Erdos Problem 593: obligatory implies two-colorable -/

namespace TupleShift593

open Cardinal Set

def S {B : Type} [LinearOrder B] (n : ℕ) (u v : List B) : Prop :=
  ∃ x l y, l.length = n ∧ (x :: (l ++ [y])).Pairwise (· < ·) ∧ u = x :: l ∧ v = l ++ [y]

lemma eq_step (n : ℕ) (C : Type) : ∃ (B : Type) (_ : LinearOrder B),
    ∀ c : List B → C, ∃ u v, S n u v ∧ c u = c v := by
  induction n generalizing C with
  | zero =>
    let B := (Order.succ (#C)).ord.ToType
    refine ⟨B, inferInstance, fun c => ?_⟩
    have hn : ¬ Function.Injective (fun x : B => c [x]) := fun hi => by
      have h := Cardinal.mk_le_of_injective hi
      change #(Order.succ (#C)).ord.ToType ≤ #C at h; simp at h
    rw [Function.Injective] at hn; push Not at hn
    obtain ⟨x, y, he, hne⟩ := hn
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨[x], [y], ⟨x, [], y, rfl, by simpa using h, rfl, rfl⟩, he⟩
    · exact ⟨[y], [x], ⟨y, [], x, rfl, by simpa using h, rfl, rfl⟩, he.symm⟩
  | succ n ih =>
    obtain ⟨B, inst, hB⟩ := ih (Set C)
    refine ⟨B, inst, fun c => ?_⟩
    let g (u : List B) : Set C := {a | ∃ z, (∀ b ∈ u, b < z) ∧ c (u ++ [z]) = a}
    obtain ⟨_, _, ⟨x, l, y, hl, hxy, rfl, rfl⟩, he⟩ := hB g
    have hlast : ∀ b ∈ x :: l, b < y := fun b hb =>
      (List.pairwise_append.mp (show ((x :: l) ++ [y]).Pairwise (· < ·) from hxy)).2.2 b hb y (by simp)
    have hm : c ((x :: l) ++ [y]) ∈ g (x :: l) := ⟨y, hlast, rfl⟩
    rw [he] at hm; obtain ⟨z, hz, hez⟩ := hm
    refine ⟨_, _, ⟨x, l ++ [y], z, by simp [hl], ?_, rfl, rfl⟩, hez.symm⟩
    exact List.pairwise_append.mpr ⟨hxy, by simp, fun u hu v hv => by
      rw [List.mem_singleton] at hv; subst hv
      rcases List.mem_cons.mp hu with rfl | h
      · exact (hlast u (by simp)).trans (hz y (by simp))
      · exact hz _ h⟩

lemma hd_lt {B : Type} [LinearOrder B] {n u v} (h : @S B _ n u v) (d : B) :
    u.headD d < v.headD d := by
  obtain ⟨x, l, y, _, hp, rfl, rfl⟩ := h
  cases l <;> simpa using (List.pairwise_cons.mp hp).1 _ (by simp)

def H3 (B : Type) [LinearOrder B] (n : ℕ) : UniformHypergraph (List B) 3 where
  vertexSet := Set.univ
  edgeSet := {e | ∃ a b c, S n a b ∧ S n b c ∧ e = {a, b, c}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _
  vertexSet_eq_univ := rfl
  uniform := by
    rintro _ ⟨a, b, c, hab, hbc, rfl⟩
    rcases hab with ⟨d, hd⟩
    have h₁ := hd_lt ⟨d, hd⟩ d; have h₂ := hd_lt hbc d; have h₃ := h₁.trans h₂
    have ab : a ≠ b := fun h => h₁.ne (congrArg (·.headD d) h)
    have ac : a ≠ c := fun h => h₃.ne (congrArg (·.headD d) h)
    have bc : b ≠ c := fun h => h₂.ne (congrArg (·.headD d) h)
    norm_num [Set.encard_insert_of_notMem, ab, ac, bc]

end TupleShift593

theorem OMA.solution : type_of% @Erdos593.erdos_593.variants.obligatory_implies_two_colorable := by
  classical
  intro W _ F ho
  open Cardinal TupleShift593 in
  obtain ⟨B, inst, hm⟩ := eq_step (Fintype.card W + 1) (ℕ × Bool)
  have hχ : ℵ₀ < (H3 B (Fintype.card W + 1)).chromaticCardinal := by
    let H := H3 B (Fintype.card W + 1)
    by_contra! hle
    obtain ⟨C, hC, f, hf⟩ := csInf_mem (s := {κ : Cardinal.{0} | ∃ C : Type, #C = κ ∧ ∃ f : List B → C, H.IsProperColoring f})
      ⟨_, List B, rfl, id, H.isProperColoring_of_injective (by decide) Function.injective_id⟩
    have : Countable C := Cardinal.mk_le_aleph0_iff.mp (hC.trans_le hle)
    obtain ⟨j, hj⟩ := Countable.exists_injective_nat C
    let seen (v : List B) : Prop := ∃ u, S (Fintype.card W + 1) u v ∧ f u = f v
    obtain ⟨v, w, hvw, he⟩ := hm fun v => (j (f v), decide (seen v))
    have hfw : f v = f w := hj (congrArg Prod.fst he)
    have hw : seen w := ⟨v, hvw, hfw⟩
    obtain ⟨u, huv, hfu⟩ : seen v := by simpa [hw] using congrArg Prod.snd he
    obtain ⟨a, ha, b, hb, hab⟩ := hf _ ⟨u, v, w, huv, hvw, rfl⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
  obtain ⟨f, _, hf⟩ := ho _ (H3 B _) hχ
  let heads := Finset.univ.image fun w : W => (f w).head?
  let miss (b : B) := decide (some b ∉ heads)
  refine ⟨fun a => ⟨(f a).findIdx miss % 2, Nat.mod_lt _ (by decide)⟩, fun e he => ?_⟩
  obtain ⟨a, b, _, hab, _, heq⟩ := hf (show f '' e ∈ (F.toHypergraph.image f).edgeSet from ⟨e, he, rfl⟩)
  obtain ⟨x, hx, hfx⟩ : a ∈ f '' e := heq.symm ▸ Set.mem_insert _ _
  obtain ⟨y, hy, hfy⟩ : b ∈ f '' e := heq.symm ▸ (by simp)
  refine ⟨x, hx, y, hy, fun hc => ?_⟩
  rcases (hfx ▸ hfy ▸ hab : S (Fintype.card W + 1) (f x) (f y)) with ⟨q, l, r, hl, hp, hxa, hyb⟩
  have hnod : l.Nodup := ((List.pairwise_append.mp (List.pairwise_cons.mp hp).2).1).imp ne_of_lt
  have hex : ∃ z ∈ l, some z ∉ heads := by
    by_contra! h
    have hcard := Finset.card_le_card_of_injOn (s := l.toFinset) (t := heads) some
      (fun z hz => h z (by simpa using hz)) (fun _ _ _ _ eq => Option.some.inj eq)
    rw [List.toFinset_card_of_nodup hnod, hl] at hcard
    have hle : heads.card ≤ Fintype.card W := Finset.card_image_le.trans_eq Finset.card_univ
    omega
  obtain ⟨z, hz, hz'⟩ := hex
  have hidx : l.findIdx miss < l.length := List.findIdx_lt_length_of_exists ⟨z, hz, by simp [miss, hz']⟩
  have hq : miss q = false := by simp [miss, heads]; exact ⟨x, by simp [hxa]⟩
  have eq : (f x).findIdx miss % 2 = (f y).findIdx miss % 2 := congrArg Fin.val hc
  rw [hxa, hyb, List.findIdx_cons, List.findIdx_append] at eq
  simp only [hq, Bool.cond_false, hidx, if_true] at eq; omega
