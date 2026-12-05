import FormalConjectures.ErdosProblems.«787»
import Mathlib.Algebra.Module.Submodule.Union

/-! Finite real sets admit integer models for their two-term additive relations. -/

open Erdos787 Finset

lemma M (A : Finset ℝ) : ∃ F : ℝ → ℤ, Set.InjOn F A ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, F a + F b = F c ↔ a + b = c := by
  classical
  let S := (A ×ˢ A).image (fun x => x.1 - x.2) ∪ (A ×ˢ A ×ˢ A).image (fun x => x.1 + x.2.1 - x.2.2)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun v : S.erase 0 => (v : ℝ)) fun v => (mem_erase.1 v.2).1
  obtain ⟨d, hdn, hdv⟩ : ∃ d : ℕ, 0 < d ∧ ∀ a ∈ A, (f a).den ∣ d :=
    ⟨∏ a ∈ A, (f a).den, prod_pos fun a _ => (f a).pos, fun a ha => dvd_prod_of_mem (fun x => (f x).den) ha⟩
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast hdn.ne'
  have hF : ∀ a ∈ A, ((⌊(d : ℚ) * f a⌋ : ℤ) : ℚ) = d * f a := fun a ha => by
    obtain ⟨k, hk⟩ := hdv a ha
    have : (d : ℚ) * f a = ((k * (f a).num : ℤ) : ℚ) := by
      rw [hk]; push_cast; linear_combination (k : ℚ) * Rat.mul_den_eq_num (f a)
    rw [this, Int.floor_intCast]
  refine ⟨fun a => ⌊(d : ℚ) * f a⌋, fun a ha b hb h => ?_, fun a ha b hb c hc => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hab
    refine hf ⟨a - b, mem_erase.2 ⟨sub_ne_zero.2 hab, mem_union_left _ (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩)⟩⟩ ?_
    rw [map_sub]
    exact sub_eq_zero.2 (mul_left_cancel₀ hd (by rw [← hF a ha, ← hF b hb]; exact congrArg _ h))
  · by_contra hne
    refine hf ⟨a + b - c, mem_erase.2 ⟨sub_ne_zero.2 hne, mem_union_right _ (mem_image.2 ⟨(a, b, c),
      mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc⟩⟩, rfl⟩)⟩⟩ ?_
    rw [map_sub, map_add]
    exact sub_eq_zero.2 (mul_left_cancel₀ hd (by
      rw [mul_add, ← hF a ha, ← hF b hb, ← hF c hc]; exact_mod_cast h))
  · subst h
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hF a ha, hF b hb, hF _ hc, map_add, mul_add]

lemma Bd (G : Type*) [Add G] [DecidableEq G] [Infinite G] (n : ℕ) :
    BddAbove {m : ℕ | ∀ A : Finset G, A.card = n →
      ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A} :=
  ⟨n, fun m hm => by
    obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq G n
    obtain ⟨B, hB, h, _⟩ := hm A hA
    exact h.trans ((card_le_card hB).trans_eq hA)⟩

lemma Att (G : Type*) [Add G] [DecidableEq G] [Infinite G] (n : ℕ) :
    ∀ A : Finset G, A.card = n →
      ∃ B ⊆ A, g G n ≤ B.card ∧ Disjoint B.restrictedSumset A :=
  Nat.sSup_mem ⟨0, fun A _ => ⟨∅, empty_subset _, Nat.zero_le _, by simp [restrictedSumset]⟩⟩ (Bd G n)

lemma Pb {G H : Type*} [Add G] [Add H] [DecidableEq G] [DecidableEq H]
    (A : Finset G) (f : G → H) (hf : Set.InjOn f A)
    (hadd : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, f a + f b = f c ↔ a + b = c)
    (C : Finset H) (hC : C ⊆ A.image f) (hfree : Disjoint C.restrictedSumset (A.image f)) :
    ∃ B ⊆ A, C.card = B.card ∧ Disjoint B.restrictedSumset A := by
  refine ⟨A.filter (f · ∈ C), filter_subset _ _, ?_, ?_⟩
  · rw [← card_image_of_injOn (hf.mono (coe_subset.2 (filter_subset _ _)))]
    congr 1; ext c
    exact ⟨fun h => by obtain ⟨a, ha, rfl⟩ := mem_image.1 (hC h); exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, h⟩, rfl⟩,
      fun h => by obtain ⟨a, ha, rfl⟩ := mem_image.1 h; exact (mem_filter.1 ha).2⟩
  · rw [disjoint_restrictedSumset_iff]
    intro a ha b hb hne hs
    rw [mem_filter] at ha hb
    exact (disjoint_restrictedSumset_iff _ _).1 hfree _ ha.2 _ hb.2 (fun h => hne (hf ha.1 hb.1 h))
      (mem_image.2 ⟨a + b, hs, ((hadd _ ha.1 _ hb.1 _ hs).2 rfl).symm⟩)

theorem OMA.solution : type_of% @Erdos787.erdos_787.variants.integers := by
  intro n
  refine le_antisymm (le_g fun A hA => ?_) (le_csSup (Bd ℤ n) fun A hA => ?_)
  · obtain ⟨f, hi, ha⟩ := M A
    obtain ⟨C, hC, hc, hfr⟩ := Att ℤ n (A.image f) ((card_image_of_injOn hi).trans hA)
    obtain ⟨B, hB, e, hB'⟩ := Pb A f hi ha C hC hfr
    exact ⟨B, hB, hc.trans_eq e, hB'⟩
  · have hi : Set.InjOn (Int.cast : ℤ → ℝ) A := Int.cast_injective.injOn
    obtain ⟨C, hC, hc, hfr⟩ := Att ℝ n (A.image Int.cast) ((card_image_of_injOn hi).trans hA)
    obtain ⟨B, hB, e, hB'⟩ := Pb A Int.cast hi (fun a _ b _ c _ => by norm_cast) C hC hfr
    exact ⟨B, hB, hc.trans_eq e, hB'⟩
