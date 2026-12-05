import FormalConjectures.Wikipedia.OhbaConjecture

open Finset

-- Problem: Ohba's conjecture (2002; proved by Noel, Reed and Wu 2015) — erdos rubin taylor
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/OhbaConjecture.lean:74 (declaration OhbaConjecture.ohba_conjecture.variants.erdos_rubin_taylor)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA

open Finset

lemma ert_aux {ι : Type} [DecidableEq ι] : ∀ (n : ℕ) (s : Finset ι), s.card = n →
    ∀ L : ι → Fin 2 → Finset ℕ, (∀ i ∈ s, ∀ a, n ≤ (L i a).card) →
    ∃ c : ι → Fin 2 → ℕ, (∀ i ∈ s, ∀ a, c i a ∈ L i a) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b, c i a ≠ c j b := by
  intro n
  induction n with
  | zero => intro s hs; simp [card_eq_zero.1 hs]
  | succ n ih =>
    intro s hs L hL
    by_cases hA : ∃ i ∈ s, ∃ x, x ∈ L i 0 ∧ x ∈ L i 1
    · obtain ⟨i, hi, x, hx0, hx1⟩ := hA
      obtain ⟨c, hc1, hc2⟩ := ih (s.erase i) (by rw [card_erase_of_mem hi, hs]; rfl)
        (fun j a => (L j a).erase x) (fun j hj a => by
          have := hL j (mem_of_mem_erase hj) a
          have := pred_card_le_card_erase (s := L j a) (a := x)
          omega)
      have e : ∀ j ∈ s, j ≠ i → j ∈ s.erase i := fun j hj h => mem_erase.2 ⟨h, hj⟩
      refine ⟨Function.update c i fun _ => x, fun j hj a => ?_, fun j hj l hl hjl a b => ?_⟩
      · obtain rfl | h := eq_or_ne j i
        · fin_cases a <;> simpa
        · simpa [h] using mem_of_mem_erase (hc1 j (e j hj h) a)
      · rcases eq_or_ne j i with h | hji <;> rcases eq_or_ne l i with h' | hli
        · exact absurd (h.trans h'.symm) hjl
        · simpa [h, hli] using (ne_of_mem_erase (hc1 l (e l hl hli) b)).symm
        · simpa [h', hji] using ne_of_mem_erase (hc1 j (e j hj hji) a)
        · simpa [hji, hli] using hc2 j (e j hj hji) l (e l hl hli) hjl a b
    · push Not at hA
      have hall := (all_card_le_biUnion_card_iff_exists_injective
        (fun v : {i // i ∈ s} × Fin 2 => L v.1.1 v.2)).mp ?_
      · obtain ⟨f, hf, hfm⟩ := hall
        refine ⟨fun i a => if h : i ∈ s then f (⟨i, h⟩, a) else 0, fun i hi a => ?_,
          fun i hi j hj hij a b h => ?_⟩
        · simpa [hi] using hfm (⟨i, hi⟩, a)
        · simp only [dif_pos hi, dif_pos hj] at h
          exact hij (by simpa using congrArg (fun v => v.1.1) (hf h))
      · intro S
        by_cases hS : ∃ i : {i // i ∈ s}, (i, (0 : Fin 2)) ∈ S ∧ (i, (1 : Fin 2)) ∈ S
        · obtain ⟨i, h0, h1⟩ := hS
          have h1' := card_le_card (union_subset (subset_biUnion_of_mem (fun v : {i // i ∈ s} × Fin 2 => L v.1.1 v.2) h0) (subset_biUnion_of_mem _ h1))
          rw [card_union_of_disjoint (disjoint_left.2 fun x h0 h1 => hA i.1 i.2 x h0 h1)] at h1'
          have := card_le_univ S
          have := hL i.1 i.2 0
          have := hL i.1 i.2 1
          simp [hs] at *
          omega
        · push Not at hS
          rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
          · simp
          · have h1 := card_le_card (subset_biUnion_of_mem (fun v : {i // i ∈ s} × Fin 2 => L v.1.1 v.2) hv)
            have hinj : Set.InjOn (Prod.fst : {i // i ∈ s} × Fin 2 → {i // i ∈ s}) S := by
              rintro ⟨i, a⟩ ha ⟨j, b⟩ hb h
              simp only at h
              subst h
              have hi := hS i
              fin_cases a <;> fin_cases b <;> simp_all
            have := (card_image_of_injOn hinj).symm.le.trans (card_le_univ (S.image Prod.fst))
            have := hL v.1.1 v.1.2 v.2
            simp [hs] at *
            omega

end OMA

theorem OMA.solution : type_of% @OhbaConjecture.ohba_conjecture.variants.erdos_rubin_taylor := by
  intro k L hL
  obtain ⟨c, hc1, hc2⟩ := OMA.ert_aux k (univ : Finset (Fin k)) (by simp)
    (fun i a => L ⟨i, a⟩) (fun i _ a => (hL ⟨i, a⟩).ge)
  refine ⟨fun v => c v.1 v.2, fun v => hc1 v.1 (mem_univ _) v.2, ?_⟩
  intro u v huv
  exact hc2 u.1 (mem_univ _) v.1 (mem_univ _) huv u.2 v.2
