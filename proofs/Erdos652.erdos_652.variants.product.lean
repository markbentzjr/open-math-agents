import FormalConjectures.ErdosProblems.«652»

open Finset
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos652.erdos_652.variants.product := by
  let : DecidableEq ℝ² := Classical.decEq _
  let : DecidableEq ℝ := Classical.decEq _
  refine ⟨1 / 4, by norm_num, fun P p hp q hq hpq => ?_⟩
  have hp' : p ∈ P.erase q := mem_erase.2 ⟨hpq, hp⟩
  have hq' : q ∈ P.erase p := mem_erase.2 ⟨hpq.symm, hq⟩
  have hcnt := card_le_mul_card_image_of_maps_to (s := (P.erase p).erase q)
    (t := (P.erase p).image (dist · p) ×ˢ (P.erase q).image (dist · q)) (f := fun x => (dist x p, dist x q))
    (fun x hx => by
      obtain ⟨hxq, hxp⟩ := mem_erase.1 hx
      exact mk_mem_product (mem_image_of_mem _ hxp)
        (mem_image_of_mem _ (mem_erase.2 ⟨hxq, (mem_erase.1 hxp).2⟩)))
    2 fun d _ => by
      by_contra h1
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (not_le.1 h1)
      simp only [mem_filter, Prod.ext_iff] at ha hb hc
      obtain h | h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        finrank_euclideanSpace_fin hpq hab ha.2.1 hb.2.1 hc.2.1 ha.2.2 hb.2.2 hc.2.2
      exacts [hac h.symm, hbc h.symm]
  rw [card_product, card_erase_of_mem hq', card_erase_of_mem hp] at hcnt
  change _ ≤ 2 * (distinctDistancesFrom P p * distinctDistancesFrom P q) at hcnt
  have : 0 < distinctDistancesFrom P p * distinctDistancesFrom P q :=
    Nat.mul_pos (card_pos.2 ⟨_, mem_image_of_mem _ hq'⟩) (card_pos.2 ⟨_, mem_image_of_mem _ hp'⟩)
  have := (Nat.cast_le (α := ℝ)).2 (by omega : P.card ≤ 4 * (distinctDistancesFrom P p * distinctDistancesFrom P q))
  push_cast at this
  linarith
