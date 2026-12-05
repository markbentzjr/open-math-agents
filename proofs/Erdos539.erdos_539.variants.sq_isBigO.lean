import FormalConjectures.ErdosProblems.«539»

/-! For n ≥ 2 a positive anchor exists; equality of two cofactor pairs
then implies equality by cross-multiplication and cancellation.
Original formalization by @Genbox (#565); previous revisions by @Witek-ops,
@rodolfoquint, @jakearlen879 and @jacklarmer. SPDX-License-Identifier: Apache-2.0. -/

open Filter Finset Erdos539

theorem OMA.solution : type_of% @Erdos539.erdos_539.variants.sq_isBigO := by
  refine .of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
  apply Nat.le_of_ceil_le
  apply le_csSup
  · exact ⟨n * n, fun m hm => (hm (range n) (card_range n)).trans (card_image_le.trans (by simp))⟩
  · intro A hA
    obtain ⟨a, ha, ha0⟩ := exists_mem_ne (s := A) (by omega) 0
    have haP := Nat.pos_of_ne_zero ha0
    let C := (A ×ˢ A).image fun (a, b) ↦ a / a.gcd b
    rw [Nat.ceil_le, Real.sqrt_le_left (by positivity)]
    have hc : #A ≤ #(C ×ˢ C) := by
      refine card_le_card_of_injOn (fun b => (a / a.gcd b, b / b.gcd a))
        (fun b hb => mk_mem_product (mem_image_of_mem _ (mk_mem_product ha hb))
          (mem_image_of_mem _ (mk_mem_product hb ha))) fun x _ y _ h => ?_
      have hcross (b) : a * (b / b.gcd a) = b * (a / a.gcd b) := by
        simp only [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]
        rw [Nat.gcd_comm b a, mul_comm a b]
      have hc0 : 0 < a / a.gcd x := Nat.div_pos (Nat.gcd_le_left _ haP) (by positivity)
      apply Nat.eq_of_mul_eq_mul_right hc0
      obtain ⟨hf, hg⟩ := Prod.mk.inj h
      rw [← hcross x, hg, hcross y, hf]
    rw [card_product, hA, ← pow_two] at hc
    exact_mod_cast hc
