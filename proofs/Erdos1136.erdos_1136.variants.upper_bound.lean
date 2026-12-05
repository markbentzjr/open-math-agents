import FormalConjectures.ErdosProblems.«1136»

open Set Filter Finset

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.upper_bound := by
  classical
  intro A hA
  refine liminf_le_of_frequently_le (frequently_atTop.2 fun k => ⟨2^k+1, k.lt_two_pow_self.le.step, ?_⟩) (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
  have := card_le_card_of_injOn (s := {x ∈ range (2^k+1) | x ∈ A}) (t := {x ∈ range (2^k+1) | x ∉ A}) (2^k - ·)
    (fun x hx => by simp at hx ⊢; exact fun h => hA x hx.2 _ h k (by omega)) (fun x hx y hy h => by simp at hx hy h; omega)
  have := card_range (2^k+1) ▸ card_filter_add_card_filter_not (s := range (2^k+1)) (· ∈ A)
  have e : (A ∩ Set.Iio (2^k+1)).ncard = #{x ∈ range (2^k+1) | x ∈ A} := by rw [← ncard_coe_finset]; congr; ext; simp [and_comm]
  simp [partialDensity, e]
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ two_pos]
  norm_cast
  omega
