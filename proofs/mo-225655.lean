import OMAStatements.S_mo_225655
import Mathlib

-- Problem: MO 225655, infinite distributivity for positive reals (disproof).
-- Upstream: formal-conjectures statements/mo-225655.lean:0 (declaration OMA.S_mo_225655.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Both readings fail because an infinite product of factors at most 1/2 has limit 0.
For two choices per row take `a i k = 1/2`: every row sums to 1, so the product of the row sums
is 1, but every choice product is 0, so the sum over choices is 0. For countably many choices take
`a i k = 1/2/2^k` (rows sum to 1); again every choice product is 0. -/

namespace MO225655Aux

open OMA.S_mo_225655 Filter Topology

theorem prod_tend0 (f : ℕ → ℝ) (h0 : ∀ i, 0 < f i) (h1 : ∀ i, f i ≤ 1 / 2) : HasProd f 0 := by
  show Tendsto (fun s : Finset ℕ => ∏ b ∈ s, f b) atTop (𝓝 0)
  rw [tendsto_order]
  refine ⟨fun a' ha' => Eventually.of_forall
    (fun s => lt_of_lt_of_le ha' (Finset.prod_nonneg (fun i _ => (h0 i).le))), fun a' ha' => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ha' (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (Finset.range N)] with s hs
  have hcard : N ≤ s.card := by simpa using Finset.card_le_card hs
  calc ∏ i ∈ s, f i ≤ ∏ i ∈ s, (1 / 2 : ℝ) :=
        Finset.prod_le_prod (fun i _ => (h0 i).le) (fun i _ => h1 i)
    _ = (1 / 2) ^ s.card := Finset.prod_const _
    _ = (1 / 2) ^ N * (1 / 2) ^ (s.card - N) := by rw [← pow_add, Nat.add_sub_cancel' hcard]
    _ ≤ (1 / 2) ^ N * 1 := by
        gcongr
        exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = (1 / 2) ^ N := mul_one _
    _ < a' := hN

theorem not_fin2 : ¬ distributes (Fin 2) := by
  intro h
  have hs : HasSum (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 := by
    convert hasSum_fintype (fun _ : Fin 2 => (1 / 2 : ℝ)) using 1
    norm_num
  have := h (fun _ _ => 1 / 2) (fun _ => 1) (fun _ => 0) 1 0 (fun _ _ => by norm_num)
    (fun _ => hs) (fun _ => prod_tend0 _ (fun _ => by norm_num) (fun _ => le_rfl))
    hasProd_one hasSum_zero
  norm_num at this

theorem not_nat : ¬ distributes ℕ := by
  intro h
  have := h (fun _ k => 1 / 2 / 2 ^ k) (fun _ => 1) (fun _ => 0) 1 0
    (fun _ _ => by positivity) (fun _ => hasSum_geometric_two' 1)
    (fun c => prod_tend0 _ (fun _ => by positivity)
      (fun i => div_le_self (by norm_num) (one_le_pow₀ (by norm_num))))
    hasProd_one hasSum_zero
  norm_num at this

theorem refute : ¬ (distributes ℕ ∨ (∀ m : ℕ, distributes (Fin m))) := by
  rintro (h | h)
  · exact not_nat h
  · exact not_fin2 (h 2)

end MO225655Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225655.main) := MO225655Aux.refute
