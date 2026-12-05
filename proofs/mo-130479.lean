import OMAStatements.S_mo_130479
import Mathlib

/-!
Proof for MathOverflow 130479, following the question's own argument. For `v = e_j - e_i` and
`0 < ε < x_i` the point `x + ε v` is feasible, and
`f(x + ε v) = f(x) + ε (∑_{N(j)} x_k - ∑_{N(i)} x_k) + ε² f(v)`. If the bracket were positive this
would exceed `f(x)` for all small `ε > 0`, contradicting local maximality.
-/

namespace OMA.P130479

open OMA.S_mo_130479 Filter Topology

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma expand (x v : Fin n → ℝ) (ε : ℝ) :
    f G (x + ε • v) = f G x +
      ε * ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * v a * x b + ε ^ 2 * f G v := by
  have hs : ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * x a * v b =
      ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * v a * x b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e : (if G.Adj b a then (1 : ℝ) else 0) = if G.Adj a b then 1 else 0 := by
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (G.adj_symm h1) h2
      · exact absurd (G.adj_symm h2) h1
      · rfl
    rw [e]; ring
  have h : ∀ a b, (if G.Adj a b then (1 : ℝ) else 0) * (x a + ε * v a) * (x b + ε * v b) =
      (if G.Adj a b then (1 : ℝ) else 0) * x a * x b +
        ε * ((if G.Adj a b then (1 : ℝ) else 0) * x a * v b) +
        ε * ((if G.Adj a b then (1 : ℝ) else 0) * v a * x b) +
        ε ^ 2 * ((if G.Adj a b then (1 : ℝ) else 0) * v a * v b) := by
    intro a b; ring
  simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hs]; ring

lemma lin (x : Fin n → ℝ) (i j : Fin n) :
    ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) *
        ((if a = j then 1 else 0) - (if a = i then 1 else 0)) * x b =
      nbSum G x j - nbSum G x i := by
  have h : ∀ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) *
        ((if a = j then 1 else 0) - (if a = i then 1 else 0)) * x b =
      (if a = j then 1 else 0) * nbSum G x a - (if a = i then 1 else 0) * nbSum G x a := by
    intro a
    rw [← sub_mul, nbSum, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun a _ => h a)]
  simp only [Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma key (x : Fin n → ℝ) (hxs : x ∈ simplex n) (hx : IsLocalMaxOn (f G) (simplex n) x)
    (i j : Fin n) (hi : 0 < x i) : nbSum G x j ≤ nbSum G x i := by
  by_cases hij : i = j
  · subst hij; exact le_rfl
  set v : Fin n → ℝ := fun a => (if a = j then 1 else 0) - (if a = i then 1 else 0) with hv
  have hmem : ∀ ε ∈ Set.Ioo (0 : ℝ) (x i), x + ε • v ∈ simplex n := by
    rintro ε ⟨h0, h1⟩
    refine ⟨fun a => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv]
      have := hxs.1 a
      by_cases ha : a = i
      · subst ha; simp only [if_neg hij, eq_self_iff_true, if_true, ite_true]; linarith
      · simp only [if_neg ha]; split_ifs <;> nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        hxs.2]
      ring
  have ht : Tendsto (fun ε : ℝ => x + ε • v) (𝓝[>] 0) (𝓝[simplex n] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous fun ε : ℝ => x + ε • v := continuous_const.add (continuous_id.smul continuous_const)
      simpa using this.tendsto 0
    · filter_upwards [Ioo_mem_nhdsGT hi] with ε hε using hmem ε hε
  have hev := ht.eventually hx
  by_contra hlt
  push_neg at hlt
  set d := nbSum G x j - nbSum G x i
  set c := f G v
  have hd : 0 < d := by simp only [d]; linarith
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε * d + ε ^ 2 * c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < d / (|c| + 1) by positivity)] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : -|c| ≤ c := neg_abs_le c
    nlinarith [abs_nonneg c, mul_pos h0 h0]
  obtain ⟨ε, h1, h2⟩ := (hev.and hpos).exists
  rw [expand, hv, lin] at h1
  linarith

theorem solution' : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ),
      x ∈ simplex n → IsLocalMaxOn (f G) (simplex n) x →
        (∀ i j, 0 < x i → nbSum G x j ≤ nbSum G x i) ∧
          (∀ i j, 0 < x i → 0 < x j → nbSum G x i = nbSum G x j) := by
  intro n G _ x hxs hx
  exact ⟨fun i j hi => key G x hxs hx i j hi,
    fun i j hi hj => le_antisymm (key G x hxs hx j i hj) (key G x hxs hx i j hi)⟩

end OMA.P130479

theorem OMA.solution : type_of% @OMA.S_mo_130479.main := OMA.P130479.solution'
