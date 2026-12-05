import FormalConjectures.Other.VCDimConvex

/-!
# Infinite convex shattering in `ℝ³`

We prove `VCDimConvex.exists_infinite_convex_r3_shatters`: there exist an infinite set `A ⊆ ℝ³`
and a convex set `C ⊆ ℝ³` such that the translate family `{t +ᵥ C | t : ℝ³}` shatters `A`.

## Proof outline
1. Fix a bijection `e : Set ℕ ≃ ℝ` (since `|Set ℕ| = 2^ℵ₀ = |ℝ|`).
2. Let `Kopen = { p : ℝ³ | (p 0)^2 + (p 1)^2 < p 2 }` be the strict epigraph of the paraboloid,
   `A = { (0, k, k^2) | k : ℕ }`, and
   `E = { (e S, k, (e S)^2 + k^2) | S : Set ℕ, k ∈ S }` on the boundary of the paraboloid.
3. Put `C = Kopen ∪ E`. By strict convexity of `(x, y) ↦ x^2 + y^2`, every open line segment
   between two distinct points of `C` lies strictly in `Kopen ⊆ C`, so `C` is convex.
4. For any `B ⊆ A`, let `S = { k | (0, k, k^2) ∈ B }` and `t = (-e S, 0, -(e S)^2)`. Then for each
   `k : ℕ`, `(0, k, k^2) - t = (e S, k, (e S)^2 + k^2)` lies on the paraboloid boundary, so it
   belongs to `C` if and only if it belongs to `E`, which by injectivity of `e` holds if and only
   if `k ∈ S`, i.e., `(0, k, k^2) ∈ B`. Thus `A ∩ (t +ᵥ C) = B`.
-/

-- Problem: VCₙ dimension of convex sets in ℝⁿ, ℝⁿ⁺¹, ℝⁿ⁺² — exists infinite convex r3 shatters
-- Upstream: formal-conjectures FormalConjectures/Other/VCDimConvex.lean:47 (declaration VCDimConvex.exists_infinite_convex_r3_shatters)
-- Credit: @TheWaler (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open VCDimConvex
open scoped EuclideanGeometry Pointwise

theorem OMA.solution : type_of% @VCDimConvex.exists_infinite_convex_r3_shatters := by
  obtain ⟨e⟩ : Nonempty (Set ℕ ≃ ℝ) :=
    Cardinal.eq.mp (by rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0, Cardinal.mk_real])
  let a (k : ℕ) : ℝ³ := !₂[0, (k : ℝ), (k : ℝ) ^ 2]
  let E : Set ℝ³ := {p | ∃ (S : Set ℕ) (k : ℕ), k ∈ S ∧ p = !₂[e S, (k : ℝ), e S ^ 2 + (k : ℝ) ^ 2]}
  let C : Set ℝ³ := {p | p 0 ^ 2 + p 1 ^ 2 < p 2} ∪ E
  refine ⟨Set.range a, C, ?_, ?_, ?_⟩
  · refine Set.infinite_range_of_injective fun k l h => ?_
    simpa [a] using congr_arg (· 1) h
  · have hf : ∀ p ∈ C, p 0 ^ 2 + p 1 ^ 2 ≤ p 2 := by
      rintro p (h | ⟨S, k, -, rfl⟩)
      exacts [h.le, by simp]
    intro p hp q hq s t hs ht hst
    obtain rfl : t = 1 - s := by linarith
    rcases hs.eq_or_lt with rfl | hs'
    · simpa using hq
    rcases ht.eq_or_lt with ht0 | ht'
    · obtain rfl : s = 1 := by linarith
      simpa using hp
    by_cases hpq : p = q
    · subst hpq
      simpa [← add_smul] using hp
    have h1 := hf p hp
    have h2 := hf q hq
    have : p 0 ^ 2 + p 1 ^ 2 < p 2 ∨ q 0 ^ 2 + q 1 ^ 2 < q 2 ∨
        0 < (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
      by_contra! h
      refine hpq ?_
      ext i
      have h3 : p 0 = q 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
      have h4 : p 1 = q 1 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
      fin_cases i
      exacts [h3, h4, show p 2 = q 2 by rw [h3, h4] at h1 h; linarith [h.1, h.2.1]]
    left
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have c1 := mul_nonneg hs (sub_nonneg.2 h1)
    have c2 := mul_nonneg ht (sub_nonneg.2 h2)
    have c3 := mul_nonneg (mul_nonneg hs ht) (add_nonneg (sq_nonneg (p 0 - q 0)) (sq_nonneg (p 1 - q 1)))
    rcases this with h | h | h
    · nlinarith [mul_pos hs' (sub_pos.2 h)]
    · nlinarith [mul_pos ht' (sub_pos.2 h)]
    · nlinarith [mul_pos (mul_pos hs' ht') h]
  · intro B hBA
    let S : Set ℕ := {k | a k ∈ B}
    let t : ℝ³ := !₂[-e S, 0, -e S ^ 2]
    have key (k : ℕ) : a k ∈ t +ᵥ C ↔ k ∈ S := by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem]
      have : -t +ᵥ a k = !₂[e S, (k : ℝ), e S ^ 2 + (k : ℝ) ^ 2] := by
        ext i; fin_cases i <;> simp [a, t]
      rw [this]
      simp [C, E, e.injective.eq_iff]
    refine ⟨t +ᵥ C, ⟨_, rfl⟩, Set.ext fun x => ⟨fun ⟨⟨k, hk⟩, h⟩ => ?_, fun h => ?_⟩⟩
    · subst hk; exact (key k).1 h
    · obtain ⟨k, rfl⟩ := hBA h
      exact ⟨⟨k, rfl⟩, (key k).2 h⟩
