import OMAStatements.S_oeis_a363308
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Problem: A363308: Expansion of g.f. C(x*C(x)^3), where C(x) = 1 + x*C(x)^2 is the g.f. of the Catalan numbers (A000108).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The lemmas up to `odd_iff_zmod2_eq_one` are reused from the merged proof
proofs/oeis-a338633.lean on main (u0 = Sum_k x^(2^k) is the series over ZMod 2 with
u0 + u0^2 = x). Modulo 2, with c = C mod 2: c = 1 + x c^2, so c + x c^2 = 1, and u = x c satisfies
u + u^2 = x, hence u = u0. Applying the substitution to C = 1 + x C^2 gives F = 1 + y F^2 for
F = C(y), y = x C^3; and G = 1 + u satisfies the same equation mod 2, since
y (1 + u)^2 = x c (c (1 + x c))^2 = x c = u. As 1 - y (F + G) is a unit, F = G = 1 + u0 mod 2. -/

namespace OMA.P_oeis_a363308

open OMA.S_oeis_a363308

lemma zmod2_ps_two : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (PowerSeries.C (R := ZMod 2)), h, map_zero]

lemma zmod2_ps_add_self (f : PowerSeries (ZMod 2)) : f + f = 0 := by
  rw [← two_mul, zmod2_ps_two, zero_mul]

lemma zmod2_ps_sub (f g : PowerSeries (ZMod 2)) : f - g = f + g := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (zmod2_ps_add_self g)]

lemma zmod2_ps_add_sq (f g : PowerSeries (ZMod 2)) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  calc (f + g) ^ 2 = f ^ 2 + 2 * (f * g) + g ^ 2 := by ring
    _ = f ^ 2 + 0 * (f * g) + g ^ 2 := by rw [zmod2_ps_two]
    _ = f ^ 2 + g ^ 2 := by ring

lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if Even n then PowerSeries.coeff (n / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j f)]
  let t : ℕ → ZMod 2 := fun i => PowerSeries.coeff i f * PowerSeries.coeff (n - i) f
  have hsym : ∀ i ≤ n, t (n - i) = t i := by grind
  let L := (Finset.range (n + 1)).filter (fun i => i < n - i)
  let R := (Finset.range (n + 1)).filter (fun i => n - i < i)
  let M := (Finset.range (n + 1)).filter (fun i => i = n - i)
  have hpart : Finset.range (n + 1) = L ∪ (R ∪ M) := by grind
  have hd1 : Disjoint L (R ∪ M) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [L, R, M, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint R M := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [R, M, Finset.mem_filter] at h1 h2; omega
  have hLR : ∑ i ∈ L, t i = ∑ i ∈ R, t i := by
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · grind
    · grind
    · intro j hj; simp only [L, R, Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨n - j, ⟨by omega, by omega⟩, by omega⟩
    · grind
  change ∑ i ∈ Finset.range (n + 1), t i = _
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, hLR, ← add_assoc]
  have hadd2 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [hadd2, zero_add]
  by_cases hev : Even n
  · rw [if_pos hev]
    have hM : M = {n / 2} := by grind
    rw [hM, Finset.sum_singleton]
    dsimp only [t]
    have hsub : n - n / 2 = n / 2 := by rcases hev with ⟨m, rfl⟩; omega
    rw [hsub]
    have hsq : ∀ x : ZMod 2, x * x = x := by decide
    exact hsq _
  · rw [if_neg hev]
    have hM : M = ∅ := by grind
    rw [hM, Finset.sum_empty]

noncomputable def u0 : PowerSeries (ZMod 2) :=
  letI := Classical.decPred (fun n : ℕ => ∃ k : ℕ, n = 2 ^ k)
  PowerSeries.mk fun n => if ∃ k : ℕ, n = 2 ^ k then 1 else 0

lemma coeff_u0 (n : ℕ) :
    letI := Classical.decPred (fun n : ℕ => ∃ k : ℕ, n = 2 ^ k)
    PowerSeries.coeff n u0 = if ∃ k : ℕ, n = 2 ^ k then 1 else 0 := by
  classical
  simp [u0]

lemma u0_const : PowerSeries.constantCoeff u0 = 0 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_u0]
  rw [if_neg]
  rintro ⟨k, hk⟩
  have := Nat.one_le_pow k 2 (by decide)
  omega

lemma u0_quad : u0 + u0 ^ 2 = (PowerSeries.X : PowerSeries (ZMod 2)) := by
  classical
  ext n
  rw [map_add, coeff_u0, coeff_sq_zmod2, PowerSeries.coeff_X]
  by_cases hn0 : n = 0
  · subst hn0
    have hne : ¬ ∃ k : ℕ, (0 : ℕ) = 2 ^ k := by grind
    simp only [hne, show Even 0 by decide, Nat.zero_div, coeff_u0, ↓reduceIte,
      show (0 : ℕ) ≠ 1 by omega]
    decide
  · by_cases hn1 : n = 1
    · subst hn1
      have h1 : ∃ k : ℕ, (1 : ℕ) = 2 ^ k := ⟨0, by norm_num⟩
      simp only [h1, show ¬ Even 1 by decide, ↓reduceIte]
      decide
    · rw [if_neg hn1]
      by_cases hev : Even n
      · rw [if_pos hev, coeff_u0]
        have hiff : (∃ k : ℕ, n = 2 ^ k) ↔ (∃ k : ℕ, n / 2 = 2 ^ k) := by
          constructor
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk; omega
            | succ k' => exact ⟨k', by rw [hk, pow_succ']; omega⟩
          · rintro ⟨k, hk⟩
            rcases hev with ⟨m, rfl⟩
            exact ⟨k + 1, by rw [pow_succ']; omega⟩
        by_cases h : ∃ k : ℕ, n = 2 ^ k
        · grind
        · grind
      · grind

lemma odd_iff_zmod2_eq_one (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
  constructor
  · rintro ⟨k, rfl⟩; push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  · intro h
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | hodd
    · grind
    · exact hodd

theorem prove_main : type_of% @OMA.S_oeis_a363308.main := by
  classical
  intro C hC n
  let φ := PowerSeries.map (Int.castRingHom (ZMod 2))
  have hy0 : PowerSeries.constantCoeff (PowerSeries.X * C ^ 3) = 0 := by simp
  have hys : PowerSeries.HasSubst (PowerSeries.X * C ^ 3) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hy0
  -- the functional equation of F = C(y)
  have hFeq : PowerSeries.subst (PowerSeries.X * C ^ 3) C =
      1 + (PowerSeries.X * C ^ 3) * (PowerSeries.subst (PowerSeries.X * C ^ 3) C) ^ 2 := by
    have h := congrArg (PowerSeries.substAlgHom (R := ℤ) hys) hC
    rw [map_add, map_one, map_mul, map_pow, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at h
    exact h
  set F : PowerSeries ℤ := PowerSeries.subst (PowerSeries.X * C ^ 3) C with hF_def
  set c : PowerSeries (ZMod 2) := φ C with hc_def
  set F2 : PowerSeries (ZMod 2) := φ F with hF2_def
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := zmod2_ps_two
  have hX : φ PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
  have hc : c = 1 + PowerSeries.X * c ^ 2 := by
    have h := congrArg φ hC
    rw [map_add, map_one, map_mul, map_pow, hX] at h
    exact h
  have hF2 : F2 = 1 + (PowerSeries.X * c ^ 3) * F2 ^ 2 := by
    have h := congrArg φ hFeq
    rw [map_add, map_one, map_mul, map_mul, map_pow, map_pow, hX] at h
    exact h
  have hc1 : c + PowerSeries.X * c ^ 2 = 1 := by
    linear_combination hc + PowerSeries.X * c ^ 2 * h2
  -- u = x c satisfies u + u^2 = x, so u = u0
  have hu : PowerSeries.X * c + (PowerSeries.X * c) ^ 2 = PowerSeries.X := by
    linear_combination PowerSeries.X * hc1
  have hu0 : PowerSeries.constantCoeff (PowerSeries.X * c) = 0 := by simp
  have hu_eq : PowerSeries.X * c = u0 := by
    have hmul : (1 + PowerSeries.X * c + u0) * (PowerSeries.X * c - u0) = 0 := by
      linear_combination hu - u0_quad
    have hunit : IsUnit (1 + PowerSeries.X * c + u0) := by
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      rw [map_add, map_add, map_one, hu0, u0_const, add_zero, add_zero]
      exact isUnit_one
    exact sub_eq_zero.mp ((IsUnit.mul_right_eq_zero hunit).mp hmul)
  -- G = 1 + u satisfies the same equation as F2
  have hG : 1 + PowerSeries.X * c = 1 + (PowerSeries.X * c ^ 3) * (1 + PowerSeries.X * c) ^ 2 := by
    linear_combination (-(PowerSeries.X * c) * (1 + c + PowerSeries.X * c ^ 2)) * hc1
  have hF2G : F2 = 1 + PowerSeries.X * c := by
    have hmul : (1 - (PowerSeries.X * c ^ 3) * (F2 + (1 + PowerSeries.X * c))) *
        (F2 - (1 + PowerSeries.X * c)) = 0 := by
      linear_combination hF2 - hG
    have hunit : IsUnit (1 - (PowerSeries.X * c ^ 3) * (F2 + (1 + PowerSeries.X * c))) := by
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      simp
    exact sub_eq_zero.mp ((IsUnit.mul_right_eq_zero hunit).mp hmul)
  rw [hu_eq] at hF2G
  rw [odd_iff_zmod2_eq_one]
  have hcoeff : ((PowerSeries.coeff n F : ℤ) : ZMod 2) = PowerSeries.coeff n (1 + u0) := by
    rw [← hF2G, hF2_def, PowerSeries.coeff_map]
    rfl
  rw [hcoeff, map_add, coeff_u0, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn
    have hne : ¬ ∃ k : ℕ, (0 : ℕ) = 2 ^ k := by
      rintro ⟨k, hk⟩
      have := Nat.one_le_pow k 2 (by decide)
      omega
    simp [hne]
  · by_cases h : ∃ k : ℕ, n = 2 ^ k
    · simp [hn, h]
    · simp [hn, h]

end OMA.P_oeis_a363308

theorem OMA.solution : type_of% @OMA.S_oeis_a363308.main :=
  OMA.P_oeis_a363308.prove_main
