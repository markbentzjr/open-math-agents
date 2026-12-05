import OMAStatements.S_oeis_a228095
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a228095

open OMA.S_oeis_a228095

/-- Sum of `quadraticChar (ZMod p)` over all `x : ZMod p` is `0` for odd prime `p`. -/
private lemma sum_quadraticChar_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ x : ZMod p, (quadraticChar (ZMod p) x : ℚ) = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  have h := quadraticChar_sum_zero hchar
  have hq := congr_arg (Int.cast (R := ℚ)) h
  simpa using hq

/-- For prime `p ≡ 5 (mod 6)`, `u ↦ u ^ 3` is a bijection on `ZMod p`. -/
private lemma cube_bijective (p : ℕ) [Fact p.Prime] (hp6 : p % 6 = 5) :
    Function.Bijective (fun u : ZMod p => u ^ 3) := by
  have hp : p.Prime := Fact.out
  set e : ℕ := (2 * p - 1) / 3
  have he : 3 * e = 2 * (p - 1) + 1 := by omega
  have hinv : ∀ u : ZMod p, (u ^ 3) ^ e = u := by
    intro u
    rw [← pow_mul, he, pow_succ, mul_comm 2 (p - 1), pow_mul]
    by_cases hu : u = 0
    · subst hu; simp
    · have hflt : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu
      rw [hflt, one_pow, one_mul]
  have hinj : Function.Injective (fun u : ZMod p => u ^ 3) := by
    intro u1 u2 h
    have := congr_arg (fun z : ZMod p => z ^ e) h
    simpa [hinv] using this
  exact Finite.injective_iff_bijective.mp hinj

/-- Key character sum: for prime `p ≡ 5 (mod 6)`,
`∑_{t : ZMod p} χ(1 + 3t + 3t^2) * χ(t) = 0`. -/
private lemma sum_quad_mul_char_eq_zero (p : ℕ) [Fact p.Prime] (hp6 : p % 6 = 5) :
    ∑ t : ZMod p, (quadraticChar (ZMod p) (1 + 3 * t + 3 * t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) = 0 := by
  have hp2 : p ≠ 2 := by omega
  -- Drop `t = 0` (since `χ(0) = 0`) and reindex by `u = 1 + t⁻¹` (`t ∈ univ \ {0} ↔ u ∈ univ \ {1}`)!
  have hdrop0 : ∑ t : ZMod p, (quadraticChar (ZMod p) (1 + 3 * t + 3 * t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) =
      ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        (quadraticChar (ZMod p) (1 + 3 * t + 3 * t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp
  rw [hdrop0]
  have hbij : ∑ t ∈ Finset.univ.erase (0 : ZMod p),
      (quadraticChar (ZMod p) (1 + 3 * t + 3 * t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) =
      ∑ u ∈ Finset.univ.erase (1 : ZMod p), (quadraticChar (ZMod p) (u ^ 3 - 1) : ℚ) := by
    refine Finset.sum_bij (fun t _ => 1 + t⁻¹) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_erase] at ht ⊢
      refine ⟨?_, Finset.mem_univ _⟩
      intro h1
      have : t⁻¹ = 0 := by linear_combination h1
      exact ht.1 (inv_eq_zero.mp this)
    · intro t1 h1 t2 h2 heq
      have hinv : t1⁻¹ = t2⁻¹ := by linear_combination heq
      exact inv_injective hinv
    · intro u hu
      rw [Finset.mem_erase] at hu
      have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu.1
      refine ⟨(u - 1)⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero hu1, Finset.mem_univ _⟩, ?_⟩
      rw [inv_inv]; ring
    · intro t ht
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      -- `t * (1 + 3t + 3t^2) = t^4 * ((1 + t⁻¹)^3 - 1)`!
      have hid : (1 + 3 * t + 3 * t ^ 2) * t = (t ^ 2) ^ 2 * ((1 + t⁻¹) ^ 3 - 1) := by
        field_simp [ht0]
        ring
      have hchi : quadraticChar (ZMod p) (1 + 3 * t + 3 * t ^ 2) * quadraticChar (ZMod p) t =
          quadraticChar (ZMod p) ((1 + t⁻¹) ^ 3 - 1) := by
        rw [← map_mul, hid, map_mul, map_pow, quadraticChar_sq_one (pow_ne_zero 2 ht0), one_mul]
      exact_mod_cast hchi
  rw [hbij]
  have hadd1 : ∑ u ∈ Finset.univ.erase (1 : ZMod p), (quadraticChar (ZMod p) (u ^ 3 - 1) : ℚ) =
      ∑ u : ZMod p, (quadraticChar (ZMod p) (u ^ 3 - 1) : ℚ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
    simp
  rw [hadd1]
  have hcube := cube_bijective p hp6
  have hsub1 : ∑ u : ZMod p, (quadraticChar (ZMod p) (u ^ 3 - 1) : ℚ) =
      ∑ v : ZMod p, (quadraticChar (ZMod p) (v - 1) : ℚ) :=
    Fintype.sum_bijective (fun u : ZMod p => u ^ 3) hcube _ _ (fun _ => rfl)
  rw [hsub1]
  have hshift : ∑ v : ZMod p, (quadraticChar (ZMod p) (v - 1) : ℚ) =
      ∑ w : ZMod p, (quadraticChar (ZMod p) w : ℚ) :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod p)) _ _ (fun _ => rfl)
  rw [hshift]
  exact sum_quadraticChar_zmod p hp2

private lemma prove_a228095 (p : ℕ) [Fact p.Prime] (hp6 : p % 6 = 5) :
    (sunMatrix p).det = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  -- Work over `ℚ` via `(sunMatrix p).map (Int.castRingHom ℚ)`!
  let M : Matrix (Fin p) (Fin p) ℚ := (sunMatrix p).map (Int.castRingHom ℚ)
  let v : Fin p → ℚ := fun j => (quadraticChar (ZMod p) (j.val : ZMod p) : ℚ)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 := congr_fun hv0 ⟨1, by omega⟩
    simp only [v, Pi.zero_apply, Nat.cast_one, map_one, Int.cast_one] at h1
    exact one_ne_zero h1
  have hMv : M.mulVec v = 0 := by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, sunMatrix,
      Matrix.of_apply, Pi.zero_apply, v]
    -- Convert `Fin p` sum to `ZMod p` sum!
    have hfin_zmod : ∑ j : Fin p,
        ((legendreSym p ((i.val : ℤ) ^ 2 + 3 * (i.val : ℤ) * (j.val : ℤ) + 3 * (j.val : ℤ) ^ 2) : ℤ) : ℚ) *
        (quadraticChar (ZMod p) (j.val : ZMod p) : ℚ) =
        ∑ y : ZMod p,
        (quadraticChar (ZMod p) ((i.val : ZMod p) ^ 2 + 3 * (i.val : ZMod p) * y + 3 * y ^ 2) : ℚ) *
        (quadraticChar (ZMod p) y : ℚ) := by
      refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
        (fun j : Fin p => ((legendreSym p ((i.val : ℤ) ^ 2 + 3 * (i.val : ℤ) * (j.val : ℤ) + 3 * (j.val : ℤ) ^ 2) : ℤ) : ℚ) *
          (quadraticChar (ZMod p) (j.val : ZMod p) : ℚ))
        (fun y : ZMod p => (quadraticChar (ZMod p) ((i.val : ZMod p) ^ 2 + 3 * (i.val : ZMod p) * y + 3 * y ^ 2) : ℚ) *
          (quadraticChar (ZMod p) y : ℚ))
        (fun j => ?_)
      have hcast : (((i.val : ℤ) ^ 2 + 3 * (i.val : ℤ) * (j.val : ℤ) + 3 * (j.val : ℤ) ^ 2 : ℤ) : ZMod p) =
          (i.val : ZMod p) ^ 2 + 3 * (i.val : ZMod p) * (j.val : ZMod p) + 3 * (j.val : ZMod p) ^ 2 := by
        push_cast; ring
      have hleg : legendreSym p ((i.val : ℤ) ^ 2 + 3 * (i.val : ℤ) * (j.val : ℤ) + 3 * (j.val : ℤ) ^ 2) =
          quadraticChar (ZMod p) ((i.val : ZMod p) ^ 2 + 3 * (i.val : ZMod p) * (j.val : ZMod p) + 3 * (j.val : ZMod p) ^ 2) := by
        change quadraticChar (ZMod p) (((i.val : ℤ) ^ 2 + 3 * (i.val : ℤ) * (j.val : ℤ) + 3 * (j.val : ℤ) ^ 2 : ℤ) : ZMod p) = _
        rw [hcast]
      have hj : ((ZMod.finEquiv p).toEquiv j : ZMod p) = (j.val : ZMod p) := by
        cases p with
        | zero => exact absurd rfl hp.ne_zero
        | succ m =>
          let z : ZMod (m + 1) := (ZMod.finEquiv (m + 1)) j
          have hzval : z.val = j.val := rfl
          calc ((ZMod.finEquiv (m + 1)).toEquiv j : ZMod (m + 1)) = z := rfl
            _ = (z.val : ZMod (m + 1)) := (ZMod.natCast_zmod_val z).symm
            _ = (j.val : ZMod (m + 1)) := by rw [hzval]
      rw [hleg, hj]
    rw [hfin_zmod]
    set x : ZMod p := (i.val : ZMod p)
    by_cases hx : x = 0
    · rw [hx]
      have hrew : ∑ y : ZMod p, (quadraticChar (ZMod p) (0 ^ 2 + 3 * 0 * y + 3 * y ^ 2) : ℚ) * (quadraticChar (ZMod p) y : ℚ) =
          (quadraticChar (ZMod p) 3 : ℚ) * ∑ y : ZMod p, (quadraticChar (ZMod p) y : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have h0 : (0 : ZMod p) ^ 2 + 3 * 0 * y + 3 * y ^ 2 = 3 * y ^ 2 := by ring
        rw [h0, map_mul]
        by_cases hy : y = 0
        · subst hy; simp
        · rw [map_pow, quadraticChar_sq_one hy, mul_one]
      rw [hrew, sum_quadraticChar_zmod p hp2, mul_zero]
    · -- Reindex `y = x * t`!
      have hscale : ∑ y : ZMod p, (quadraticChar (ZMod p) (x ^ 2 + 3 * x * y + 3 * y ^ 2) : ℚ) * (quadraticChar (ZMod p) y : ℚ) =
          ∑ t : ZMod p, (quadraticChar (ZMod p) (x ^ 2 + 3 * x * (x * t) + 3 * (x * t) ^ 2) : ℚ) * (quadraticChar (ZMod p) (x * t) : ℚ) :=
        (Fintype.sum_equiv (Equiv.mulLeft₀ x hx) _ _ (fun _ => rfl)).symm
      rw [hscale]
      have hfac : ∑ t : ZMod p, (quadraticChar (ZMod p) (x ^ 2 + 3 * x * (x * t) + 3 * (x * t) ^ 2) : ℚ) * (quadraticChar (ZMod p) (x * t) : ℚ) =
          (quadraticChar (ZMod p) x : ℚ) *
            ∑ t : ZMod p, (quadraticChar (ZMod p) (1 + 3 * t + 3 * t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        have hpoly : x ^ 2 + 3 * x * (x * t) + 3 * (x * t) ^ 2 = x ^ 2 * (1 + 3 * t + 3 * t ^ 2) := by ring
        rw [hpoly, map_mul, map_pow, quadraticChar_sq_one hx, one_mul, map_mul]
        push_cast; ring
      rw [hfac, sum_quad_mul_char_eq_zero p hp6, mul_zero]
  have hdet0 : M.det = 0 := by
    by_contra hne
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hne
    have hker : M.mulVec v = 0 → v = 0 := fun h => by
      have := congr_arg (M⁻¹.mulVec) h
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hv_ne (hker hMv)
  have hmap_det : ((sunMatrix p).det : ℚ) = M.det := by
    simpa [M] using (RingHom.map_det (Int.castRingHom ℚ) (sunMatrix p))
  rw [hdet0] at hmap_det
  exact_mod_cast hmap_det

end OMA.P_oeis_a228095

theorem OMA.solution : type_of% @OMA.S_oeis_a228095.main :=
  OMA.P_oeis_a228095.prove_a228095
