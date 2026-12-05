import OMAStatements.S_oeis_a225611
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a225611

open OMA.S_oeis_a225611

/-- Sum of `quadraticChar (ZMod p)` over all `x : ZMod p` is `0` for odd prime `p`. -/
private lemma sum_quadraticChar_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ x : ZMod p, (quadraticChar (ZMod p) x : ℚ) = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  have h := quadraticChar_sum_zero hchar
  have hq := congr_arg (Int.cast (R := ℚ)) h
  simpa using hq

/-- For any `f : ZMod p → ℚ` (`p` odd prime), `∑ u : ZMod p, f (u^2) = ∑ w : ZMod p, (1 + χ(w)) * f w`. -/
private lemma sum_sq_eq_sum_one_add_chi (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (f : ZMod p → ℚ) :
    ∑ u : ZMod p, f (u ^ 2) = ∑ w : ZMod p, (1 + (quadraticChar (ZMod p) w : ℚ)) * f w := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by norm_num) hd
    have := (Fact.out : p.Prime).two_le
    omega
  -- Group `∑ u, f (u^2)` by fiber `w = u^2`!
  have hfib : ∑ u : ZMod p, f (u ^ 2) =
      ∑ w : ZMod p, ((Finset.univ.filter (fun u : ZMod p => u ^ 2 = w)).card : ℚ) * f w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ZMod p => u ^ 2) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have hconst : ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = w), f (u ^ 2) =
        ∑ _u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = w), f w :=
      Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2])
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  congr 1
  by_cases hw0 : w = 0
  · subst hw0
    have hset : Finset.univ.filter (fun u : ZMod p => u ^ 2 = 0) = {0} := by
      ext u; simp
    rw [hset, Finset.card_singleton]; simp
  · by_cases hsq : IsSquare w
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hw0 hr
      have hne_neg : r ≠ -r := by
        intro h
        have : (2 : ZMod p) * r = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h2 | h0
        · exact h2ne h2
        · exact hr0 h0
      have hset : Finset.univ.filter (fun u : ZMod p => u ^ 2 = w) = {r, -r} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hne_neg]
      have hchi : quadraticChar (ZMod p) w = 1 :=
        (quadraticChar_one_iff_isSquare hw0).mpr ⟨r, hr⟩
      rw [hchi]; norm_num
    · have hset : Finset.univ.filter (fun u : ZMod p => u ^ 2 = w) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hu
        exact hsq ⟨u, by rw [← hu, sq]⟩
      rw [hset, Finset.card_empty]
      have hchi : quadraticChar (ZMod p) w = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hsq
      rw [hchi]; norm_num

/-- Key character sum: for prime `p ≡ 3 (mod 4)`,
`∑_{t : ZMod p} χ(1 + 6t + t^2) * χ(t) = 0`. -/
private lemma sum_quad_mul_char_eq_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ t : ZMod p, (quadraticChar (ZMod p) (1 + 6 * t + t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hd; omega
  have hchi_neg1 : quadraticChar (ZMod p) (-1 : ZMod p) = -1 := by
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    rw [quadraticChar_neg_one hchar, ZMod.card p]
    have h3 : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, hp4]; rfl
    rw [h3]; decide
  -- Split off `t = 1` (gives `χ(8) = χ(2)`) and reindex `t ≠ 1` via `t = (u - 1) / (u + 1)` (`u ≠ -1`)!
  have hsplit1 : ∑ t : ZMod p, (quadraticChar (ZMod p) (1 + 6 * t + t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) =
      (quadraticChar (ZMod p) 2 : ℚ) +
      ∑ t ∈ Finset.univ.erase (1 : ZMod p),
        (quadraticChar (ZMod p) (1 + 6 * t + t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
    congr 1
    have h8 : (1 + 6 * (1 : ZMod p) + (1 : ZMod p) ^ 2) = 2 ^ 2 * 2 := by ring
    rw [h8, map_mul, map_pow, quadraticChar_sq_one h2ne, one_mul, map_one, Int.cast_one, mul_one]
  rw [hsplit1]
  have hbij : ∑ t ∈ Finset.univ.erase (1 : ZMod p),
      (quadraticChar (ZMod p) (1 + 6 * t + t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) =
      ∑ u ∈ Finset.univ.erase (-1 : ZMod p),
        (quadraticChar (ZMod p) ((u ^ 2 - 1) * (2 * u ^ 2 - 1)) : ℚ) := by
    refine (Finset.sum_bij (fun u _ => (u - 1) * (u + 1)⁻¹) ?_ ?_ ?_ ?_).symm
    · intro u hu
      rw [Finset.mem_erase] at hu ⊢
      have hu1 : u + 1 ≠ 0 := by intro h; apply hu.1; linear_combination h
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hmul : u - 1 = u + 1 := by
        calc u - 1 = (u - 1) * (u + 1)⁻¹ * (u + 1) := by field_simp [hu1]
          _ = 1 * (u + 1) := by rw [heq]
          _ = u + 1 := one_mul _
      have : (2 : ZMod p) = 0 := by linear_combination -hmul
      exact h2ne this
    · intro u1 h1 u2 h2 heq
      have hu1 : u1 + 1 ≠ 0 := by intro h; apply (Finset.mem_erase.mp h1).1; linear_combination h
      have hu2 : u2 + 1 ≠ 0 := by intro h; apply (Finset.mem_erase.mp h2).1; linear_combination h
      have hcross : (u1 - 1) * (u2 + 1) = (u2 - 1) * (u1 + 1) := by
        have := congr_arg (fun z => z * ((u1 + 1) * (u2 + 1))) heq
        field_simp [hu1, hu2] at this
        linear_combination this
      have h2eq : (2 : ZMod p) * (u1 - u2) = 0 := by linear_combination hcross
      rcases mul_eq_zero.mp h2eq with h2 | h0
      · exact absurd h2 h2ne
      · linear_combination h0
    · intro t ht
      rw [Finset.mem_erase] at ht
      have ht1 : 1 - t ≠ 0 := by intro h; apply ht.1; linear_combination -h
      refine ⟨(1 + t) * (1 - t)⁻¹, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h
        have hmul : 1 + t = -(1 - t) := by
          calc 1 + t = (1 + t) * (1 - t)⁻¹ * (1 - t) := by field_simp [ht1]
            _ = (-1) * (1 - t) := by rw [h]
            _ = -(1 - t) := by ring
        have : (2 : ZMod p) = 0 := by linear_combination hmul
        exact h2ne this
      · have hden : (1 + t) * (1 - t)⁻¹ + 1 ≠ 0 := by
          have : (1 + t) * (1 - t)⁻¹ + 1 = 2 * (1 - t)⁻¹ := by field_simp [ht1]; ring
          rw [this]
          exact mul_ne_zero h2ne (inv_ne_zero ht1)
        have h1 : (1 + t) * (1 - t)⁻¹ - 1 = 2 * t * (1 - t)⁻¹ := by field_simp [ht1]; ring
        have h2 : (1 + t) * (1 - t)⁻¹ + 1 = 2 * (1 - t)⁻¹ := by field_simp [ht1]; ring
        rw [h1, h2]
        field_simp [ht1, h2ne]
    · intro u hu
      have hu1 : u + 1 ≠ 0 := by intro h; apply (Finset.mem_erase.mp hu).1; linear_combination h
      set t := (u - 1) * (u + 1)⁻¹
      have hid : (1 + 6 * t + t ^ 2) * t = (2 * ((u + 1) ^ 2)⁻¹) ^ 2 * ((u ^ 2 - 1) * (2 * u ^ 2 - 1)) := by
        dsimp [t]
        field_simp [hu1]
        ring
      have hne : 2 * ((u + 1) ^ 2)⁻¹ ≠ 0 := mul_ne_zero h2ne (inv_ne_zero (pow_ne_zero 2 hu1))
      have hchi : quadraticChar (ZMod p) (1 + 6 * t + t ^ 2) * quadraticChar (ZMod p) t =
          quadraticChar (ZMod p) ((u ^ 2 - 1) * (2 * u ^ 2 - 1)) := by
        rw [← map_mul, hid, map_mul, map_pow, quadraticChar_sq_one hne, one_mul]
      exact_mod_cast hchi.symm
  rw [hbij]
  have hadd_m1 : ∑ u ∈ Finset.univ.erase (-1 : ZMod p),
      (quadraticChar (ZMod p) ((u ^ 2 - 1) * (2 * u ^ 2 - 1)) : ℚ) =
      ∑ u : ZMod p, (quadraticChar (ZMod p) ((u ^ 2 - 1) * (2 * u ^ 2 - 1)) : ℚ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : ZMod p))]
    simp
  rw [hadd_m1, sum_sq_eq_sum_one_add_chi p hp2 (fun w => (quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)) : ℚ))]
  -- Split into `S1 = ∑ w, χ((w - 1)(2w - 1))` and `S2 = ∑ w, χ(w(w - 1)(2w - 1))`!
  have hsplit2 : ∑ w : ZMod p, (1 + (quadraticChar (ZMod p) w : ℚ)) * (quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)) : ℚ) =
      (∑ w : ZMod p, (quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)) : ℚ)) +
      (∑ w : ZMod p, (quadraticChar (ZMod p) (w * (w - 1) * (2 * w - 1)) : ℚ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have hmul : quadraticChar (ZMod p) (w * (w - 1) * (2 * w - 1)) =
        quadraticChar (ZMod p) w * quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)) := by
      rw [mul_assoc, map_mul]
    rw [hmul]; push_cast; ring
  rw [hsplit2]
  -- Evaluate `S1 = -χ(2)` by reindexing `w ≠ 1` via `v = 2 + (w - 1)⁻¹` (`v ≠ 2`)!
  have hS1 : ∑ w : ZMod p, (quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)) : ℚ) =
      -(quadraticChar (ZMod p) 2 : ℚ) := by
    have hdrop1 : ∑ w : ZMod p, (quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)) : ℚ) =
        ∑ w ∈ Finset.univ.erase (1 : ZMod p), (quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)) : ℚ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
      simp
    rw [hdrop1]
    have hbij1 : ∑ w ∈ Finset.univ.erase (1 : ZMod p), (quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)) : ℚ) =
        ∑ v ∈ Finset.univ.erase (2 : ZMod p), (quadraticChar (ZMod p) v : ℚ) := by
      refine Finset.sum_bij (fun w _ => 2 + (w - 1)⁻¹) ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_erase] at hw ⊢
        refine ⟨?_, Finset.mem_univ _⟩
        intro h2
        have : (w - 1)⁻¹ = 0 := by linear_combination h2
        exact sub_ne_zero.mpr hw.1 (inv_eq_zero.mp this)
      · intro w1 _ w2 _ heq
        have hinv : (w1 - 1)⁻¹ = (w2 - 1)⁻¹ := by linear_combination heq
        have hsub := inv_injective hinv
        linear_combination hsub
      · intro v hv
        rw [Finset.mem_erase] at hv
        have hv2 : v - 2 ≠ 0 := sub_ne_zero.mpr hv.1
        refine ⟨1 + (v - 2)⁻¹, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h1
          have : (v - 2)⁻¹ = 0 := by linear_combination h1
          exact hv2 (inv_eq_zero.mp this)
        · rw [add_sub_cancel_left, inv_inv]; ring
      · intro w hw
        have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hw).1
        have hid : (w - 1) * (2 * w - 1) = (w - 1) ^ 2 * (2 + (w - 1)⁻¹) := by
          field_simp [hw1]; ring
        rw [hid, map_mul, map_pow, quadraticChar_sq_one hw1, one_mul]
    rw [hbij1]
    have htot := sum_quadraticChar_zmod p hp2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (2 : ZMod p))] at htot
    linarith
  -- Evaluate `S2 = 0` by `w ↦ 1 - w`!
  have hS2 : ∑ w : ZMod p, (quadraticChar (ZMod p) (w * (w - 1) * (2 * w - 1)) : ℚ) = 0 := by
    let e : ZMod p ≃ ZMod p :=
      { toFun := fun w => 1 - w
        invFun := fun w => 1 - w
        left_inv := fun w => by ring
        right_inv := fun w => by ring }
    have hneg : ∑ w : ZMod p, (quadraticChar (ZMod p) (w * (w - 1) * (2 * w - 1)) : ℚ) =
        - ∑ w : ZMod p, (quadraticChar (ZMod p) (w * (w - 1) * (2 * w - 1)) : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv e _ _ (fun w => ?_)
      have hid : (1 - w) * ((1 - w) - 1) * (2 * (1 - w) - 1) = (-1) * (w * (w - 1) * (2 * w - 1)) := by
        ring
      change (quadraticChar (ZMod p) (w * (w - 1) * (2 * w - 1)) : ℚ) =
        -(quadraticChar (ZMod p) ((1 - w) * ((1 - w) - 1) * (2 * (1 - w) - 1)) : ℚ)
      rw [hid, map_mul (quadraticChar (ZMod p)) (-1), hchi_neg1]
      push_cast; ring
    linarith
  rw [hS1, hS2]
  ring

private lemma prove_a225611 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (sunMatrix p).det = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have : NeZero p := ⟨hp.ne_zero⟩
  let M : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ := (sunMatrix p).map (Int.castRingHom ℚ)
  let v : Fin (p - 1) → ℚ := fun j => (quadraticChar (ZMod p) ((j.val + 1 : ℕ) : ZMod p) : ℚ)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 := congr_fun hv0 ⟨0, by omega⟩
    simp only [v, Pi.zero_apply, zero_add, Nat.cast_one, map_one, Int.cast_one] at h1
    exact one_ne_zero h1
  have hMv : M.mulVec v = 0 := by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, sunMatrix,
      Matrix.of_apply, Pi.zero_apply, v]
    set x : ZMod p := ((i.val + 1 : ℕ) : ZMod p)
    have hx : x ≠ 0 := by
      dsimp [x]
      intro h0
      have hd : p ∣ i.val + 1 := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h0
      have hle := Nat.le_of_dvd (by omega) hd
      have hi := i.isLt
      omega
    -- Sum over `j : Fin (p - 1)` corresponds to `y ∈ univ.erase (0 : ZMod p)`!
    have hsum_zmod : ∑ j : Fin (p - 1),
        ((legendreSym p (((i.val + 1 : ℕ) : ℤ) ^ 2 +
            6 * ((i.val + 1 : ℕ) : ℤ) * ((j.val + 1 : ℕ) : ℤ) +
            ((j.val + 1 : ℕ) : ℤ) ^ 2) : ℤ) : ℚ) *
        (quadraticChar (ZMod p) ((j.val + 1 : ℕ) : ZMod p) : ℚ) =
        ∑ y : ZMod p,
        (quadraticChar (ZMod p) (x ^ 2 + 6 * x * y + y ^ 2) : ℚ) *
        (quadraticChar (ZMod p) y : ℚ) := by
      have hdrop0 : ∑ y : ZMod p,
          (quadraticChar (ZMod p) (x ^ 2 + 6 * x * y + y ^ 2) : ℚ) * (quadraticChar (ZMod p) y : ℚ) =
          ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          (quadraticChar (ZMod p) (x ^ 2 + 6 * x * y + y ^ 2) : ℚ) * (quadraticChar (ZMod p) y : ℚ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        simp
      rw [hdrop0]
      refine Finset.sum_bij (fun (j : Fin (p - 1)) _ => ((j.val + 1 : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
      · intro j _
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h0
        have hd : p ∣ j.val + 1 := (ZMod.natCast_eq_zero_iff (j.val + 1) p).mp h0
        have hle := Nat.le_of_dvd (by omega) hd
        have hj := j.isLt
        omega
      · intro j1 _ j2 _ heq
        have hval1 : (((j1.val + 1 : ℕ) : ZMod p)).val = j1.val + 1 :=
          ZMod.val_natCast_of_lt (by have := j1.isLt; omega)
        have hval2 : (((j2.val + 1 : ℕ) : ZMod p)).val = j2.val + 1 :=
          ZMod.val_natCast_of_lt (by have := j2.isLt; omega)
        have h := congr_arg ZMod.val heq
        rw [hval1, hval2] at h
        exact Fin.ext (by omega)
      · intro y hy
        rw [Finset.mem_erase] at hy
        have hypos : 0 < y.val := by
          rcases Nat.eq_zero_or_pos y.val with h0 | hpos
          · exfalso; apply hy.1
            rw [← ZMod.natCast_zmod_val y, h0, Nat.cast_zero]
          · exact hpos
        have hylt : y.val < p := ZMod.val_lt y
        refine ⟨⟨y.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [Nat.sub_add_cancel hypos, ZMod.natCast_zmod_val]
      · intro j _
        have hcast : ((((i.val + 1 : ℕ) : ℤ) ^ 2 + 6 * ((i.val + 1 : ℕ) : ℤ) * ((j.val + 1 : ℕ) : ℤ) +
            ((j.val + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) =
            x ^ 2 + 6 * x * ((j.val + 1 : ℕ) : ZMod p) + ((j.val + 1 : ℕ) : ZMod p) ^ 2 := by
          dsimp [x]; push_cast; ring
        change (quadraticChar (ZMod p) ((((i.val + 1 : ℕ) : ℤ) ^ 2 +
            6 * ((i.val + 1 : ℕ) : ℤ) * ((j.val + 1 : ℕ) : ℤ) +
            ((j.val + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) : ℚ) * _ = _
        rw [hcast]
    rw [hsum_zmod]
    have hscale : ∑ y : ZMod p, (quadraticChar (ZMod p) (x ^ 2 + 6 * x * y + y ^ 2) : ℚ) * (quadraticChar (ZMod p) y : ℚ) =
        ∑ t : ZMod p, (quadraticChar (ZMod p) (x ^ 2 + 6 * x * (x * t) + (x * t) ^ 2) : ℚ) * (quadraticChar (ZMod p) (x * t) : ℚ) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ x hx) _ _ (fun _ => rfl)).symm
    rw [hscale]
    have hfac : ∑ t : ZMod p, (quadraticChar (ZMod p) (x ^ 2 + 6 * x * (x * t) + (x * t) ^ 2) : ℚ) * (quadraticChar (ZMod p) (x * t) : ℚ) =
        (quadraticChar (ZMod p) x : ℚ) *
          ∑ t : ZMod p, (quadraticChar (ZMod p) (1 + 6 * t + t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hpoly : x ^ 2 + 6 * x * (x * t) + (x * t) ^ 2 = x ^ 2 * (1 + 6 * t + t ^ 2) := by ring
      rw [hpoly, map_mul, map_pow, quadraticChar_sq_one hx, one_mul, map_mul]
      push_cast; ring
    rw [hfac, sum_quad_mul_char_eq_zero p hp4, mul_zero]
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

end OMA.P_oeis_a225611

theorem OMA.solution : type_of% @OMA.S_oeis_a225611.main :=
  OMA.P_oeis_a225611.prove_a225611
