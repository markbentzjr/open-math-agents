import OMAStatements.S_oeis_a229044
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The parity pattern in A229044

Write A for the generating series, so that [X^(n+1)] A^(n²) = 0 for n ≥ 1.

1. The defining division by n² is exact: differentiating P^(n²) gives
   (n+1) [X^(n+1)] P^(n²) = n² [X^n] P^(n²-1) P', and n² - (n-1)(n+1) = 1.
2. The same differentiation turns the source condition into
   [X^n] A^(n²-1) A' = 0 for n ≥ 1 (over ℤ, cancelling n²).
3. Modulo two, the coefficient a(n+1) is therefore determined by the earlier
   ones for every n ≥ 1: for odd n by [X^(n+1)] A^(n²) = 0, where a(n+1)
   enters with the odd multiplier n²; for even n by [X^n] A^(n²-1) A' = 0,
   where a(n+1) enters only through A', with the odd multiplier n+1.
   (The first condition alone is useless for even n: A^(n²) is a square
   modulo two. This is the new step of this file.)
4. In characteristic two let D be the series supported at the indices n with
   n+1 a power of two. Then D = 1 + X D² and D' = D². These give index
   halving for the coefficients of powers of D, hence [X^m] D^(mc) = 0 for
   m > 0 and even c, and from that both conditions of step 3 for D.
   So A ≡ D modulo two.

Source: https://oeis.org/A229044. Credit: @timlantin

Reused work. The lemma `power_difference`, the lemmas `square_expands`,
`square_even`, `square_odd`, and the overall scheme (exact division by formal
differentiation; a characteristic-two series with a quadratic functional
equation; index halving; identification modulo two by strong induction) are
taken from the merged proof of the sibling sequence A230218,
proofs/oeis-a230218.lean by @Solitude1312 (lefttosolve2/open-math-agents
PRs #20695 and #26377). The series D here is (B + 1)/X for the series B of
that proof. New here: the derivative form of the source condition (step 2),
the lemma `derivative_difference` and the two-case determination modulo two
(step 3), and the D-lemmas of step 4.
-/

open PowerSeries
open scoped Classical

namespace OMA.A229044

open OMA.S_oeis_a229044

/-- The first coefficient at which two normalized series can differ is
multiplied by the exponent on taking powers.
(From proofs/oeis-a230218.lean by @Solitude1312.) -/
private lemma power_difference {R : Type*} [CommRing R] (F G : PowerSeries R)
    (hF : F.constantCoeff = 1) (hG : G.constantCoeff = 1) (n r : ℕ)
    (hag : ∀ k < n, F.coeff k = G.coeff k) :
    (F ^ r).coeff n - (G ^ r).coeff n = (r : R) * (F.coeff n - G.coeff n) := by
  have hdiv : (X : PowerSeries R) ^ n ∣ F - G := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    simp [hag k hk]
  obtain ⟨T, hT⟩ := hdiv
  let H := ∑ i ∈ Finset.range r, F ^ i * G ^ (r - 1 - i)
  have hconst : (constantCoeff H : R) = r := by simp [H, hF, hG]
  have shift (U : PowerSeries R) : (X ^ n * U).coeff n = U.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul U n 0
  have hdelta : F.coeff n - G.coeff n = T.constantCoeff := by
    rw [← map_sub, hT, shift]
  have hfac : F ^ r - G ^ r = X ^ n * (T * H) := by
    rw [← (Commute.all F G).mul_geom_sum₂ r, hT, mul_assoc]
  rw [← map_sub, hfac, shift, map_mul, hconst, hdelta, mul_comm]

/-- If two normalized series agree below index n+1, then the coefficients of
X^n in F^r F' and G^r G' differ by n+1 times the difference at index n+1. -/
private lemma derivative_difference {R : Type*} [CommRing R] (F G : PowerSeries R)
    (hG : G.constantCoeff = 1) (n r : ℕ)
    (hag : ∀ k < n + 1, F.coeff k = G.coeff k) :
    (F ^ r * derivative R F).coeff n - (G ^ r * derivative R G).coeff n =
      ((n : R) + 1) * (F.coeff (n + 1) - G.coeff (n + 1)) := by
  have hdiv : (X : PowerSeries R) ^ (n + 1) ∣ F - G := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    simp [hag k hk]
  obtain ⟨T, hT⟩ := hdiv
  obtain ⟨U, hU⟩ := sub_dvd_pow_sub_pow F G r
  have shift (m : ℕ) (V : PowerSeries R) : (X ^ m * V).coeff m = V.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul V m 0
  have hdelta : F.coeff (n + 1) - G.coeff (n + 1) = T.constantCoeff := by
    rw [← map_sub, hT, shift]
  let W : PowerSeries R := ((n : PowerSeries R) + 1) * T + X * derivative R T
  have hd : derivative R F - derivative R G = X ^ n * W := by
    rw [← map_sub, hT, Derivation.leibniz, Derivation.leibniz_pow, derivative_X]
    simp only [W, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have hfac : F ^ r * derivative R F - G ^ r * derivative R G =
      X ^ n * (X * T * U * derivative R F + G ^ r * W) := by
    rw [hT] at hU
    linear_combination (derivative R F) * hU + G ^ r * hd
  rw [← map_sub, hfac, shift, hdelta]
  simp [W, hG]

/-- Differentiation gives n² ∣ (n+1) [X^(n+1)] P^(n²), and
n² - (n-1)(n+1) = 1 then gives n² ∣ [X^(n+1)] P^(n²). -/
private lemma exact_division (P : PowerSeries ℤ) (n : ℕ) :
    ((n : ℤ) ^ 2) ∣ (P ^ (n ^ 2)).coeff (n + 1) := by
  let v := (P ^ (n ^ 2)).coeff (n + 1)
  let t := (P ^ (n ^ 2 - 1) * derivative ℤ P).coeff n
  have hd := congrArg (PowerSeries.coeff (R := ℤ) n) (derivative_pow P (n ^ 2))
  rw [coeff_derivative, mul_assoc, show ((n ^ 2 : ℕ) : PowerSeries ℤ) = C ((n ^ 2 : ℕ) : ℤ) by simp,
    coeff_C_mul] at hd
  change v * ((n : ℤ) + 1) = ((n ^ 2 : ℕ) : ℤ) * t at hd
  refine ⟨v - ((n : ℤ) - 1) * t, ?_⟩
  change v = _
  push_cast at hd
  linear_combination -((n : ℤ) - 1) * hd

private lemma first_zero : a 0 = 1 := by rw [a]; decide
private lemma first_one : a 1 = 1 := by rw [a]; decide

/-- The integer recursion gives precisely the source's power condition,
including the divisibility implicit in it. -/
private lemma source_condition (n : ℕ) (hn : 0 < n) :
    ((PowerSeries.mk a) ^ (n ^ 2)).coeff (n + 1) = 0 := by
  let P : PowerSeries ℤ := PowerSeries.mk fun k => if k < n + 1 then a k else 0
  let r := n ^ 2
  have hF : (PowerSeries.mk a).constantCoeff = 1 := by simp [first_zero]
  have hP : P.constantCoeff = 1 := by simp [P, first_zero]
  have hdiff := power_difference (PowerSeries.mk a) P hF hP (n + 1) r (by
    intro k hk
    simp only [P, coeff_mk, if_pos hk])
  have hrec : a (n + 1) = -((P ^ r).coeff (n + 1)) / ((n : ℤ) ^ 2) := by
    conv_lhs => rw [a]
    simp [P, r, show ¬n + 1 < 2 by omega]
    rfl
  have hex := Int.ediv_mul_cancel (dvd_neg.mpr (exact_division P n))
  have hr : (r : ℤ) = (n : ℤ) ^ 2 := by simp [r]
  change ((PowerSeries.mk a) ^ r).coeff (n + 1) = 0
  rw [coeff_mk, show P.coeff (n + 1) = 0 by simp [P], sub_zero, hr, hrec, mul_comm] at hdiff
  change (-((P ^ r).coeff (n + 1)) / _ * _) = -((P ^ r).coeff (n + 1)) at hex
  rw [hex] at hdiff
  omega

/-- The source condition in derivative form: [X^n] A^(n²-1) A' = 0. -/
private lemma source_derivative (n : ℕ) (hn : 0 < n) :
    ((PowerSeries.mk a) ^ (n ^ 2 - 1) * derivative ℤ (PowerSeries.mk a)).coeff n = 0 := by
  have hd := congrArg (PowerSeries.coeff (R := ℤ) n)
    (derivative_pow (PowerSeries.mk a) (n ^ 2))
  rw [coeff_derivative, source_condition n hn, mul_assoc,
    show ((n ^ 2 : ℕ) : PowerSeries ℤ) = C ((n ^ 2 : ℕ) : ℤ) by simp, coeff_C_mul, zero_mul] at hd
  have hpos : ((n ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hd.symm).resolve_left hpos

private abbrev S := PowerSeries (ZMod 2)

/-- The series supported at the indices n with n+1 a power of two. -/
private noncomputable def D : S := by
  classical
  exact PowerSeries.mk fun n => if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0

private lemma d_coeff (n : ℕ) : D.coeff n =
    (if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0 : ZMod 2) := by
  classical
  simp [D]

private lemma d_odd (m : ℕ) : D.coeff (2 * m + 1) = D.coeff m := by
  classical
  have h : (∃ k : ℕ, 2 * m + 1 + 1 = 2 ^ k) ↔ (∃ k : ℕ, m + 1 = 2 ^ k) := by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk
      | succ k => rw [pow_succ] at hk; exact ⟨k, by omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rw [pow_succ]; omega⟩
  simp only [d_coeff, h]

private lemma d_even (m : ℕ) : D.coeff (2 * m) = if m = 0 then 1 else 0 := by
  classical
  have h : (∃ k : ℕ, 2 * m + 1 = 2 ^ k) ↔ m = 0 := by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk; omega
      | succ k => rw [pow_succ] at hk; omega
    · rintro rfl
      exact ⟨0, rfl⟩
  simp only [d_coeff, h]

/-- (From proofs/oeis-a230218.lean by @Solitude1312.) -/
private lemma square_expands (F : S) : F ^ 2 = expand 2 (by decide) F := by
  have h := MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)
  simpa [PowerSeries.expand] using h.symm

/-- (From proofs/oeis-a230218.lean by @Solitude1312.) -/
private lemma square_even (F : S) (m : ℕ) : (F ^ 2).coeff (2 * m) = F.coeff m := by
  rw [square_expands, coeff_expand_mul]

/-- (From proofs/oeis-a230218.lean by @Solitude1312.) -/
private lemma square_odd (F : S) (m : ℕ) : (F ^ 2).coeff (2 * m + 1) = 0 := by
  rw [square_expands]
  apply coeff_expand_of_not_dvd
  omega

private lemma d_equation : D = 1 + X * D ^ 2 := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · cases m with
    | zero => rw [d_even]; simp
    | succ m =>
      rw [d_even, map_add, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_succ_X_mul,
        square_odd, coeff_one]
      simp
  · rw [d_odd, map_add, coeff_succ_X_mul, square_even, coeff_one]
    simp

private lemma d_derivative : derivative (ZMod 2) D = D ^ 2 := by
  ext n
  rw [coeff_derivative]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [d_odd, square_even]
    have h2 : ((2 * m : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_mul]; exact mul_eq_zero_of_left (by decide) _
    rw [h2]; simp
  · rw [square_odd]
    have h2 : ((2 * m + 1 : ℕ) : ZMod 2) + 1 = 0 := by
      push_cast; simp [show (2 : ZMod 2) = 0 by decide]; decide
    rw [h2, mul_zero]

private lemma odd_power (e : ℕ) :
    D ^ (2 * e + 1) = (D ^ e) ^ 2 + X * (D ^ (e + 1)) ^ 2 := by
  calc
    _ = D * (D ^ e) ^ 2 := by rw [pow_succ, Nat.mul_comm 2 e, pow_mul, mul_comm]
    _ = (1 + X * D ^ 2) * (D ^ e) ^ 2 := congrArg (· * (D ^ e) ^ 2) d_equation
    _ = _ := by rw [pow_succ D e, mul_pow]; ring

private lemma odd_power_even (e m : ℕ) :
    (D ^ (2 * e + 1)).coeff (2 * m) = (D ^ e).coeff m := by
  rw [odd_power, map_add, square_even]
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_succ_X_mul, square_odd, add_zero]

/-- For an even multiplier c, [X^m] D^(mc) vanishes for every m > 0:
halve even indices until the index is odd; the exponent stays even. -/
private lemma diagonal_even_multiplier (m c : ℕ) (hm : 0 < m) (hc : Even c) :
    (D ^ (m * c)).coeff m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨j, hj | hj⟩
    · have hlt : j < m := by omega
      have hjpos : 0 < j := by omega
      rw [hj, show 2 * j * c = (j * c) * 2 by ring, pow_mul, square_even]
      exact ih j hlt hjpos
    · obtain ⟨t, ht⟩ := hc
      rw [hj, ht, show (2 * j + 1) * (t + t) = ((2 * j + 1) * t) * 2 by ring, pow_mul,
        square_odd]

/-- D satisfies the source condition for odd n. -/
private lemma d_condition_odd (j : ℕ) :
    (D ^ ((2 * j + 1) ^ 2)).coeff (2 * j + 1 + 1) = 0 := by
  rw [show (2 * j + 1) ^ 2 = 2 * ((j + 1) * (2 * j)) + 1 by ring,
    show 2 * j + 1 + 1 = 2 * (j + 1) by ring, odd_power_even]
  exact diagonal_even_multiplier _ _ (by omega) ⟨j, by ring⟩

/-- D satisfies the derivative form of the source condition for even n > 0. -/
private lemma d_condition_even (j : ℕ) (hj : 0 < j) :
    (D ^ ((2 * j) ^ 2 - 1) * derivative (ZMod 2) D).coeff (2 * j) = 0 := by
  have he : (2 * j) ^ 2 - 1 + 2 = 2 * (j * (2 * j)) + 1 := by
    have h1 : 1 ≤ (2 * j) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : (2 * j) ^ 2 = 2 * (j * (2 * j)) := by ring
    omega
  rw [d_derivative, ← pow_add, he, odd_power_even]
  exact diagonal_even_multiplier _ _ hj ⟨j, by ring⟩

private lemma map_derivative (F : PowerSeries ℤ) :
    (derivative ℤ F).map (Int.castRingHom (ZMod 2)) =
      derivative (ZMod 2) (F.map (Int.castRingHom (ZMod 2))) := by
  ext n
  simp [coeff_derivative, coeff_map]

private lemma identifies : (PowerSeries.mk a).map (Int.castRingHom (ZMod 2)) = D := by
  let F := (PowerSeries.mk a).map (Int.castRingHom (ZMod 2))
  have f0 : F.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [F, coeff_map, first_zero]
  have d0 : D.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simpa using d_even 0
  have f1 : F.coeff 1 = 1 := by simp [F, coeff_map, first_one]
  have d1 : D.coeff 1 = 1 := by
    have h := d_odd 0
    rw [show 2 * 0 + 1 = 1 by rfl, coeff_zero_eq_constantCoeff_apply, d0] at h
    exact h
  change F = D
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 1 < n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 0 < m := by omega
      rcases Nat.even_or_odd' m with ⟨j, hj | hj⟩
      · -- even m: the derivative form, with the odd multiplier m + 1
        have hF : (F ^ (m ^ 2 - 1) * derivative (ZMod 2) F).coeff m = 0 := by
          dsimp [F]
          rw [← map_derivative, ← map_pow, ← map_mul, coeff_map, source_derivative m hm,
            map_zero]
        have hD := d_condition_even j (by omega)
        rw [← hj] at hD
        have hd := derivative_difference F D d0 m (m ^ 2 - 1) ih
        have hmul : ((m : ZMod 2) + 1) = 1 := by
          rw [hj]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
        rw [hF, hD, sub_self, hmul, one_mul] at hd
        exact sub_eq_zero.mp hd.symm
      · -- odd m: the power condition, with the odd multiplier m²
        have hF : (F ^ (m ^ 2)).coeff (m + 1) = 0 := by
          dsimp [F]
          rw [← map_pow, coeff_map, source_condition m hm, map_zero]
        have hD := d_condition_odd j
        rw [← hj] at hD
        have hd := power_difference F D f0 d0 (m + 1) (m ^ 2) ih
        have hmul : ((m ^ 2 : ℕ) : ZMod 2) = 1 := by
          rw [hj]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
        rw [hF, hD, sub_self, hmul, one_mul] at hd
        exact sub_eq_zero.mp hd.symm
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · simpa [coeff_zero_eq_constantCoeff] using f0.trans d0.symm
      · exact f1.trans d1.symm

lemma parity (n : ℕ) : Odd (a n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  classical
  have hc := congrArg (PowerSeries.coeff (R := ZMod 2) n) identifies
  rw [coeff_map, coeff_mk, d_coeff] at hc
  change (a n : ZMod 2) = _ at hc
  have he : (a n : ZMod 2) ≠ 0 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
    rw [hc]
    split_ifs <;> simp_all
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  change (¬ (2 : ℤ) ∣ a n) ↔ _ at he
  rwa [← even_iff_two_dvd, Int.not_even_iff_odd] at he

end OMA.A229044

open OMA.S_oeis_a229044

theorem OMA.solution : type_of% @OMA.S_oeis_a229044.main := by
  exact OMA.A229044.parity
