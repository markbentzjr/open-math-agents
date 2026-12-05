import OMAStatements.S_oeis_a078532
import Mathlib

-- With A = ∑ a_k X^k the hypothesis reads A^n (1 - n² X A) = 1. Put U = X A. A formal residue computation
-- (Lagrange inversion) gives N a_{N-1} = [u^(N-1)] F(u) whenever A^N = F(U); for N = n, 2n one has
-- F(u) = (1 - n² u)^(-1), (1 - n² u)^(-2).

namespace OMA.A078532

open PowerSeries

noncomputable def der (f : ℚ⟦X⟧) : ℚ⟦X⟧ := derivative ℚ f

lemma D_one : der 1 = 0 := (derivative ℚ).map_one_eq_zero

lemma D_mul (f g : ℚ⟦X⟧) : der (f * g) = f • der g + g • der f := (derivative ℚ).leibniz f g

lemma coeff_D (f : ℚ⟦X⟧) (n : ℕ) : coeff n (der f) = coeff (n + 1) f * (n + 1) :=
  coeff_derivative f n

lemma D_X : der X = 1 := derivative_X

lemma residue (A B : ℚ⟦X⟧) (hAB : A * B = 1) (r : ℕ) (hr : 1 ≤ r) :
    coeff r (B ^ (r + 1) * der (X * A)) = 0 := by
  have hD : der (X * A) = A + X * der A := by
    rw [D_mul]
    rw [D_X]
    simp only [smul_eq_mul]
    ring
  have hDB : ∀ q : ℕ, der (B ^ q) = -(q : ℚ⟦X⟧) * B ^ (q + 1) * der A := by
    have h1 : der (A * B) = 0 := by rw [hAB]; exact D_one
    rw [D_mul] at h1
    simp only [smul_eq_mul] at h1
    have h2 : der B = -(B ^ 2) * der A := by
      calc der B = B * (A * der B + B * der A)
            - B ^ 2 * der A + (1 - A * B) * der B := by ring
        _ = _ := by rw [h1, hAB]; ring
    intro q
    induction q with
    | zero => simp [D_one]
    | succ q ih =>
      rw [pow_succ, D_mul, ih, h2]
      simp only [smul_eq_mul]
      push_cast
      ring
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have e1 : B ^ (s + 1 + 1) * der (X * A) =
      B ^ (s + 1) + X * (B ^ (s + 1 + 1) * der A) := by
    rw [hD]
    calc _ = B ^ (s + 1) * (A * B) + X * (B ^ (s + 1 + 1) * der A) := by ring
      _ = _ := by rw [hAB, mul_one]
  rw [e1, map_add, coeff_succ_X_mul]
  have e2 := congrArg (coeff s) (hDB (s + 1))
  rw [coeff_D] at e2
  have e3 : -((s + 1 : ℕ) : ℚ⟦X⟧) * B ^ (s + 1 + 1) * der A =
      C (-((s : ℚ) + 1)) * (B ^ (s + 1 + 1) * der A) := by
    push_cast
    simp
    ring
  rw [e3, coeff_C_mul] at e2
  have hs : (s : ℚ) + 1 ≠ 0 := by positivity
  have : (coeff (s + 1) (B ^ (s + 1)) + coeff s (B ^ (s + 1 + 1) * der A)) * ((s : ℚ) + 1) = 0 := by
    linarith
  exact (mul_eq_zero.1 this).resolve_right hs

lemma lagrange (A R : ℚ⟦X⟧) (hA : constantCoeff A = 1) (k : ℕ) (f : ℕ → ℚ)
    (h : A ^ (k + 1) = ∑ i ∈ Finset.range (k + 1), C (f i) * (X * A) ^ i + X ^ (k + 1) * R) :
    ((k : ℚ) + 1) * coeff k A = f k := by
  have hne : constantCoeff A ≠ 0 := by rw [hA]; exact one_ne_zero
  have hAB : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hne
  set B := A⁻¹ with hB
  have hB0 : constantCoeff B = 1 := by
    have := congrArg constantCoeff hAB
    simpa [hA] using this
  set D := der (X * A) with hD
  have hD0 : coeff k D = ((k : ℚ) + 1) * coeff k A := by
    rw [hD, coeff_D, coeff_succ_X_mul]; ring
  have e : D = ∑ i ∈ Finset.range (k + 1), C (f i) * (X ^ i * (B ^ (k + 1 - i) * D))
      + X ^ (k + 1) * (R * B ^ (k + 1) * D) := by
    have h1 : D = A ^ (k + 1) * B ^ (k + 1) * D := by rw [← mul_pow, hAB, one_pow, one_mul]
    conv_lhs => rw [h1, h]
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ k + 1 := by have := Finset.mem_range.1 hi; omega
      have h2 : B ^ (k + 1) = B ^ i * B ^ (k + 1 - i) := by rw [← pow_add]; congr 1; omega
      rw [h2, mul_pow]
      calc _ = C (f i) * (X ^ i * ((A * B) ^ i * (B ^ (k + 1 - i) * D))) := by rw [mul_pow]; ring
        _ = _ := by rw [hAB, one_pow, one_mul]
    · ring
  rw [← hD0, e, map_add, map_sum, Finset.sum_eq_single k]
  · rw [coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, coeff_X_pow_mul', if_neg (by omega)]
    have : D = A + X * der A := by
      rw [hD, D_mul]
      rw [D_X]
      simp only [smul_eq_mul]
      ring
    simp [this, hA, hB0]
  · intro i hi hik
    have hi' : i < k := by have := Finset.mem_range.1 hi; omega
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos hi'.le, show k + 1 - i = (k - i) + 1 by omega,
      residue A B hAB (k - i) (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma geom1 (z : ℚ⟦X⟧) (k : ℕ) : (1 - z) * ∑ i ∈ Finset.range (k + 1), z ^ i = 1 - z ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma geom2 (z : ℚ⟦X⟧) (k : ℕ) :
    (1 - z) ^ 2 * ∑ i ∈ Finset.range (k + 1), ((i : ℚ⟦X⟧) + 1) * z ^ i =
      1 - z ^ (k + 1) * ((k + 2) - (k + 1) * z) := by
  induction k with
  | zero => simp; ring
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma powPS_eq (a : ℕ → ℤ) (m k : ℕ) :
    ((OMA.S_oeis_a078532.powPS a m k : ℤ) : ℚ) = coeff k ((PowerSeries.mk fun i => (a i : ℚ)) ^ m) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [OMA.S_oeis_a078532.powPS]
    | succ k => simp [OMA.S_oeis_a078532.powPS, coeff_one]
  | succ m ih =>
    rw [OMA.S_oeis_a078532.powPS, OMA.S_oeis_a078532.mulPS, pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i ((PowerSeries.mk fun i => (a i : ℚ)) ^ m) * coeff j (PowerSeries.mk fun i => (a i : ℚ)))]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih, coeff_mk]

end OMA.A078532

open PowerSeries OMA.A078532 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078532.main := by
  intro n hn a ha0 h
  set A : ℚ⟦X⟧ := PowerSeries.mk fun i => (a i : ℚ) with hA
  have hA0 : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hA, coeff_mk, ha0]; simp
  set z : ℚ⟦X⟧ := C ((n : ℚ) ^ 2) * (X * A) with hz
  have key : A ^ n * (1 - z) = 1 := by
    have h1 : A ^ n - X * (C ((n : ℚ) ^ 2) * A ^ (n + 1)) = 1 := by
      ext k
      cases k with
      | zero => simp [hA0]
      | succ k =>
        have h2 := h (k + 1) (by omega)
        rw [Nat.add_sub_cancel] at h2
        have h3 : ((OMA.S_oeis_a078532.powPS a n (k + 1) : ℤ) : ℚ) =
            (n : ℚ) ^ 2 * ((OMA.S_oeis_a078532.powPS a (n + 1) k : ℤ) : ℚ) := by
          have : OMA.S_oeis_a078532.powPS a n (k + 1) =
              (n : ℤ) ^ 2 * OMA.S_oeis_a078532.powPS a (n + 1) k := by linarith
          exact_mod_cast this
        rw [powPS_eq, powPS_eq] at h3
        rw [map_sub, coeff_succ_X_mul, coeff_C_mul, h3, coeff_one, if_neg (by omega), sub_self]
    calc A ^ n * (1 - z) = A ^ n - X * (C ((n : ℚ) ^ 2) * A ^ (n + 1)) := by rw [hz]; ring
      _ = 1 := h1
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have ck : ∀ k, coeff k A = (a k : ℚ) := fun k => by rw [hA, coeff_mk]
  constructor
  · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e : A ^ (k + 1) = ∑ i ∈ Finset.range (k + 1), C (((n : ℚ) ^ 2) ^ i) * (X * A) ^ i
        + X ^ (k + 1) * (A ^ (k + 1) * (C ((n : ℚ) ^ 2) * A) ^ (k + 1)) := by
      have g := geom1 z k
      have e0 : ∑ i ∈ Finset.range (k + 1), C (((n : ℚ) ^ 2) ^ i) * (X * A) ^ i =
          ∑ i ∈ Finset.range (k + 1), z ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hz, map_pow, ← mul_pow]
      have e1 : X ^ (k + 1) * (A ^ (k + 1) * (C ((n : ℚ) ^ 2) * A) ^ (k + 1)) =
          A ^ n * z ^ (k + 1) := by
        rw [hz, ← hk, mul_pow, mul_pow, mul_pow]; ring
      rw [e0, e1, ← hk]
      calc A ^ n = A ^ n * (1 - z ^ n) + A ^ n * z ^ n := by ring
        _ = A ^ n * ((1 - z) * ∑ i ∈ Finset.range n, z ^ i) + A ^ n * z ^ n := by
            rw [hk, g]
        _ = A ^ n * (1 - z) * ∑ i ∈ Finset.range n, z ^ i + A ^ n * z ^ n := by ring
        _ = _ := by rw [key, one_mul]
    have l := lagrange A _ hA0 k _ e
    rw [ck] at l
    have hk1 : (k : ℚ) + 1 = n := by rw [hk]; push_cast; ring
    rw [hk1] at l
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have l2 : (a (m + 1) : ℚ) = (n : ℚ) ^ (2 * m + 1) := by
      apply mul_left_cancel₀ hn0
      rw [l]; ring
    rw [show n - 1 = m + 1 by omega, show 2 * n - 3 = 2 * m + 1 by omega]
    exact_mod_cast l2
  · obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 1 := ⟨2 * n - 1, by omega⟩
    have e : A ^ (k + 1) = ∑ i ∈ Finset.range (k + 1),
          C (((i : ℚ) + 1) * ((n : ℚ) ^ 2) ^ i) * (X * A) ^ i
        + X ^ (k + 1) * (A ^ (k + 1) * (C ((n : ℚ) ^ 2) * A) ^ (k + 1) * (((k : ℚ⟦X⟧) + 2) - ((k : ℚ⟦X⟧) + 1) * z)) := by
      have g := geom2 z k
      have e0 : ∑ i ∈ Finset.range (k + 1), C (((i : ℚ) + 1) * ((n : ℚ) ^ 2) ^ i) * (X * A) ^ i =
          ∑ i ∈ Finset.range (k + 1), ((i : ℚ⟦X⟧) + 1) * z ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hz, map_mul, map_add, map_natCast, map_one, map_pow C, mul_assoc, ← mul_pow]
      have e1 : X ^ (k + 1) * (A ^ (k + 1) * (C ((n : ℚ) ^ 2) * A) ^ (k + 1) * (((k : ℚ⟦X⟧) + 2) - ((k : ℚ⟦X⟧) + 1) * z)) =
          A ^ (k + 1) * (z ^ (k + 1) * (((k : ℚ⟦X⟧) + 2) - ((k : ℚ⟦X⟧) + 1) * z)) := by
        rw [hz, mul_pow, mul_pow, mul_pow]; ring
      have key2 : A ^ (k + 1) * (1 - z) ^ 2 = 1 := by
        rw [← hk, mul_comm 2 n, pow_mul, ← mul_pow, key, one_pow]
      rw [e0, e1]
      calc A ^ (k + 1) = A ^ (k + 1) * (1 - z ^ (k + 1) * (((k : ℚ⟦X⟧) + 2) - ((k : ℚ⟦X⟧) + 1) * z))
            + A ^ (k + 1) * (z ^ (k + 1) * (((k : ℚ⟦X⟧) + 2) - ((k : ℚ⟦X⟧) + 1) * z)) := by ring
        _ = A ^ (k + 1) * (1 - z) ^ 2 * ∑ i ∈ Finset.range (k + 1), ((i : ℚ⟦X⟧) + 1) * z ^ i
            + A ^ (k + 1) * (z ^ (k + 1) * (((k : ℚ⟦X⟧) + 2) - ((k : ℚ⟦X⟧) + 1) * z)) := by rw [← g]; ring
        _ = _ := by rw [key2, one_mul]
    have l := lagrange A _ hA0 k _ e
    rw [ck] at l
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have l2 : (a k : ℚ) = (n : ℚ) ^ (2 * k) := by
      apply mul_left_cancel₀ hk1
      rw [l, pow_mul]
    rw [show 2 * n - 1 = k by omega, show 4 * n - 2 = 2 * k by omega]
    exact_mod_cast l2
