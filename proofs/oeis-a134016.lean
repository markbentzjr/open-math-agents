import OMAStatements.S_oeis_a134016

open PowerSeries (C X coeff_C_mul coeff_X_pow coeff_mk coeff_mul_C coeff_mul_X_pow' mk)

-- Problem: A134016: Inverse score permutation of an Fibonacci -anti-Fibonacci zero sum game of 2 X 2 matrices.
-- Upstream: formal-conjectures statements/oeis-a134016.lean:0 (declaration OMA.S_oeis_a134016.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: the step w -> p.M.w maps (w0, w1, w2, w3) to (3w2 + w3, w2, w0 + w1, w1). Applied
-- twice it gives (3w0 + 4w1, w0 + w1, 4w2 + w3, w2), and four times
-- (13w0 + 16w1, 4w0 + 5w1, 17w2 + 4w3, 4w2 + w3), which is 4 times the double step plus w itself
-- (the square of p.M satisfies X^2 - 4X - 1 = 0). So v(k+5) = 4v(k+3) + v(k+1), and summing the
-- entries a(k+5) = 4a(k+3) + a(k+1). The g.f. follows by comparing coefficients, with
-- a(0..4) = 0, 2, 6, 10, 23.

open OMA.S_oeis_a134016 in
theorem OMA.solution : type_of% @OMA.S_oeis_a134016.main := by
  have st : ∀ k, v (k + 2) 0 = 3 * v (k + 1) 2 + v (k + 1) 3 ∧ v (k + 2) 1 = v (k + 1) 2 ∧
      v (k + 2) 2 = v (k + 1) 0 + v (k + 1) 1 ∧ v (k + 2) 3 = v (k + 1) 1 := fun k => by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, M, p]
  have hA : ∀ n, a n = v n 0 + v n 1 + v n 2 + v n 3 := fun n => by
    simp [a, Fin.sum_univ_four, add_assoc]
  have key : ∀ k, a (k + 5) = 4 * a (k + 3) + a (k + 1) := fun k => by
    obtain ⟨a0, a1, a2, a3⟩ := st (k + 3)
    obtain ⟨b0, b1, b2, b3⟩ := st (k + 2)
    obtain ⟨c0, c1, c2, c3⟩ := st (k + 1)
    obtain ⟨d0, d1, d2, d3⟩ := st k
    rw [hA, hA, hA]
    linarith
  have hrec : ∀ n : ℕ, 5 ≤ n → a n = 4 * a (n - 2) + a (n - 4) := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    exact key k
  refine ⟨hrec, ?_⟩
  have h : ∀ m, 5 ≤ m → (a m : ℚ) = 4 * a (m - 2) + a (m - 4) := fun m hm => by exact_mod_cast hrec m hm
  have v4 : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 6 ∧ a 3 = 10 ∧ a 4 = 23 := by decide +kernel
  obtain ⟨q0, q1, q2, q3, q4⟩ := v4
  have q0 : (a 0 : ℚ) = 0 := by exact_mod_cast q0
  have q1 : (a 1 : ℚ) = 2 := by exact_mod_cast q1
  have q2 : (a 2 : ℚ) = 6 := by exact_mod_cast q2
  have q3 : (a 3 : ℚ) = 10 := by exact_mod_cast q3
  have q4 : (a 4 : ℚ) = 23 := by exact_mod_cast q4
  have e : mk (fun n => (a n : ℚ)) * (X ^ 4 + 4 * X ^ 2 - 1) =
      mk (fun n => (a n : ℚ)) * X ^ 4
        + (C : ℚ →+* PowerSeries ℚ) 4 *
          (mk (fun n => (a n : ℚ)) * X ^ 2)
        - mk (fun n => (a n : ℚ)) := by
    rw [map_ofNat (C : ℚ →+* PowerSeries ℚ) 4]
    ring
  have e2 : (X * (X ^ 3 - 2 * X ^ 2 - 6 * X - 2) :
      PowerSeries ℚ) =
      X ^ 4 - X ^ 3 * (C : ℚ →+* PowerSeries ℚ) 2
        - X ^ 2 * (C : ℚ →+* PowerSeries ℚ) 6
        - X ^ 1 * (C : ℚ →+* PowerSeries ℚ) 2 := by
    rw [map_ofNat (C : ℚ →+* PowerSeries ℚ) 2,
      map_ofNat (C : ℚ →+* PowerSeries ℚ) 6]
    ring
  rw [e, e2]
  ext m
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow, coeff_mul_C]
  rcases Nat.lt_or_ge m 5 with hm | hm
  · interval_cases m
    · norm_num [q0]
    · norm_num [q1]
    · norm_num [q0, q2]
    · norm_num [q1, q3]
    · norm_num [q0, q2, q4]
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [h m hm]
