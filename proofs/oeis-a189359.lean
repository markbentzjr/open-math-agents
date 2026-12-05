import OMAStatements.S_oeis_a189359
namespace OMA.P_oeis_a189359

open OMA.S_oeis_a189359

/-- Factor `1 - (1 - X)^r` has constant term `0`. -/
private lemma one_sub_pow_coeff0 (r : ℕ) :
    PowerSeries.coeff 0 (1 - (1 - PowerSeries.X : PowerSeries ℚ) ^ r) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, map_pow, map_sub, map_one,
      PowerSeries.constantCoeff_X, sub_zero, one_pow, sub_self]

/-- Factor `1 - (1 - X)^r` is divisible by `X`. -/
private lemma X_dvd_one_sub_pow (r : ℕ) :
    ∃ R : PowerSeries ℚ, 1 - (1 - PowerSeries.X : PowerSeries ℚ) ^ r = PowerSeries.X * R := by
  refine ⟨PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) (1 - (1 - PowerSeries.X : PowerSeries ℚ) ^ r)), ?_⟩
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [one_sub_pow_coeff0, PowerSeries.coeff_zero_X_mul]
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

/-- Telescoping identity for any `Q` satisfying `IsCF189359 Q`:
`Q k = 1 + (1 - (1-X)^(2k+2)) + (1 - (1-X)^(2k+2)) * (1 - (1-X)^(2k+3)) * Q (k+1)`. -/
private lemma cf_telescope {Q : ℕ → PowerSeries ℚ} (hQ : IsCF189359 Q) (k : ℕ) :
    Q k = 1 + (1 - (1 - PowerSeries.X) ^ (2 * k + 2)) +
      (1 - (1 - PowerSeries.X) ^ (2 * k + 2)) *
        (1 - (1 - PowerSeries.X) ^ (2 * k + 3)) * Q (k + 1) := by
  rcases hQ k with ⟨_, D1, D2, _, _, hD2, hD1, hQk⟩
  let a : PowerSeries ℚ := 1 - (1 - PowerSeries.X) ^ (2 * k + 2)
  let b : PowerSeries ℚ := 1 - (1 - PowerSeries.X) ^ (2 * k + 3)
  have h1 : D1 * (b * Q (k + 1) + 1) = 1 := by
    have h := congrArg (· * Q (k + 1)) hD1
    calc D1 * (b * Q (k + 1) + 1)
        = D1 * (D2 * Q (k + 1)) := by rw [hD2]
      _ = D1 * D2 * Q (k + 1) := by ring
      _ = (D2 - b) * Q (k + 1) := h
      _ = D2 * Q (k + 1) - b * Q (k + 1) := by ring
      _ = (b * Q (k + 1) + 1) - b * Q (k + 1) := by rw [hD2]
      _ = 1 := by ring
  have h2 := congrArg (· * (b * Q (k + 1) + 1)) hQk
  have h3 : Q k - 1 = a * (b * Q (k + 1) + 1) := by
    calc Q k - 1
        = (Q k - 1) * 1 := by ring
      _ = (Q k - 1) * (D1 * (b * Q (k + 1) + 1)) := by rw [h1]
      _ = (Q k - 1) * D1 * (b * Q (k + 1) + 1) := by ring
      _ = a * (b * Q (k + 1) + 1) := h2
  calc Q k = (Q k - 1) + 1 := by ring
    _ = a * (b * Q (k + 1) + 1) + 1 := by rw [h3]
    _ = 1 + a + a * b * Q (k + 1) := by ring

/-- Shifted product `P k m = ∏_{j=0}^{m-1} (1 - (1 - X)^(2k + 2 + j))`. -/
private noncomputable def P (k m : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range m, (1 - (1 - PowerSeries.X) ^ (2 * k + 2 + j))

/-- `P k m` is divisible by `X ^ m`. -/
private lemma X_pow_dvd_P (k m : ℕ) :
    ∃ R : PowerSeries ℚ, P k m = PowerSeries.X ^ m * R := by
  induction m with
  | zero =>
      exact ⟨1, by simp [P]⟩
  | succ m ih =>
      rcases ih with ⟨R, hR⟩
      rcases X_dvd_one_sub_pow (2 * k + 2 + m) with ⟨S, hS⟩
      refine ⟨R * S, ?_⟩
      rw [P, Finset.prod_range_succ, ← P, hR, hS, pow_succ]
      ring

private lemma coeff_P_eq_zero_of_lt {k m n : ℕ} (h : n < m) :
    PowerSeries.coeff n (P k m) = 0 := by
  rcases X_pow_dvd_P k m with ⟨R, hR⟩
  rw [hR, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

/-- Explicit solution `Q_sol k = ∑_{m ≥ 0} P k m` (truncated at `m = n` for `[X^n]`). -/
private noncomputable def Q_sol (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (P k m))

private lemma Q_sol_coeff_extend (k n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n (Q_sol k) = ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff n (P k m) := by
  simp only [Q_sol, PowerSeries.coeff_mk]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
  intro m _ hm
  have hlt : n < m := by
    simp only [Finset.mem_range] at hm
    omega
  exact coeff_P_eq_zero_of_lt hlt

/-- `P k (m + 2) = (1 - (1 - X)^(2k+2)) * (1 - (1 - X)^(2k+3)) * P (k + 1) m`. -/
private lemma P_add_two (k m : ℕ) :
    P k (m + 2) =
      (1 - (1 - PowerSeries.X) ^ (2 * k + 2)) *
        (1 - (1 - PowerSeries.X) ^ (2 * k + 3)) * P (k + 1) m := by
  induction m with
  | zero =>
      simp [P, Finset.prod_range_succ]
  | succ m ih =>
      have h1 : P k (m + 1 + 2) = P k (m + 2) * (1 - (1 - PowerSeries.X) ^ (2 * k + 2 + (m + 2))) := by
        rw [P, Finset.prod_range_succ, ← P]
      have h2 : P (k + 1) (m + 1) = P (k + 1) m * (1 - (1 - PowerSeries.X) ^ (2 * (k + 1) + 2 + m)) := by
        rw [P, Finset.prod_range_succ, ← P]
      have hexp : 2 * k + 2 + (m + 2) = 2 * (k + 1) + 2 + m := by omega
      rw [h1, ih, h2, hexp]; ring

/-- `coeff n (F * Q_sol k) = ∑ m ∈ range (n + 1), coeff n (F * P k m)`. -/
private lemma coeff_mul_Q_sol (F : PowerSeries ℚ) (k n : ℕ) :
    PowerSeries.coeff n (F * Q_sol k) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (F * P k m) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j (Q_sol k)) n]
  have hrew : ∀ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i F * PowerSeries.coeff (n - i) (Q_sol k) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff i F * PowerSeries.coeff (n - i) (P k m) := by
    intro i _
    rw [Q_sol_coeff_extend k (n - i) n (Nat.sub_le n i), Finset.mul_sum]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m _
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j (P k m)) n]

/-- `Q_sol` satisfies the same telescoping equation as `cf_telescope`. -/
private lemma Q_sol_telescope (k : ℕ) :
    Q_sol k = 1 + (1 - (1 - PowerSeries.X) ^ (2 * k + 2)) +
      (1 - (1 - PowerSeries.X) ^ (2 * k + 2)) *
        (1 - (1 - PowerSeries.X) ^ (2 * k + 3)) * Q_sol (k + 1) := by
  let a : PowerSeries ℚ := 1 - (1 - PowerSeries.X) ^ (2 * k + 2)
  let b : PowerSeries ℚ := 1 - (1 - PowerSeries.X) ^ (2 * k + 3)
  apply PowerSeries.ext; intro n
  rw [Q_sol_coeff_extend k n (n + 2) (by omega),
      Finset.sum_range_succ', Finset.sum_range_succ']
  have hP0 : P k 0 = 1 := by simp [P]
  have hP1 : P k 1 = a := by simp [P, a]
  rw [hP0, hP1, map_add, map_add, coeff_mul_Q_sol (a * b) (k + 1) n]
  have hsum : ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (P k (m + 1 + 1)) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (a * b * P (k + 1) m) := by
    apply Finset.sum_congr rfl; intro m _
    rw [show m + 1 + 1 = m + 2 from rfl, P_add_two k m]
  rw [hsum]; ring

/-- Uniqueness of the telescoping equation: any two solutions agree on all coefficients. -/
private lemma telescope_unique {Q1 Q2 : ℕ → PowerSeries ℚ}
    (h1 : ∀ k, Q1 k = 1 + (1 - (1 - PowerSeries.X) ^ (2 * k + 2)) +
      (1 - (1 - PowerSeries.X) ^ (2 * k + 2)) *
        (1 - (1 - PowerSeries.X) ^ (2 * k + 3)) * Q1 (k + 1))
    (h2 : ∀ k, Q2 k = 1 + (1 - (1 - PowerSeries.X) ^ (2 * k + 2)) +
      (1 - (1 - PowerSeries.X) ^ (2 * k + 2)) *
        (1 - (1 - PowerSeries.X) ^ (2 * k + 3)) * Q2 (k + 1)) :
    ∀ n k, PowerSeries.coeff n (Q1 k) = PowerSeries.coeff n (Q2 k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro k
      rw [h1 k, h2 k, map_add, map_add, map_add, map_add]
      congr 1
      let F : PowerSeries ℚ :=
        (1 - (1 - PowerSeries.X) ^ (2 * k + 2)) * (1 - (1 - PowerSeries.X) ^ (2 * k + 3))
      have hF0 : PowerSeries.coeff 0 F = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
            ← PowerSeries.coeff_zero_eq_constantCoeff, one_sub_pow_coeff0, zero_mul]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j (Q1 (k + 1))) n,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j (Q2 (k + 1))) n]
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hi0 : i = 0
      · rw [hi0, hF0, zero_mul, zero_mul]
      · have hlt : n - i < n := by omega
        rw [ih (n - i) hlt (k + 1)]

/-- Relation between `fishburnProd (m + 1)` and `X * P 0 m`. -/
private lemma fishburnProd_succ (m : ℕ) :
    fishburnProd (m + 1) = PowerSeries.X * P 0 m := by
  rw [fishburnProd, Finset.prod_range_succ', P]
  have h1 : (1 - (1 - PowerSeries.X : PowerSeries ℚ) ^ (0 + 1)) = PowerSeries.X := by ring
  rw [h1, mul_comm]
  congr 1
  apply Finset.prod_congr rfl; intro j _
  have hexp : j + 1 + 1 = 2 * 0 + 2 + j := by omega
  rw [hexp]

/-- `Q_sol 0 * X = fishburnShiftGF`. -/
private lemma Q_sol_zero_mul_X : Q_sol 0 * PowerSeries.X = fishburnShiftGF := by
  apply PowerSeries.ext; intro n
  rw [mul_comm, fishburnShiftGF, PowerSeries.coeff_mk]
  cases n with
  | zero =>
      rw [PowerSeries.coeff_zero_X_mul]; simp
  | succ n =>
      rw [coeff_mul_Q_sol PowerSeries.X 0 (n + 1), Finset.sum_range_succ]
      have hlast : PowerSeries.coeff (n + 1) (PowerSeries.X * P 0 (n + 1)) = 0 := by
        rw [PowerSeries.coeff_succ_X_mul]
        exact coeff_P_eq_zero_of_lt (Nat.lt_succ_self n)
      rw [hlast, add_zero]
      apply Finset.sum_congr rfl; intro m _
      rw [fishburnProd_succ m]

end OMA.P_oeis_a189359

theorem OMA.solution : type_of% @OMA.S_oeis_a189359.main := by
  intro Q A hQ hA
  have hQ0 : Q 0 = OMA.P_oeis_a189359.Q_sol 0 := by
    apply PowerSeries.ext; intro n
    exact OMA.P_oeis_a189359.telescope_unique
      (OMA.P_oeis_a189359.cf_telescope hQ) OMA.P_oeis_a189359.Q_sol_telescope n 0
  rw [hA, hQ0, OMA.P_oeis_a189359.Q_sol_zero_mul_X]
