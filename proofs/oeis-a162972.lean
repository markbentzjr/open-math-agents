import OMAStatements.S_oeis_a162972
open OMA.S_oeis_a162972 PowerSeries

namespace OMA_A162972_Proof

noncomputable def E (n : ℕ) : ℚ := coeff n expNeg
noncomputable def L (n : ℕ) : ℚ := coeff n logOneSub
noncomputable def P (n : ℕ) : ℚ := coeff n (expNeg * logOneSub)
noncomputable def Q (n : ℕ) : ℚ := coeff n (expNeg * geom)
noncomputable def F (n : ℕ) : ℚ := coeff n egf

noncomputable def d (n : ℕ) : ℚ := (n.factorial : ℚ) * E n
noncomputable def l (n : ℕ) : ℚ := (n.factorial : ℚ) * L n
noncomputable def p (n : ℕ) : ℚ := (n.factorial : ℚ) * P n
noncomputable def q (n : ℕ) : ℚ := (n.factorial : ℚ) * Q n

theorem geom_eq : geom = 1 + X * geom := by
  ext n
  cases n <;> simp [geom, coeff_succ_X_mul]

theorem d_eq (n : ℕ) : d n = (-1) ^ n := by
  unfold d E expNeg
  rw [coeff_mk]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem dexp : d⁄dX ℚ expNeg = -expNeg := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [expNeg, coeff_mk]
  rw [Nat.factorial_succ]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem dlog : d⁄dX ℚ logOneSub = -geom := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [logOneSub, geom, coeff_mk, if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

theorem P_rel (n : ℕ) : ((n : ℚ) + 1) * P (n + 1) = -P n - Q n := by
  have h := congrArg (coeff n) ((d⁄dX ℚ).leibniz expNeg logOneSub)
  rw [coeff_derivative, dlog, dexp] at h
  simp only [smul_eq_mul, map_add, mul_neg, map_neg] at h
  unfold P Q
  linarith [h, show coeff n (logOneSub * expNeg) = coeff n (expNeg * logOneSub) by rw [mul_comm]]

theorem Q_rel (n : ℕ) : Q (n + 1) = Q n + E (n + 1) := by
  unfold Q E
  conv_lhs => rw [geom_eq, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
  ring

theorem F_rel (n : ℕ) : F (n + 1) = F n + E n + P (n + 1) - L (n + 1) := by
  unfold F E P L egf
  conv_lhs => rw [geom_eq, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
  simp only [map_add, map_sub, sub_mul, one_mul, coeff_succ_X_mul]
  ring

theorem L_succ (n : ℕ) : L (n + 1) = -1 / ((n : ℚ) + 1) := by
  unfold L logOneSub
  rw [coeff_mk, if_neg (Nat.succ_ne_zero n)]
  push_cast; ring

theorem ra (j : ℕ) : a (j + 1) = ((j : ℚ) + 1) * a j + ((j : ℚ) + 1) * d j + p (j + 1) - l (j + 1) := by
  have h := F_rel j
  unfold F at h
  unfold a d p l
  rw [h, Nat.factorial_succ]
  push_cast
  ring

theorem rp (j : ℕ) : p (j + 1) = -p j - q j := by
  have h := P_rel j
  unfold p q
  rw [Nat.factorial_succ]
  push_cast
  linear_combination (j.factorial : ℚ) * h

theorem rq (j : ℕ) : q (j + 1) = ((j : ℚ) + 1) * q j + d (j + 1) := by
  have h := Q_rel j
  unfold q d
  rw [h, Nat.factorial_succ]
  push_cast
  ring

theorem rd (j : ℕ) : d (j + 1) = -d j := by
  rw [d_eq, d_eq]; ring

theorem rl (j : ℕ) : l (j + 2) = ((j : ℚ) + 1) * l (j + 1) := by
  unfold l
  rw [L_succ, L_succ, Nat.factorial_succ (j + 1)]
  push_cast
  field_simp

theorem sol : type_of% @main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp only [Nat.reduceSubDiff]
  have a1 := ra m; have a2 := ra (m + 1); have a3 := ra (m + 2); have a4 := ra (m + 3)
  have a5 := ra (m + 4); have a6 := ra (m + 5); have a7 := ra (m + 6)
  have p2 := rp (m + 1); have p3 := rp (m + 2); have p4 := rp (m + 3); have p5 := rp (m + 4)
  have p6 := rp (m + 5); have p7 := rp (m + 6)
  have q2 := rq (m + 1); have q3 := rq (m + 2); have q4 := rq (m + 3); have q5 := rq (m + 4)
  have q6 := rq (m + 5)
  have d1 := rd m; have d2 := rd (m + 1); have d3 := rd (m + 2); have d4 := rd (m + 3)
  have d5 := rd (m + 4); have d6 := rd (m + 5)
  have l2 := rl m; have l3 := rl (m + 1); have l4 := rl (m + 2); have l5 := rl (m + 3)
  have l6 := rl (m + 4); have l7 := rl (m + 5)
  push_cast at *
  linear_combination
    ((m : ℚ) + 1) * ((m : ℚ) + 2) * a1 + ((m : ℚ) + 1) ^ 2 * ((m : ℚ) + 2) * d1
    + 4 * ((m : ℚ) + 2) ^ 2 * a2 + ((m : ℚ) + 1) * ((m : ℚ) + 2) * p2 + ((m : ℚ) + 1) * q2
    + ((m : ℚ) + 2) * ((m : ℚ) + 3) * (3 * (m : ℚ) + 5) * d2 + ((m : ℚ) + 2) * l2
    + (6 * (m : ℚ) ^ 2 + 28 * m + 33) * a3 + ((m : ℚ) + 2) * (3 * (m : ℚ) + 7) * p3
    + (3 * (m : ℚ) + 5) * q3 + ((m : ℚ) + 2) * (3 * (m : ℚ) ^ 2 + 20 * m + 35) * d3
    + (4 * (m : ℚ) + 9) * l3
    + 2 * ((m : ℚ) + 3) * (2 * (m : ℚ) + 3) * a4 + (3 * (m : ℚ) ^ 2 + 15 * m + 19) * p4
    + 3 * ((m : ℚ) + 2) * q4 + ((m : ℚ) ^ 3 + 8 * (m : ℚ) ^ 2 + 18 * m + 7) * d4
    + 2 * (3 * (m : ℚ) + 7) * l4
    + ((m : ℚ) ^ 2 + m - 8) * a5 + ((m : ℚ) ^ 2 + 3 * m - 1) * p5 + ((m : ℚ) + 1) * q5
    + (-2 * (m : ℚ) ^ 2 - 18 * m - 41) * d5 + 4 * ((m : ℚ) + 2) * l5
    + (-2 * ((m : ℚ) + 3)) * a6 + (-2 * (m : ℚ) - 7) * p6 + (-1) * q6 + ((m : ℚ) + 6) * d6
    + (m : ℚ) * l6
    + a7 + p7 + (-1) * l7

end OMA_A162972_Proof


theorem OMA.solution : type_of% @OMA.S_oeis_a162972.main := OMA_A162972_Proof.sol
