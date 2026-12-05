import OMAStatements.S_oeis_a195572

namespace OMA.S_oeis_a195572

theorem c_succ (k : ℕ) : c (k + 1) = if k % 3 = 0 then 4 else 1 := by
  simp [c]

theorem P_step (k : ℕ) : P (k + 2) = (if k % 3 = 0 then 4 else 1) * P (k + 1) + P k := by
  rw [P, c_succ]

theorem Q_step (k : ℕ) : Q (k + 2) = (if k % 3 = 0 then 4 else 1) * Q (k + 1) + Q k := by
  rw [Q, c_succ]

theorem P_rec6 (n : ℕ) : P (n + 6) = 10 * P (n + 3) + P n := by
  have e2 : P (n + 2) = (if n % 3 = 0 then 4 else 1) * P (n + 1) + P n := P_step n
  have e3 : P (n + 3) = (if (n + 1) % 3 = 0 then 4 else 1) * P (n + 2) + P (n + 1) := P_step (n + 1)
  have e4 : P (n + 4) = (if (n + 2) % 3 = 0 then 4 else 1) * P (n + 3) + P (n + 2) := P_step (n + 2)
  have e5 : P (n + 5) = (if (n + 3) % 3 = 0 then 4 else 1) * P (n + 4) + P (n + 3) := P_step (n + 3)
  have e6 : P (n + 6) = (if (n + 4) % 3 = 0 then 4 else 1) * P (n + 5) + P (n + 4) := P_step (n + 4)
  split_ifs at e2 e3 e4 e5 e6 <;> omega

theorem Q_rec6 (n : ℕ) : Q (n + 6) = 10 * Q (n + 3) + Q n := by
  have e2 : Q (n + 2) = (if n % 3 = 0 then 4 else 1) * Q (n + 1) + Q n := Q_step n
  have e3 : Q (n + 3) = (if (n + 1) % 3 = 0 then 4 else 1) * Q (n + 2) + Q (n + 1) := Q_step (n + 1)
  have e4 : Q (n + 4) = (if (n + 2) % 3 = 0 then 4 else 1) * Q (n + 3) + Q (n + 2) := Q_step (n + 2)
  have e5 : Q (n + 5) = (if (n + 3) % 3 = 0 then 4 else 1) * Q (n + 4) + Q (n + 3) := Q_step (n + 3)
  have e6 : Q (n + 6) = (if (n + 4) % 3 = 0 then 4 else 1) * Q (n + 5) + Q (n + 4) := Q_step (n + 4)
  split_ifs at e2 e3 e4 e5 e6 <;> omega

/-- The difference of squares. -/
def d (n : ℕ) : ℤ := (P n : ℤ) ^ 2 - (Q n : ℤ) ^ 2

theorem d_rec (n : ℕ) : d (n + 9) = 101 * d (n + 6) + 101 * d (n + 3) - d n := by
  have h1 : (P (n + 6) : ℤ) = 10 * P (n + 3) + P n := by exact_mod_cast P_rec6 n
  have h2 : (P (n + 9) : ℤ) = 10 * P (n + 6) + P (n + 3) := by exact_mod_cast P_rec6 (n + 3)
  have g1 : (Q (n + 6) : ℤ) = 10 * Q (n + 3) + Q n := by exact_mod_cast Q_rec6 n
  have g2 : (Q (n + 9) : ℤ) = 10 * Q (n + 6) + Q (n + 3) := by exact_mod_cast Q_rec6 (n + 3)
  unfold d
  rw [h2, g2, h1, g1]
  ring

theorem pos (k : ℕ) : 1 ≤ P (k + 1) ∧ 1 ≤ Q (k + 1) := by
  induction k with
  | zero => simp [P, Q, c]
  | succ k ih =>
    have hc : 1 ≤ c (k + 1) := by rw [c_succ]; split_ifs <;> omega
    have e1 : P (k + 2) = c (k + 1) * P (k + 1) + P k := by rw [P]
    have e2 : Q (k + 2) = c (k + 1) * Q (k + 1) + Q k := by rw [Q]
    constructor
    · rw [e1]; nlinarith [ih.1]
    · rw [e2]; nlinarith [ih.2]

theorem det (k : ℕ) : ((P (k + 1) : ℤ) * Q k - P k * Q (k + 1) = 1) ∨
    ((P (k + 1) : ℤ) * Q k - P k * Q (k + 1) = -1) := by
  induction k with
  | zero => right; simp [P, Q, c]
  | succ k ih =>
    have e1 : P (k + 2) = c (k + 1) * P (k + 1) + P k := by rw [P]
    have e2 : Q (k + 2) = c (k + 1) * Q (k + 1) + Q k := by rw [Q]
    have key : (P (k + 2) : ℤ) * Q (k + 1) - P (k + 1) * Q (k + 2)
        = -((P (k + 1) : ℤ) * Q k - P k * Q (k + 1)) := by
      rw [e1, e2]; push_cast; ring
    rw [key]
    rcases ih with h | h
    · right; rw [h]
    · left; rw [h]; norm_num

theorem cop (k : ℕ) : IsCoprime (P (k + 1) : ℤ) (Q (k + 1) : ℤ) := by
  rcases det k with h | h
  · exact ⟨Q k, -(P k), by linear_combination h⟩
  · exact ⟨-(Q k), P k, by linear_combination (-1 : ℤ) * h⟩

theorem par (k : ℕ) :
    ((k + 1) % 6 = 0 → P (k + 1) % 2 = 1 ∧ Q (k + 1) % 2 = 0 ∧ P (k + 2) % 2 = 1 ∧ Q (k + 2) % 2 = 1) ∧
    ((k + 1) % 6 = 1 → P (k + 1) % 2 = 1 ∧ Q (k + 1) % 2 = 1 ∧ P (k + 2) % 2 = 1 ∧ Q (k + 2) % 2 = 0) ∧
    ((k + 1) % 6 = 2 → P (k + 1) % 2 = 1 ∧ Q (k + 1) % 2 = 0 ∧ P (k + 2) % 2 = 0 ∧ Q (k + 2) % 2 = 1) ∧
    ((k + 1) % 6 = 3 → P (k + 1) % 2 = 0 ∧ Q (k + 1) % 2 = 1 ∧ P (k + 2) % 2 = 1 ∧ Q (k + 2) % 2 = 1) ∧
    ((k + 1) % 6 = 4 → P (k + 1) % 2 = 1 ∧ Q (k + 1) % 2 = 1 ∧ P (k + 2) % 2 = 0 ∧ Q (k + 2) % 2 = 1) ∧
    ((k + 1) % 6 = 5 → P (k + 1) % 2 = 0 ∧ Q (k + 1) % 2 = 1 ∧ P (k + 2) % 2 = 1 ∧ Q (k + 2) % 2 = 0) := by
  induction k with
  | zero => simp [P, Q, c]
  | succ k ih =>
    have e1 : P (k + 3) = (if (k + 1) % 3 = 0 then 4 else 1) * P (k + 2) + P (k + 1) := P_step (k + 1)
    have e2 : Q (k + 3) = (if (k + 1) % 3 = 0 then 4 else 1) * Q (k + 2) + Q (k + 1) := Q_step (k + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at ih e1 e2 ⊢
    split_ifs at e1 e2 <;> omega

theorem numLemma (a e : ℤ) (he : 0 < e) (h : IsCoprime a e) : ((a : ℚ) / (e : ℚ)).num = a :=
  Rat.num_div_eq_of_coprime he (Int.isCoprime_iff_gcd_eq_one.mp h)

theorem bg (k : ℕ) : b (k + 1) * (if (k + 1) % 3 = 1 then 2 else 1) = d (k + 1) := by
  have hp := (pos k).1
  have hq := (pos k).2
  have hc := cop k
  have hpar := par k
  have hPz : (0 : ℤ) < P (k + 1) := by exact_mod_cast hp
  have hQz : (0 : ℤ) < Q (k + 1) := by exact_mod_cast hq
  have hfrac : (((P (k + 1) : ℚ) ^ 2 - (Q (k + 1) : ℚ) ^ 2) / (2 * P (k + 1) * Q (k + 1)))
      = ((d (k + 1) : ℤ) : ℚ) / ((2 * ((P (k + 1) : ℤ) * Q (k + 1)) : ℤ) : ℚ) := by
    unfold d; push_cast; ring_nf
  have cdP : IsCoprime (d (k + 1)) (P (k + 1) : ℤ) := by
    have h1 : IsCoprime (-((Q (k + 1) : ℤ) ^ 2)) (P (k + 1) : ℤ) :=
      (hc.symm.pow_left).neg_left
    have h2 := h1.add_mul_left_left (P (k + 1) : ℤ)
    have h3 : d (k + 1) = -((Q (k + 1) : ℤ) ^ 2) + (P (k + 1) : ℤ) * P (k + 1) := by
      unfold d; ring
    rw [h3]; exact h2
  have cdQ : IsCoprime (d (k + 1)) (Q (k + 1) : ℤ) := by
    have h1 : IsCoprime ((P (k + 1) : ℤ) ^ 2) (Q (k + 1) : ℤ) := hc.pow_left
    have h2 := h1.add_mul_left_left (-(Q (k + 1) : ℤ))
    have h3 : d (k + 1) = (P (k + 1) : ℤ) ^ 2 + (Q (k + 1) : ℤ) * (-(Q (k + 1) : ℤ)) := by
      unfold d; ring
    rw [h3]; exact h2
  have hPQ : (0 : ℤ) < 2 * ((P (k + 1) : ℤ) * Q (k + 1)) := by positivity
  have hbdef : b (k + 1) = (((P (k + 1) : ℚ) ^ 2 - (Q (k + 1) : ℚ) ^ 2) / (2 * P (k + 1) * Q (k + 1))).num := rfl
  by_cases h1 : (k + 1) % 3 = 1
  · -- both odd
    have ho : P (k + 1) % 2 = 1 ∧ Q (k + 1) % 2 = 1 := by omega
    obtain ⟨s, hs⟩ : ∃ s : ℕ, P (k + 1) = 2 * s + 1 := ⟨P (k + 1) / 2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t : ℕ, Q (k + 1) = 2 * t + 1 := ⟨Q (k + 1) / 2, by omega⟩
    have hdm : d (k + 1) = 2 * (2 * ((s : ℤ) * s + s - t * t - t)) := by
      unfold d; rw [hs, ht]; push_cast; ring
    set m : ℤ := 2 * ((s : ℤ) * s + s - t * t - t) with hm
    have cmP : IsCoprime m (P (k + 1) : ℤ) := by
      rw [hdm] at cdP; exact IsCoprime.of_mul_left_right cdP
    have cmQ : IsCoprime m (Q (k + 1) : ℤ) := by
      rw [hdm] at cdQ; exact IsCoprime.of_mul_left_right cdQ
    have hPQ' : (0 : ℤ) < (P (k + 1) : ℤ) * Q (k + 1) := by positivity
    have hf2 : ((d (k + 1) : ℤ) : ℚ) / ((2 * ((P (k + 1) : ℤ) * Q (k + 1)) : ℤ) : ℚ)
        = (m : ℚ) / (((P (k + 1) : ℤ) * Q (k + 1) : ℤ) : ℚ) := by
      rw [hdm]; push_cast
      have : ((P (k + 1) : ℚ) * Q (k + 1)) ≠ 0 := by positivity
      field_simp
    have hnum : b (k + 1) = m := by
      rw [hbdef, hfrac, hf2]
      exact numLemma m _ hPQ' (cmP.mul_right cmQ)
    rw [if_pos h1, hnum, hdm]
    ring
  · have hmixed : (P (k + 1) % 2 = 1 ∧ Q (k + 1) % 2 = 0) ∨ (P (k + 1) % 2 = 0 ∧ Q (k + 1) % 2 = 1) := by
      omega
    have hodd : ∃ x : ℤ, d (k + 1) = 2 * x + 1 := by
      rcases hmixed with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, P (k + 1) = 2 * s + 1 := ⟨P (k + 1) / 2, by omega⟩
        obtain ⟨t, ht⟩ : ∃ t : ℕ, Q (k + 1) = 2 * t := ⟨Q (k + 1) / 2, by omega⟩
        exact ⟨2 * (s : ℤ) * s + 2 * s - 2 * t * t, by unfold d; rw [hs, ht]; push_cast; ring⟩
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, P (k + 1) = 2 * s := ⟨P (k + 1) / 2, by omega⟩
        obtain ⟨t, ht⟩ : ∃ t : ℕ, Q (k + 1) = 2 * t + 1 := ⟨Q (k + 1) / 2, by omega⟩
        exact ⟨2 * (s : ℤ) * s - 2 * t * t - 2 * t - 1, by unfold d; rw [hs, ht]; push_cast; ring⟩
    obtain ⟨x, hx⟩ := hodd
    have c2 : IsCoprime (d (k + 1)) (2 : ℤ) := ⟨1, -x, by rw [hx]; ring⟩
    have hnum : b (k + 1) = d (k + 1) := by
      rw [hbdef, hfrac]
      exact numLemma _ _ hPQ (c2.mul_right (cdP.mul_right cdQ))
    rw [if_neg h1, hnum, mul_one]

end OMA.S_oeis_a195572

open OMA.S_oeis_a195572 in
theorem OMA.solution : type_of% @OMA.S_oeis_a195572.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have hd : d (k + 10) = 101 * d (k + 7) + 101 * d (k + 4) - d (k + 1) := d_rec (k + 1)
  have g1 : b (k + 10) * (if (k + 10) % 3 = 1 then 2 else 1) = d (k + 10) := bg (k + 9)
  have g2 : b (k + 7) * (if (k + 7) % 3 = 1 then 2 else 1) = d (k + 7) := bg (k + 6)
  have g3 : b (k + 4) * (if (k + 4) % 3 = 1 then 2 else 1) = d (k + 4) := bg (k + 3)
  have g4 : b (k + 1) * (if (k + 1) % 3 = 1 then 2 else 1) = d (k + 1) := bg k
  have e1 : (k + 10) % 3 = (k + 1) % 3 := by omega
  have e2 : (k + 7) % 3 = (k + 1) % 3 := by omega
  have e3 : (k + 4) % 3 = (k + 1) % 3 := by omega
  rw [e1] at g1
  rw [e2] at g2
  rw [e3] at g3
  have s1 : k + 10 - 3 = k + 7 := by omega
  have s2 : k + 10 - 6 = k + 4 := by omega
  have s3 : k + 10 - 9 = k + 1 := by omega
  rw [s1, s2, s3]
  have hG : (if (k + 1) % 3 = 1 then (2 : ℤ) else 1) ≠ 0 := by split_ifs <;> norm_num
  apply mul_left_cancel₀ hG
  linear_combination g1 - 101 * g2 - 101 * g3 + g4 + hd
