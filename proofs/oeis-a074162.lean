import OMAStatements.S_oeis_a074162

-- Problem: A074162: a(1) = 1; a(n) = smallest multiple of n (>n) using all nonprime digits (1,4,6,8,9 and 0) if n is a prime else using all prime digits and 1 if n is composite; or 0 if no such number exists.
-- Upstream: formal-conjectures statements/oeis-a074162.lean:0 (declaration OMA.S_oeis_a074162.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: n = 15625k is composite, so the digits must lie in {1, 2, 3, 5, 7}. A multiple m > n
-- of 15625 has at least 5 digits, and a sixth when m >= 100000. With c(i) = m mod 10^i and
-- e(i) = digit i of m, c(i+1) = c(i) + 10^i e(i) and 5^(i+1) divides c(i+1) (as 5^6 | m). Level by
-- level (L0 to L5): c(1) = 5, c(2) is 25 or 75, c(3) is 125 or 375, c(4) = 3125, c(5) = 53125
-- (not a multiple of 5^6, so m >= 100000), and no digit e(5) is possible.

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a074162 in
theorem OMA.solution : type_of% @OMA.S_oeis_a074162.main := by
  have step : ∀ x : ℕ, 1 ≤ x → (∀ d ∈ Nat.digits 10 x, d ∈ ({1, 2, 3, 5, 7} : Finset ℕ)) →
      (x % 10 = 1 ∨ x % 10 = 2 ∨ x % 10 = 3 ∨ x % 10 = 5 ∨ x % 10 = 7) ∧
      (∀ d ∈ Nat.digits 10 (x / 10), d ∈ ({1, 2, 3, 5, 7} : Finset ℕ)) := by
    intro x hx h
    rw [Nat.digits_def' (show 1 < 10 by norm_num) (show 0 < x by omega)] at h
    have h0 := h (x % 10) (List.mem_cons.mpr (Or.inl rfl))
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0
    exact ⟨h0, fun d hd => h d (List.mem_cons.mpr (Or.inr hd))⟩
  have dig : ∀ i x : ℕ, 10 ^ i ≤ x → (∀ d ∈ Nat.digits 10 x, d ∈ ({1, 2, 3, 5, 7} : Finset ℕ)) →
      (x / 10 ^ i % 10 = 1 ∨ x / 10 ^ i % 10 = 2 ∨ x / 10 ^ i % 10 = 3 ∨
        x / 10 ^ i % 10 = 5 ∨ x / 10 ^ i % 10 = 7) := by
    intro i
    induction i with
    | zero =>
      intro x hx h
      rw [pow_zero] at hx
      rw [pow_zero, Nat.div_one]
      exact (step x hx h).1
    | succ i ih =>
      intro x hx h
      have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow (i + 1) 10 (by norm_num)) hx
      have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
        rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
      rw [e]
      refine ih (x / 10) ?_ (step x hx1 h).2
      rw [Nat.le_div_iff_mul_le (show 0 < 10 by norm_num), ← pow_succ]
      exact hx
  intro k hk
  rw [show (5 : ℕ) ^ 6 = 15625 by norm_num]
  have hnp : ¬ Nat.Prime (k * 15625) := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd 5 ⟨k * 3125, by ring⟩ with h | h <;> omega
  have hD : D (k * 15625) = {1, 2, 3, 5, 7} := by
    unfold D
    rw [if_neg hnp]
  unfold a
  rw [if_neg (show ¬ (k * 15625 = 1) by omega)]
  apply Nat.sInf_eq_zero.mpr
  right
  apply Set.eq_empty_of_forall_notMem
  intro m hm
  have hm' : k * 15625 < m ∧ k * 15625 ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d ∈ D (k * 15625) := hm
  rw [hD] at hm'
  obtain ⟨hlt, hdvd, hdig⟩ := hm'
  have key : ∀ j < 64, ∃ i < 6, 10 ^ i ≤ max (15625 * j) 1 ∧
      15625 * j / 10 ^ i % 10 ∉ ({1, 2, 3, 5, 7} : Finset ℕ) := by decide +kernel
  obtain ⟨j, hj⟩ := (Nat.dvd_mod_iff (by norm_num : 15625 ∣ 10 ^ 6)).2
    (Dvd.dvd.trans (Dvd.intro_left k rfl) hdvd)
  obtain ⟨i, hi, hle, hno⟩ := key j (by have := Nat.mod_lt m (show 0 < 10 ^ 6 by norm_num); omega)
  have hmr : m / 10 ^ i % 10 = 15625 * j / 10 ^ i % 10 := by
    rw [← hj, show (10 : ℕ) ^ 6 = 10 ^ i * 10 ^ (6 - i) by rw [← pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : 6 - i ≠ 0))]
  refine hno ?_
  rw [← hmr]
  have := dig i m (hle.trans (max_le (by have := Nat.mod_le m (10 ^ 6); omega) (by omega))) hdig
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact this
