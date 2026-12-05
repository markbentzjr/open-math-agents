import FormalConjectures.ErdosProblems.«890»

/-!
Every term contributes one prime factor. Apart from at most one power of two,
each even term contributes a second. For an odd-length interval, the only
additional case needed is that three successive large integers cannot all be
prime powers. This gives a lower bound of k + ⌊(k-1)/2⌋.
-/


open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.omega Nat.Prime

-- The following modular calculations are from @rorcores's proof of
-- Erdos889.erdos_889.variants.v0_gt_1.
lemma M3 (c : ℕ) :
    (3 ^ c % 16 = 1 ∧ 3 ^ c % 5 = 1) ∨ (3 ^ c % 16 = 3 ∧ 3 ^ c % 5 = 3) ∨
    (3 ^ c % 16 = 9 ∧ 3 ^ c % 5 = 4) ∨ (3 ^ c % 16 = 11 ∧ 3 ^ c % 5 = 2) := by
  induction c with
  | zero => simp
  | succ k ih => rw [pow_succ]; rcases ih with h | h | h | h <;> omega

lemma M2 (a : ℕ) : (a % 2 = 0 ∧ 2 ^ a % 3 = 1) ∨ (a % 2 = 1 ∧ 2 ^ a % 3 = 2) := by
  induction a with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

lemma M16 {x : ℕ} (hx : 4 ≤ x) : 2 ^ x % 16 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using Nat.pow_dvd_pow 2 hx)

private lemma P {p m : ℕ} (hp : p.Prime) (hd : p ∣ m) (hw : ω m = 1) : ∃ a, m = p ^ a := by
  obtain ⟨q, a, hq, -, rfl⟩ := (isPrimePow_nat_iff _).mp (cardDistinctFactors_eq_one_iff.mp hw)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨_, rfl⟩

private lemma S {a b : ℕ} (h : 2 ^ a < 2 ^ b) : 2 * 2 ^ a ≤ 2 ^ b := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) ((Nat.pow_lt_pow_iff_right (by norm_num)).1 h)

private lemma B {m : ℕ} (hm : 2 ≤ m) (h : ω m + ω (m + 1) < 3) :
    ∃ a : ℕ, m ≤ 2 ^ a ∧ 2 ^ a ≤ m + 1 := by
  have := cardDistinctFactors_pos.mpr (show 1 < m by omega)
  have := cardDistinctFactors_pos.mpr (show 1 < m + 1 by omega)
  by_cases he : 2 ∣ m
  · obtain ⟨a, ha⟩ := P Nat.prime_two he (by omega : ω m = 1)
    exact ⟨a, by omega, by omega⟩
  · obtain ⟨a, ha⟩ := P Nat.prime_two (by omega : 2 ∣ m + 1) (by omega : ω (m+1) = 1)
    exact ⟨a, by omega, by omega⟩

private lemma TR (m : ℕ) (hm : 32 ≤ m) : 4 ≤ ω m + ω (m + 1) + ω (m + 2) := by
  by_contra! h
  have := cardDistinctFactors_pos.mpr (show 1 < m by omega)
  have := cardDistinctFactors_pos.mpr (show 1 < m + 1 by omega)
  have := cardDistinctFactors_pos.mpr (show 1 < m + 2 by omega)
  by_cases he : 2 ∣ m
  · obtain ⟨a,ha⟩ := P Nat.prime_two he (by omega : ω m = 1)
    obtain ⟨b,hb⟩ := P Nat.prime_two (by omega : 2 ∣ m+2) (by omega : ω (m+2)=1)
    have := S (show 2^a < 2^b by omega)
    omega
  obtain ⟨a,ha⟩ := P Nat.prime_two (by omega : 2 ∣ m+1) (by omega : ω (m+1)=1)
  have ha4 : 4 ≤ a := by
    by_contra! hs
    interval_cases a <;> omega
  have h16 := M16 ha4
  rcases M2 a with hmod | hmod
  · obtain ⟨b,hb⟩ := P Nat.prime_three (by omega : 3 ∣ m) (by omega : ω m=1)
    rcases M3 b with hh | hh | hh | hh <;> omega
  · obtain ⟨b,hb⟩ := P Nat.prime_three (by omega : 3 ∣ m+2) (by omega : ω (m+2)=1)
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) (Nat.dvd_of_mod_eq_zero (show 2 ^ a % 5 = 0 by rcases M3 b with hh | hh | hh | hh <;> omega))
    omega

private def T (n k : ℕ) := ∑ i ∈ range k, ω (n+i)

private lemma CB (k n : ℕ) (hn : 32 ≤ n) (hs : k ≤ n) : k + (k-1)/2 ≤ T n k := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases hsmall : k < 4
    · have := cardDistinctFactors_pos.mpr (show 1 < n by omega)
      have := cardDistinctFactors_pos.mpr (show 1 < n + 1 by omega)
      have := TR n hn
      interval_cases k <;> simp [T, sum_range_succ] <;> omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hi := ih j (by omega) (n+2) (by omega) (by omega)
    have hi' := ih j (by omega) n hn (by omega)
    have r : T n (j+2) = T n j + ω (n+j) + ω (n+j+1) := by
      simp [T, sum_range_succ, Nat.add_assoc]
    have l : T n (j+2) = ω n + ω (n+1) + T (n+2) j := by
      simp [T, sum_range_succ', add_comm, add_left_comm, add_assoc]
    by_cases hg : 3 ≤ ω n + ω (n+1)
    · omega
    by_cases hg' : 3 ≤ ω (n+j) + ω (n+j+1)
    · omega
    obtain ⟨a, ha₀, ha₁⟩ := B (by omega : 2 ≤ n) (by omega)
    obtain ⟨b, hb₀, hb₁⟩ := B (by omega : 2 ≤ n+j) (by omega)
    have := S (show 2^a < 2^b by omega)
    omega

private lemma PB (k : ℕ) : π k ≤ (k+1)/2 := by
  by_cases hk : k < 9
  · interval_cases k <;> decide
  obtain ⟨j,rfl⟩ : ∃ j, k = 9+j := ⟨k-9, by omega⟩
  have h := Nat.primeCounting_add_le (a := 2) (k := 9) (by decide) (by decide) j
  have h₉ : π 9 = 4 := by decide
  simp only [h₉, Nat.totient_two, one_mul] at h
  omega

theorem OMA.solution : type_of% @Erdos890.erdos_890.variants.liminf_lower_bound := by
  intro k
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop (max 32 k)] with n hn
  have h := CB k n ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have := PB k
  have hreal : (k : ℝ) + (π k : ℝ) - 1 ≤ ∑ i ∈ range k, (ω (n+i) : ℝ) := by
    have h' : (k : ℝ) + (π k : ℝ) ≤ (∑ i ∈ range k, (ω (n+i) : ℝ)) + 1 := by
      exact_mod_cast (by unfold T at h; omega)
    linarith
  simp only [← Nat.cast_sum] at hreal ⊢
  simpa only [EReal.coe_sub, EReal.coe_add, EReal.coe_one, EReal.coe_natCast] using
    (EReal.coe_le_coe_iff.mpr hreal)
