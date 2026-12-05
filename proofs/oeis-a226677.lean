import OMAStatements.S_oeis_a226677
import Mathlib

open OMA.S_oeis_a226677

lemma T_odd (k v : ℤ) (h : ¬ Even v) : T k v = (3 * v - k) / 2 := by
  unfold T; rw [if_neg h]

lemma T_even (k v : ℤ) (h : Even v) : T k v = v / 2 := by
  unfold T; rw [if_pos h]

lemma iter (n : ℕ) (k : ℤ) (hk : Odd k) :
    ∀ i j : ℕ, i + j = n → (T k)^[i] (k + 2 ^ n) = k + 3 ^ i * 2 ^ j := by
  intro i
  induction i with
  | zero => intro j hj; subst hj; simp
  | succ i ih =>
    intro j hj
    rw [Function.iterate_succ_apply', ih (j + 1) (by omega)]
    have hodd : ¬ Even (k + 3 ^ i * 2 ^ (j + 1)) := by
      rw [Int.not_even_iff_odd]
      have : Even ((3 : ℤ) ^ i * 2 ^ (j + 1)) := by
        rw [pow_succ]; exact (even_two.mul_left _).mul_left _
      exact hk.add_even this
    rw [T_odd _ _ hodd]
    have : 3 * (k + 3 ^ i * 2 ^ (j + 1)) - k = 2 * (k + 3 ^ (i + 1) * 2 ^ j) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]

lemma hlt' : ∀ m : ℕ, (2 : ℤ) ^ (m + 2 + 1) < 3 ^ (m + 2)
  | 0 => by norm_num
  | m + 1 => by
    have := hlt' m
    have e1 : (2 : ℤ) ^ (m + 1 + 2 + 1) = 2 * 2 ^ (m + 2 + 1) := by ring
    have e2 : (3 : ℤ) ^ (m + 1 + 2) = 3 * 3 ^ (m + 2) := by ring
    rw [e1, e2]
    have : (0 : ℤ) < 3 ^ (m + 2) := by positivity
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a226677.main := by
  intro n hn
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · refine ⟨1, by norm_num, odd_one, 1, by norm_num, 1, by norm_num, ?_, ?_, ?_, ?_⟩
    · simp [T]
    · intro q hq hq'; omega
    · simp
    · decide
  have hk : Odd ((3 : ℤ) ^ n - 2 ^ (n + 1)) := by
    have h3 : Odd ((3 : ℤ) ^ n) := Odd.pow (by decide)
    have h2 : Even ((2 : ℤ) ^ (n + 1)) := by rw [pow_succ]; exact even_two.mul_left _
    exact h3.sub_even h2
  have hlt : (2 : ℤ) ^ (n + 1) < 3 ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact hlt' m
  set k : ℤ := 3 ^ n - 2 ^ (n + 1) with hkdef
  have hx : ∀ i j : ℕ, i + j = n → (T k)^[i] (k + 2 ^ n) = k + 3 ^ i * 2 ^ j := iter n k hk
  refine ⟨k, by omega, hk, k + 2 ^ n, by positivity, n + 1, by omega, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', hx n 0 (by omega)]
    have he : Even (k + 3 ^ n * 2 ^ 0) := by
      refine ⟨3 ^ n - 2 ^ n, ?_⟩
      rw [hkdef, pow_succ]; ring
    rw [T_even _ _ he]
    have : k + 3 ^ n * 2 ^ 0 = 2 * (k + 2 ^ n) := by rw [hkdef, pow_succ]; ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  · intro q hq hqp
    rw [hx q (n - q) (by omega)]
    intro h
    have h1 : (3 : ℤ) ^ q * 2 ^ (n - q) = 2 ^ n := by linarith
    have h2 : (2 : ℤ) ^ q < 3 ^ q := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have h3 : (2 : ℤ) ^ n = 2 ^ q * 2 ^ (n - q) := by rw [← pow_add]; congr 1; omega
    have h4 : (0 : ℤ) < 2 ^ (n - q) := by positivity
    nlinarith
  · have hg0 : (Finset.range (n + 1)).gcd (fun i => (T k)^[i] (k + 2 ^ n)) ∣ k + 2 ^ n := by
      have := Finset.gcd_dvd (f := fun i => (T k)^[i] (k + 2 ^ n)) (Finset.mem_range.2
        (show 0 < n + 1 by omega))
      simpa using this
    have hg1 : (Finset.range (n + 1)).gcd (fun i => (T k)^[i] (k + 2 ^ n)) ∣
        k + 3 * 2 ^ (n - 1) := by
      have := Finset.gcd_dvd (f := fun i => (T k)^[i] (k + 2 ^ n)) (Finset.mem_range.2
        (show 1 < n + 1 by omega))
      rw [hx 1 (n - 1) (by omega)] at this
      simpa using this
    have hdiff : (Finset.range (n + 1)).gcd (fun i => (T k)^[i] (k + 2 ^ n)) ∣ 2 ^ (n - 1) := by
      have := dvd_sub hg1 hg0
      have e : k + 3 * 2 ^ (n - 1) - (k + 2 ^ n) = (2 : ℤ) ^ (n - 1) := by
        have : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [this]; ring
      rwa [e] at this
    have hxodd : Odd (k + 2 ^ n) := by
      have : Even ((2 : ℤ) ^ n) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [pow_succ]; exact even_two.mul_left _
      exact hk.add_even this
    have hcop : IsCoprime ((2 : ℤ) ^ (n - 1)) (k + 2 ^ n) := by
      obtain ⟨t, ht⟩ := hxodd
      have : IsCoprime (2 : ℤ) (k + 2 ^ n) := ⟨-t, 1, by rw [ht]; ring⟩
      exact this.pow_left
    have hunit := hcop.isUnit_of_dvd' hdiff hg0
    rw [← Finset.normalize_gcd, normalize_eq_one]
    exact hunit
  · have : (Finset.range (n + 1)).filter (fun i => Odd ((T k)^[i] (k + 2 ^ n))) =
        Finset.range n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hodd⟩
        by_contra hin
        have hi' : i = n := by omega
        subst hi'
        rw [hx i 0 (by omega)] at hodd
        have he : Even (k + 3 ^ i * 2 ^ 0) := ⟨3 ^ i - 2 ^ i, by rw [hkdef, pow_succ]; ring⟩
        exact (Int.not_even_iff_odd.2 hodd) he
      · intro hi
        refine ⟨by omega, ?_⟩
        rw [hx i (n - i) (by omega)]
        have : Even ((3 : ℤ) ^ i * 2 ^ (n - i)) := by
          obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
          rw [hm, pow_succ]; exact (even_two.mul_left _).mul_left _
        exact hk.add_even this
    rw [this, Finset.card_range]
