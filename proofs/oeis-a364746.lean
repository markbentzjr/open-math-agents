import OMAStatements.S_oeis_a364746
import Mathlib

/-!
# A364746: column `n` of A364639 is 1 followed by copies of row `n` of A364746

Write `H = n (n + 1) / 2`. For a row `N = H + m` the two ceilings in `A N n` are
`c N n = ⌈(m + 1) / n⌉` and `c N (n + 1) = ⌈(m - n) / (n + 1)⌉`, because
`2 (N + 1) - n (n + 1) = 2 (m + 1)` and `2 (N + 1) - (n + 1) (n + 2) = 2 (m - n)`.

A ceiling `⌈(Q b + r) / b⌉` with `0 < r ≤ b` equals `Q + 1` (`ceil364746`, stated for `c`).
Write `i = t n (n + 1) + κ (n + 1) + ρ` with `ρ ≤ n` and `κ < n`. Then
`i + 1 = (t (n + 1) + κ) n + (κ + ρ + 1)` and `i + 1 = (t n + κ) (n + 1) + (ρ + 1)`, which gives
the four ceilings in `T (H + 1 + i) n` in each of the five cases
`κ + ρ + 1 < n`, `= n`, `> n` (with `ρ < n`), and `ρ = n` with `κ + 1 < n` or `κ + 1 = n`.
The result is `1`, `-1` or `0` exactly as in the definition of `S`.
-/

open OMA.S_oeis_a364746

/-- If `2 (N + 1) - k (k + 1) = Q (2 k) + r` with `0 < r ≤ 2 k`, then `c N k = Q + 1`. -/
theorem OMA.ceil364746 (N k : ℕ) (hk : 0 < k) (Q r : ℤ) (h1 : 0 < r) (h2 : r ≤ 2 * (k : ℤ))
    (hD : 2 * ((N : ℤ) + 1) - (k : ℤ) * ((k : ℤ) + 1) = Q * (2 * (k : ℤ)) + r) :
    c N k = Q + 1 := by
  unfold c
  have hk' : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hDq : 2 * ((N : ℚ) + 1) - (k : ℚ) * ((k : ℚ) + 1) = (Q : ℚ) * (2 * (k : ℚ)) + (r : ℚ) := by
    exact_mod_cast hD
  have e : ((N : ℚ) + 1) / k - ((k : ℚ) + 1) / 2 =
      ((Q : ℚ) * (2 * (k : ℚ)) + (r : ℚ)) / (2 * (k : ℚ)) := by
    rw [← hDq]
    field_simp
  rw [e, Int.ceil_eq_iff]
  have h2k : (0 : ℚ) < 2 * (k : ℚ) := by positivity
  have h1q : (0 : ℚ) < (r : ℚ) := by exact_mod_cast h1
  have h2q : (r : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast h2
  constructor
  · rw [lt_div_iff₀ h2k]
    push_cast
    linarith
  · rw [div_le_iff₀ h2k]
    push_cast
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a364746.main := by
  intro n hn
  have hH : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  obtain ⟨H, hHdef⟩ : ∃ H, H = n * (n + 1) / 2 := ⟨_, rfl⟩
  rw [← hHdef] at hH ⊢
  have hHz : 2 * (H : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast hH
  have hnz : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hHpos : 1 ≤ H := by nlinarith
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  refine ⟨?_, ?_⟩
  · unfold T A
    have c1 : 1 ≤ n ∧ n * (n + 1) ≤ 2 * H := ⟨hn, by omega⟩
    have c2 : ¬ (1 ≤ n ∧ n * (n + 1) ≤ 2 * (H - 1)) := by
      rintro ⟨_, h⟩
      omega
    rw [if_pos c1, if_neg c2]
    have e1 : c H n = 0 + 1 :=
      OMA.ceil364746 H n (by omega) 0 2 (by norm_num) (by linarith) (by linarith)
    have e2 : c H (n + 1) = -1 + 1 :=
      OMA.ceil364746 H (n + 1) hn1 (-1) 2 (by norm_num) (by push_cast; linarith)
        (by push_cast; linarith)
    rw [e1, e2]
    norm_num
  · intro i
    obtain ⟨t, j, hij, hj⟩ : ∃ t j, i = t * (n * (n + 1)) + j ∧ j = i % (n * (n + 1)) :=
      ⟨i / (n * (n + 1)), i % (n * (n + 1)), by
        rw [mul_comm]
        exact (Nat.div_add_mod i _).symm, rfl⟩
    rw [← hj]
    have hjlt : j < n * (n + 1) := by
      rw [hj]
      exact Nat.mod_lt _ (by positivity)
    obtain ⟨κ, ρ, hκ, hρ, hjκ⟩ : ∃ κ ρ, κ = j / (n + 1) ∧ ρ = j % (n + 1) ∧
        j = κ * (n + 1) + ρ :=
      ⟨_, _, rfl, rfl, by
        rw [mul_comm]
        exact (Nat.div_add_mod j _).symm⟩
    have hρn : ρ ≤ n := by
      have h := Nat.mod_lt j hn1
      rw [← hρ] at h
      omega
    have hκn : κ < n := by
      rw [hκ]
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hjlt)
    unfold S
    rw [← hκ, ← hρ]
    unfold T A
    have c1 : 1 ≤ n ∧ n * (n + 1) ≤ 2 * (H + 1 + i) := ⟨hn, by omega⟩
    have c2 : 1 ≤ n ∧ n * (n + 1) ≤ 2 * (H + 1 + i - 1) := ⟨hn, by omega⟩
    rw [if_pos c1, if_pos c2]
    have eN : H + 1 + i - 1 = H + i := by omega
    rw [eN]
    have hi : (i : ℤ) = t * ((n : ℤ) * ((n : ℤ) + 1)) + ((κ : ℤ) * ((n : ℤ) + 1) + ρ) := by
      rw [hij, hjκ]
      push_cast
      ring
    have hρz : (ρ : ℤ) ≤ n := by exact_mod_cast hρn
    have hκz : (κ : ℤ) + 1 ≤ n := by exact_mod_cast hκn
    have hρ0 : (0 : ℤ) ≤ ρ := Int.natCast_nonneg _
    have hκ0 : (0 : ℤ) ≤ κ := Int.natCast_nonneg _
    have G0 : c (H + i) (n + 1) = ((t : ℤ) * n + κ - 1) + 1 :=
      OMA.ceil364746 (H + i) (n + 1) hn1 _ (2 * ((ρ : ℤ) + 1)) (by linarith)
        (by push_cast; linarith) (by push_cast; linarith)
    have G1a : ρ < n → c (H + 1 + i) (n + 1) = ((t : ℤ) * n + κ - 1) + 1 := by
      intro h
      have h' : (ρ : ℤ) + 1 ≤ n := by exact_mod_cast h
      exact OMA.ceil364746 (H + 1 + i) (n + 1) hn1 _ (2 * ((ρ : ℤ) + 2)) (by linarith)
        (by push_cast; linarith) (by push_cast; linarith)
    have G1b : ρ = n → c (H + 1 + i) (n + 1) = ((t : ℤ) * n + κ) + 1 := by
      intro h
      have h' : (ρ : ℤ) = n := by exact_mod_cast h
      exact OMA.ceil364746 (H + 1 + i) (n + 1) hn1 _ 2 (by norm_num)
        (by push_cast; linarith) (by push_cast; linarith)
    have F0a : κ + ρ + 1 ≤ n → c (H + i) n = ((t : ℤ) * (n + 1) + κ) + 1 := by
      intro h
      have h' : (κ : ℤ) + ρ + 1 ≤ n := by exact_mod_cast h
      exact OMA.ceil364746 (H + i) n (by omega) _ (2 * ((κ : ℤ) + ρ + 1)) (by linarith)
        (by linarith) (by push_cast; linarith)
    have F0b : n < κ + ρ + 1 → c (H + i) n = ((t : ℤ) * (n + 1) + κ + 1) + 1 := by
      intro h
      have h' : (n : ℤ) + 1 ≤ (κ : ℤ) + ρ + 1 := by exact_mod_cast h
      exact OMA.ceil364746 (H + i) n (by omega) _ (2 * ((κ : ℤ) + ρ + 1 - n)) (by linarith)
        (by linarith) (by push_cast; linarith)
    have F1a : κ + ρ + 2 ≤ n → c (H + 1 + i) n = ((t : ℤ) * (n + 1) + κ) + 1 := by
      intro h
      have h' : (κ : ℤ) + ρ + 2 ≤ n := by exact_mod_cast h
      exact OMA.ceil364746 (H + 1 + i) n (by omega) _ (2 * ((κ : ℤ) + ρ + 2)) (by linarith)
        (by linarith) (by push_cast; linarith)
    have F1b : n < κ + ρ + 2 → κ + ρ + 2 ≤ 2 * n →
        c (H + 1 + i) n = ((t : ℤ) * (n + 1) + κ + 1) + 1 := by
      intro h hh
      have h' : (n : ℤ) + 1 ≤ (κ : ℤ) + ρ + 2 := by exact_mod_cast h
      have hh' : (κ : ℤ) + ρ + 2 ≤ 2 * n := by exact_mod_cast hh
      exact OMA.ceil364746 (H + 1 + i) n (by omega) _ (2 * ((κ : ℤ) + ρ + 2 - n)) (by linarith)
        (by linarith) (by push_cast; linarith)
    have F1c : κ + ρ + 2 = 2 * n + 1 →
        c (H + 1 + i) n = ((t : ℤ) * (n + 1) + κ + 2) + 1 := by
      intro h
      have h' : (κ : ℤ) + ρ + 2 = 2 * n + 1 := by exact_mod_cast h
      exact OMA.ceil364746 (H + 1 + i) n (by omega) _ 2 (by norm_num)
        (by linarith) (by push_cast; linarith)
    rcases Nat.lt_or_ge ρ n with hρlt | hρge
    · rw [G1a hρlt, G0]
      have s2 : ¬ (ρ = n ∧ κ + 1 < n) := by
        rintro ⟨h, _⟩
        omega
      rcases Nat.lt_trichotomy (κ + ρ + 1) n with hw | hw | hw
      · have s1 : ¬ (ρ + κ + 1 = n) := by omega
        rw [F1a (by omega), F0a (by omega), if_neg s1, if_neg s2]
        ring
      · have s1 : ρ + κ + 1 = n := by omega
        rw [F1b (by omega) (by omega), F0a (by omega), if_pos s1]
        ring
      · have s1 : ¬ (ρ + κ + 1 = n) := by omega
        rw [F1b (by omega) (by omega), F0b hw, if_neg s1, if_neg s2]
        ring
    · have hρeq : ρ = n := by omega
      rw [G1b hρeq, G0]
      have s1 : ¬ (ρ + κ + 1 = n) := by omega
      rcases Nat.lt_or_ge (κ + 1) n with hk | hk
      · have s2 : ρ = n ∧ κ + 1 < n := ⟨hρeq, hk⟩
        rw [F1b (by omega) (by omega), F0b (by omega), if_neg s1, if_pos s2]
        ring
      · have s2 : ¬ (ρ = n ∧ κ + 1 < n) := by
          rintro ⟨_, h⟩
          omega
        rw [F1c (by omega), F0b (by omega), if_neg s1, if_neg s2]
        ring
