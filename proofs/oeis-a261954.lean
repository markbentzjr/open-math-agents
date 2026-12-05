import OMAStatements.S_oeis_a261954
import Mathlib

namespace OMA.S_oeis_a261954
open PowerSeries

theorem a_ss (n : ℕ) : a (n + 2) =
    if (n + 2) % 2 = 0 then 9 * ((n + 2) / 2 - 1) + 3
    else if (n + 2) % 4 = 1 then a n + 9 else a n + 3 := by
  rw [a]

theorem a_even (k : ℕ) : a (2 * k + 2) = 9 * k + 3 := by
  rw [a_ss]
  have h1 : (2 * k + 2) % 2 = 0 := by omega
  have h2 : (2 * k + 2) / 2 - 1 = k := by omega
  simp [h1, h2]

theorem a_odd (i : ℕ) : a (2 * i + 5) = a (2 * i + 3) + (if (2 * i + 5) % 4 = 1 then 9 else 3) := by
  rw [show 2 * i + 5 = (2 * i + 3) + 2 by ring, a_ss]
  have h1 : ¬ (2 * i + 3 + 2) % 2 = 0 := by omega
  simp only [h1, if_false]
  split_ifs <;> rfl

theorem rec_a (n : ℕ) (h : 6 < n) : (a n : ℤ) = a (n - 2) + a (n - 4) - a (n - 6) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
    have e0 : 2 * (i + 4) = 2 * (i + 3) + 2 := by ring
    have e2 : 2 * (i + 4) - 2 = 2 * (i + 2) + 2 := by omega
    have e4 : 2 * (i + 4) - 4 = 2 * (i + 1) + 2 := by omega
    have e6 : 2 * (i + 4) - 6 = 2 * i + 2 := by omega
    rw [e2, e4, e6, e0, a_even, a_even, a_even, a_even]
    push_cast; ring
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    have e0 : 2 * (i + 3) + 1 = 2 * (i + 1) + 5 := by ring
    have e2 : 2 * (i + 3) + 1 - 2 = 2 * (i + 1) + 3 := by omega
    have e4 : 2 * (i + 3) + 1 - 4 = 2 * i + 3 := by omega
    have e6 : 2 * (i + 3) + 1 - 6 = 2 * i + 1 := by omega
    have s1 := a_odd (i + 1)
    have s2 : a (2 * i + 3) = a (2 * i + 1) + (if (2 * i + 3) % 4 = 1 then 9 else 3) := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simp [a]
      · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
        have := a_odd l
        rw [show 2 * (l + 1) + 3 = 2 * l + 5 by ring, show 2 * (l + 1) + 1 = 2 * l + 3 by ring]
        exact this
    have hc : (2 * (i + 1) + 5) % 4 = 1 ↔ (2 * i + 3) % 4 = 1 := by omega
    rw [e2, e4, e6, e0, s1]
    rw [s2]
    by_cases hh : (2 * i + 3) % 4 = 1
    · have := hc.mpr hh
      simp [hh, this]; ring
    · have h' : ¬ (2 * (i + 1) + 5) % 4 = 1 := fun x => hh (hc.mp x)
      simp [hh, h']; ring

theorem oc (c : ℕ) [c.AtLeastTwo] (f : ℚ⟦X⟧) (k : ℕ) :
    coeff k ((OfNat.ofNat c : ℚ⟦X⟧) * f) = (OfNat.ofNat c : ℚ) * coeff k f := by
  rw [← map_ofNat (C : ℚ →+* ℚ⟦X⟧) c, coeff_C_mul]

theorem cst (c : ℕ) [c.AtLeastTwo] (k : ℕ) :
    coeff k (OfNat.ofNat c : ℚ⟦X⟧) = if k = 0 then (OfNat.ofNat c : ℚ) else 0 := by
  rw [← map_ofNat (C : ℚ →+* ℚ⟦X⟧) c, coeff_C]

theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) *
        ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
      7 * X ^ 6 + 6 * X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 := by
  have hD : (X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) = (1 - X ^ 2 - X ^ 4 + X ^ 6 : ℚ⟦X⟧) := by
    ring
  rw [hD]
  ext n
  have L : coeff n (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - X ^ 2 - X ^ 4 + X ^ 6 : ℚ⟦X⟧)) =
      (a n : ℚ) - (if 2 ≤ n then (a (n - 2) : ℚ) else 0) - (if 4 ≤ n then (a (n - 4) : ℚ) else 0)
        + (if 6 ≤ n then (a (n - 6) : ℚ) else 0) := by
    simp only [mul_add, mul_sub, mul_one, map_sub, map_add, coeff_mk, coeff_mul_X_pow']
  have R : coeff n (7 * X ^ 6 + 6 * X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) =
      (if n = 6 then 7 else 0) + (if n = 5 then 6 else 0) + (if n = 4 then 8 else 0)
      + (if n = 3 then 3 else 0) + (if n = 2 then 2 else 0) + (if n = 1 then 3 else 0)
      + (if n = 0 then 1 else 0) := by
    have oc' : ∀ (c : ℕ) [c.AtLeastTwo] (f : ℚ⟦X⟧) (k : ℕ),
        coeff k ((OfNat.ofNat c : ℚ⟦X⟧) * f) = (OfNat.ofNat c : ℚ) * coeff k f := by
      intro c _ f k
      rw [← map_ofNat (C : ℚ →+* ℚ⟦X⟧) c, coeff_C_mul]
    simp only [map_add, oc', coeff_X_pow, coeff_X, coeff_one]
    simp
  rw [L, R]
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [a] <;> norm_num
  · have := rec_a n h
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have h' : (a n : ℚ) = a (n - 2) + a (n - 4) - a (n - 6) := by exact_mod_cast this
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    linarith

end OMA.S_oeis_a261954

theorem OMA.solution : type_of% @OMA.S_oeis_a261954.main :=
  ⟨OMA.S_oeis_a261954.gf, OMA.S_oeis_a261954.rec_a⟩
