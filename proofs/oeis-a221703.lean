import OMAStatements.S_oeis_a221703

-- Problem: oeis-a221703, the conjectured order-3 recurrence for a(n) = f(n, 3).
-- Shortens the proof by @ivillar.
--
-- a(n) = (3n - 2) C(2n-2, n-1) - (4/n) C(2n, n-2) + 2^(2n-1) is a combination of terms whose
-- consecutive ratios are rational in n. Expressing C(2k+2, k+1) for the four shifts through the
-- first one (k+2) C(2k+4, k+2) = 2(2k+3) C(2k+2, k+1), and C(2k+4, k) through
-- C(2k+4, k) (k+4)(k+3) = C(2k+4, k+2) (k+2)(k+1), the recurrence becomes an identity of rational
-- functions in n (times C(2n-10, n-5) and 2^(2n-7)), checked by clearing denominators.

namespace A221703Aux

open OMA.S_oeis_a221703

theorem f_eq (k : ℕ) :
    a (k + 2) = (3 * ((k : ℚ) + 2) - 2) * ((2 * k + 2).choose (k + 1) : ℚ) -
      4 / ((k : ℚ) + 2) * ((2 * k + 4).choose k : ℚ) + 2 ^ (2 * k + 3) := by
  unfold a f
  rw [show 2 * (k + 2) - 2 = 2 * k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
    show k + 2 - 2 = k by omega, show 2 * (k + 2) - 1 = 2 * k + 3 by omega,
    show 2 * (k + 2) = 2 * k + 4 by ring]
  push_cast
  ring

theorem R1 (k : ℕ) : ((k : ℚ) + 2) * ((2 * (k + 1) + 2).choose (k + 1 + 1) : ℚ) =
    2 * (2 * (k : ℚ) + 3) * ((2 * k + 2).choose (k + 1) : ℚ) := by
  have h := Nat.succ_mul_centralBinom_succ (k + 1)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by ring, show 2 * (k + 1) = 2 * k + 2 by ring] at h
  rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring]
  have h' : (((k + 1 + 1) * (2 * k + 2 + 2).choose (k + 1 + 1) : ℕ) : ℚ) =
      ((2 * (2 * k + 2 + 1) * (2 * k + 2).choose (k + 1) : ℕ) : ℚ) := by
    rw [h]
  push_cast at h'
  linear_combination h'

theorem RZ (k : ℕ) : ((2 * k + 4).choose k : ℚ) * ((k : ℚ) + 4) * ((k : ℚ) + 3) =
    ((2 * (k + 1) + 2).choose (k + 1 + 1) : ℚ) * ((k : ℚ) + 2) * ((k : ℚ) + 1) := by
  have h2 := Nat.choose_succ_right_eq (2 * k + 4) (k + 1)
  have h3 := Nat.choose_succ_right_eq (2 * k + 4) k
  rw [show 2 * k + 4 - (k + 1) = k + 3 by omega] at h2
  rw [show 2 * k + 4 - k = k + 4 by omega] at h3
  rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring]
  have h2' : ((((2 * k + 4).choose (k + 1 + 1)) * (k + 1 + 1) : ℕ) : ℚ) =
      ((((2 * k + 4).choose (k + 1)) * (k + 3) : ℕ) : ℚ) := by rw [h2]
  have h3' : ((((2 * k + 4).choose (k + 1)) * (k + 1) : ℕ) : ℚ) =
      ((((2 * k + 4).choose k) * (k + 4) : ℕ) : ℚ) := by rw [h3]
  push_cast at h2' h3'
  linear_combination (-((k : ℚ) + 3)) * h3' - ((k : ℚ) + 1) * h2'

theorem main' (m : ℕ) :
    ((((m + 5 : ℕ) : ℚ)) + 2) * (101496 * (((m + 5 : ℕ) : ℚ)) ^ 2 - 9493711 * (((m + 5 : ℕ) : ℚ)) + 47969511) *
        a (m + 1 + 1 + 1 + 2)
      + 8 * (12687 * (((m + 5 : ℕ) : ℚ)) ^ 3 + 14002447 * (((m + 5 : ℕ) : ℚ)) ^ 2 -
          60550969 * (((m + 5 : ℕ) : ℚ)) - 45758370) * a (m + 1 + 1 + 2)
      + 4 * (-1420944 * (((m + 5 : ℕ) : ℚ)) ^ 3 - 111890800 * (((m + 5 : ℕ) : ℚ)) ^ 2 +
          622530778 * (((m + 5 : ℕ) : ℚ)) - 414036471) * a (m + 1 + 2)
      + 48 * (2 * (((m + 5 : ℕ) : ℚ)) - 7) * (152244 * (((m + 5 : ℕ) : ℚ)) ^ 2 +
          6705204 * (((m + 5 : ℕ) : ℚ)) - 18873683) * a (m + 2)
      = 0 := by
  rw [f_eq (m + 1 + 1 + 1), f_eq (m + 1 + 1), f_eq (m + 1), f_eq m]
  have adjacent (k : ℕ) :
      ((2 * (k + 1) + 2).choose (k + 1 + 1) : ℚ) =
        2 * (2 * (k : ℚ) + 3) * ((2 * k + 2).choose (k + 1) : ℚ) / ((k : ℚ) + 2) := by
    apply (eq_div_iff (by positivity)).2
    linear_combination R1 k
  have offCenter (k : ℕ) :
      ((2 * k + 4).choose k : ℚ) =
        ((2 * (k + 1) + 2).choose (k + 1 + 1) : ℚ) * ((k : ℚ) + 2) * ((k : ℚ) + 1) /
          (((k : ℚ) + 4) * ((k : ℚ) + 3)) := by
    apply (eq_div_iff (by positivity)).2
    linear_combination RZ k
  rw [offCenter (m + 1 + 1 + 1), offCenter (m + 1 + 1), offCenter (m + 1), offCenter m,
    adjacent (m + 1 + 1 + 1), adjacent (m + 1 + 1), adjacent (m + 1), adjacent m]
  push_cast
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have p1 : (2 : ℚ) ^ (2 * (m + 1) + 3) = 4 * 2 ^ (2 * m + 3) := by ring
  have p2 : (2 : ℚ) ^ (2 * (m + 1 + 1) + 3) = 16 * 2 ^ (2 * m + 3) := by ring
  have p3 : (2 : ℚ) ^ (2 * (m + 1 + 1 + 1) + 3) = 64 * 2 ^ (2 * m + 3) := by ring
  rw [p1, p2, p3]
  field_simp
  ring

end A221703Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a221703.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 1 + 1 + 2 by omega, show m + 5 - 2 = m + 1 + 2 by omega,
    show m + 5 - 3 = m + 2 by omega]
  have h := A221703Aux.main' m
  rw [show m + 1 + 1 + 1 + 2 = m + 5 from rfl] at h
  exact h
