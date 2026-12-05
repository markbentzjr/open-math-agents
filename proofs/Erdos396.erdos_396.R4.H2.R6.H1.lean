import OMAReductions.R_Erdos396_erdos_396_R4_H2_R6
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R6.H1: a low digit below p / 2 does not change v_p(C(2m, m)). Write s(m)
-- for the base-p digit sum. Legendre's formula (p - 1) v_p(m!) = m - s(m) and
-- (2m)! = C(2m, m) m! m! give (p - 1) v_p(C(2m, m)) = 2 s(m) - s(2m). For m = p q + i with 2i < p the
-- lowest digit of m is i and that of 2m = p (2q) + 2i is 2i, so s(m) = i + s(q), s(2m) = 2i + s(2q),
-- and the right side equals 2 s(q) - s(2q), the same expression for q.

namespace OMAStepE396LowDigit

/-- The digit sum after appending a lowest digit `r < p`. -/
theorem digits_sum_add (p : ℕ) (hp : 1 < p) (r q : ℕ) (hr : r < p) :
    (p.digits (p * q + r)).sum = r + (p.digits q).sum := by
  by_cases h : r = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have hxy : r ≠ 0 ∨ q ≠ 0 := not_and_or.mp h
    rw [add_comm, Nat.digits_add p hp r q hr hxy, List.sum_cons]

/-- Legendre's formula for the central binomial coefficient, over `ℤ`. -/
theorem key (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    ((p : ℤ) - 1) * ((Nat.centralBinom m).factorization p : ℤ) =
      2 * ((p.digits m).sum : ℤ) - ((p.digits (2 * m)).sum : ℤ) := by
  have hfac : (2 * m).factorial = Nat.centralBinom m * m.factorial * m.factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rw [show 2 * m - m = m by omega] at h
    exact h.symm
  have hv : padicValNat p (2 * m).factorial =
      padicValNat p (Nat.centralBinom m) + padicValNat p m.factorial +
        padicValNat p m.factorial := by
    rw [hfac, padicValNat.mul (mul_ne_zero (Nat.centralBinom_ne_zero m) (Nat.factorial_ne_zero m))
      (Nat.factorial_ne_zero m), padicValNat.mul (Nat.centralBinom_ne_zero m)
      (Nat.factorial_ne_zero m)]
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have l1 : ((p : ℤ) - 1) * (padicValNat p m.factorial : ℤ) =
      (m : ℤ) - ((p.digits m).sum : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) (sub_one_mul_padicValNat_factorial (p := p) m)
    simp only [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub (Nat.digit_sum_le p m),
      Nat.cast_one] at h
    exact h
  have l2 : ((p : ℤ) - 1) * (padicValNat p (2 * m).factorial : ℤ) =
      ((2 * m : ℕ) : ℤ) - ((p.digits (2 * m)).sum : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) (sub_one_mul_padicValNat_factorial (p := p) (2 * m))
    simp only [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub (Nat.digit_sum_le p (2 * m)),
      Nat.cast_one] at h
    exact h
  rw [Nat.factorization_def _ hp.out]
  rw [hv] at l2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at l2
  linear_combination l2 - 2 * l1

theorem main (p q i : ℕ) (hp : p.Prime) (hi : 2 * i < p) :
    (Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p := by
  have := Fact.mk hp
  have h1 := key p (p * q + i)
  have h2 := key p q
  have hs1 := digits_sum_add p hp.one_lt i q (by omega)
  have hs2 := digits_sum_add p hp.one_lt (2 * i) (2 * q) hi
  rw [show 2 * (p * q + i) = p * (2 * q) + 2 * i by ring, hs2, hs1] at h1
  have hp1 : ((p : ℤ) - 1) ≠ 0 := by
    have := hp.two_le
    omega
  have h3 : ((p : ℤ) - 1) * ((Nat.centralBinom (p * q + i)).factorization p : ℤ) =
      ((p : ℤ) - 1) * ((Nat.centralBinom q).factorization p : ℤ) := by
    rw [h1, h2]
    push_cast
    ring
  exact_mod_cast mul_left_cancel₀ hp1 h3

end OMAStepE396LowDigit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R6.H1 := by
  intro p q i hp hi
  exact OMAStepE396LowDigit.main p q i hp hi
