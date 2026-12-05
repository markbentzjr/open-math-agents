import OMAReductions.R_Erdos396_erdos_396_R1_H2_R5
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R5.H1: the digit-sum form of Legendre's formula for C(2n, n) and the
-- carry bound from n + 1. Writing s for the base-p digit sum, Legendre's formula
-- (p - 1) v_p(m!) = m - s(m) for m = n and m = 2n, with (2n)! = C(2n, n) n! n!, gives
-- (p - 1) v_p(C(2n, n)) + s(2n) = 2 s(n). For the second part, Kummer's theorem counts v_p(C(2n, n)) as
-- the number of j >= 1 with p ^ j <= 2 (n mod p ^ j). If p ^ a divides n + 1, then for 1 <= j <= a
-- also p ^ j divides n + 1, so n mod p ^ j = p ^ j - 1 and 2 (p ^ j - 1) >= p ^ j: all of these a
-- positions carry.

namespace OMAStepE396LegendreKummer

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

theorem part1 (p n : ℕ) (hp : p.Prime) :
    (p - 1) * (Nat.centralBinom n).factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum := by
  have := Fact.mk hp
  have h := key p n
  have hp1 : 1 ≤ p := hp.one_lt.le
  have h' : (((p - 1) * (Nat.centralBinom n).factorization p + (p.digits (2 * n)).sum : ℕ) : ℤ) =
      ((2 * (p.digits n).sum : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  exact_mod_cast h'

theorem part2 (p a n : ℕ) (hp : p.Prime) (hdvd : p ^ a ∣ n + 1) :
    a ≤ (Nat.centralBinom n).factorization p := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, two_mul,
    padicValNat_choose' (b := a + Nat.log p (n + n) + 1) (by omega)]
  calc a = (Finset.Ico 1 (a + 1)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
      have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hdvd
      have hpj : 2 ≤ p ^ j :=
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
      have hmod : n % p ^ j = p ^ j - 1 := by
        obtain ⟨t, ht⟩ := hdj
        have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · rw [h0, mul_zero] at ht
            omega
          · exact h0
        have hn : n = (p ^ j - 1) + p ^ j * (t - 1) := by
          rw [Nat.mul_sub_one]
          have : p ^ j ≤ p ^ j * t := Nat.le_mul_of_pos_right _ ht1
          omega
        rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega

end OMAStepE396LegendreKummer

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R5.H1 :=
  ⟨fun p n hp => OMAStepE396LegendreKummer.part1 p n hp,
    fun p a n hp h => OMAStepE396LegendreKummer.part2 p a n hp h⟩
