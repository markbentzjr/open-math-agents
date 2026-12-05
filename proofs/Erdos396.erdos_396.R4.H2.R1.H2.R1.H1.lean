import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Legendre in digit-sum form: (p - 1) v_p C(2m, m) = 2 s_p(m) - s_p(2m), and multiplying by p
prepends a zero digit, so the digit sums of p q and 2 p q equal those of q and 2 q. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H1 := by
  intro p q hp
  haveI := Fact.mk hp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hd : ∀ m : ℕ, 0 < m → (Nat.digits p (p * m)).sum = (Nat.digits p m).sum := by
    intro m hm
    have h := Nat.digits_base_pow_mul (b := p) (k := 1) (m := m) hp.one_lt hm
    rw [pow_one] at h
    rw [h]
    simp
  have h1 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := p * q)
    (n := p * (2 * q)) (Nat.mul_le_mul_left p (by omega))
  have h2 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := q) (n := 2 * q)
    (by omega)
  have e1 : p * (2 * q) - p * q = p * q := by
    rw [← Nat.mul_sub]
    congr 1
    omega
  have e2 : 2 * q - q = q := by omega
  rw [e1, hd q hq, hd (2 * q) (by omega)] at h1
  rw [e2] at h2
  have h3 : (p - 1) * padicValNat p ((p * (2 * q)).choose (p * q))
      = (p - 1) * padicValNat p ((2 * q).choose q) := by rw [h1, h2]
  have h4 := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) h3
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose, show 2 * (p * q) = p * (2 * q) by ring]
  exact h4
