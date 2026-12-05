import OMAReductions.R_Erdos396_erdos_396_R7
import Mathlib

-- Step Erdos396.erdos_396.R7.H1: hypothesis H1 of reduction Erdos396.erdos_396.R7
-- Credit: @futurum-dev

/-! Compare p-adic valuations. For p > n the falling factorial has valuation 0. For p <= n, Legendre in
digit-sum form gives (p - 1) v_p C(2n, n) = 2 s_p(n) - s_p(2n), so the hypothesis says exactly that the
valuation of the falling factorial is at most that of the central binomial coefficient. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7.H1 := by
  intro k n hkn h
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  rw [← Nat.factorization_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
  haveI := Fact.mk hp
  have hsum : (n.descFactorial (k + 1)).factorization p
      = ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) := by
    rw [Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
      Finsupp.finset_sum_apply]
    exact Finset.sum_congr rfl (fun i _ => Nat.factorization_def _ hp)
  rw [hsum, Nat.factorization_def _ hp]
  rcases Nat.lt_or_ge n p with hnp | hpn
  · have h0 : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd
        (Nat.not_dvd_of_pos_of_lt (by have := Finset.mem_range.mp hi; omega) (by omega)))
    rw [h0]
    exact Nat.zero_le _
  · have hkey := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := n) (n := 2 * n)
      (by omega)
    have e : 2 * n - n = n := by omega
    rw [e, ← Nat.centralBinom_eq_two_mul_choose] at hkey
    have hh := h p hp hpn
    have hmul : (p - 1) * ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
        ≤ (p - 1) * padicValNat p n.centralBinom := by
      rw [hkey]
      omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.sub_pos_of_lt hp.one_lt)
