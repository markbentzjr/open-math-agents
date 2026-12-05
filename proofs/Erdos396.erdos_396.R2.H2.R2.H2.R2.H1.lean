import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H1: a base-p carry of n + n read off the cofactor.
-- Write n = p * m + i with m = (n - i) / p and 2 i < p. For j = 1 the residue n % p is i,
-- and 2 i < p, so there is no carry there. For j = s + 1 the residue is p * (m % p ^ s) + i,
-- and p ^ (s + 1) <= 2 * (p * (m % p ^ s) + i) holds iff p ^ s <= 2 * (m % p ^ s).

namespace OMA.Helpers

theorem e396pd_first_digit (p i m : ℕ) (hp : 1 < p) (hi : 2 * i < p) :
    ¬ p ^ 1 ≤ 2 * ((p * m + i) % p ^ 1) := by
  rw [pow_one, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

theorem e396pd_residue (p i m s : ℕ) (hp : 1 < p) (hi : 2 * i < p) :
    (p * m + i) % p ^ (s + 1) = p * (m % p ^ s) + i := by
  have hps : 0 < p ^ s := Nat.pow_pos (by omega)
  have hlt : m % p ^ s < p ^ s := Nat.mod_lt _ hps
  have hsplit := Nat.div_add_mod m (p ^ s)
  have hrw : p * m + i = p ^ (s + 1) * (m / p ^ s) + (p * (m % p ^ s) + i) := by
    rw [pow_succ]
    conv_lhs => rw [← hsplit]
    ring
  rw [hrw, Nat.mul_add_mod]
  apply Nat.mod_eq_of_lt
  rw [pow_succ]
  have hA : p * (m % p ^ s + 1) ≤ p * p ^ s := Nat.mul_le_mul_left _ hlt
  rw [mul_add, mul_one] at hA
  have hB : p ^ s * p = p * p ^ s := mul_comm _ _
  omega

theorem e396pd_shift_iff (p i m s : ℕ) (hp : 1 < p) (hi : 2 * i < p) :
    p ^ (s + 1) ≤ 2 * ((p * m + i) % p ^ (s + 1)) ↔ p ^ s ≤ 2 * (m % p ^ s) := by
  rw [e396pd_residue p i m s hp hi, pow_succ]
  have hC : 2 * (p * (m % p ^ s) + i) = p * (2 * (m % p ^ s)) + 2 * i := by ring
  have hD : p ^ s * p = p * p ^ s := mul_comm _ _
  constructor
  · intro h
    by_contra hneg
    have hlt : 2 * (m % p ^ s) + 1 ≤ p ^ s := by omega
    have hE : p * (2 * (m % p ^ s) + 1) ≤ p * p ^ s := Nat.mul_le_mul_left _ hlt
    rw [mul_add, mul_one] at hE
    omega
  · intro h
    have hF : p * p ^ s ≤ p * (2 * (m % p ^ s)) := Nat.mul_le_mul_left _ h
    omega

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2.H1 := by
  intro p i n hp hi hin hdv
  have hn : n = p * ((n - i) / p) + i := by
    have := Nat.mul_div_cancel' hdv
    omega
  generalize hm : (n - i) / p = m at hn ⊢
  subst hn
  constructor
  · rintro ⟨j, hj1, hj⟩
    obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, by omega⟩
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · subst hs0
      exact absurd hj (OMA.Helpers.e396pd_first_digit p i m hp hi)
    · exact ⟨s, hspos, (OMA.Helpers.e396pd_shift_iff p i m s hp hi).mp hj⟩
  · rintro ⟨s, hspos, h⟩
    exact ⟨s + 1, by omega, (OMA.Helpers.e396pd_shift_iff p i m s hp hi).mpr h⟩
-- Re-run after the statement or reduction merged upstream.
