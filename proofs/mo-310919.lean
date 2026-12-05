import OMAStatements.S_mo_310919
import Mathlib

open ArithmeticFunction Finset

namespace DivisorResidue

lemma blocks (a : ZMod 8) (h₂ : a^2 = 1) (h₄ : 2 + 2*a = 4) (t : ℕ) :
    (∑ i ∈ range (4*t+2), a^i) = 4*(t : ZMod 8)+a+1 := by
  induction t with
  | zero => simp [sum_range_succ]; ring
  | succ t ih =>
    rw [show 4*(t+1)+2 = (4*t+2)+1+1+1+1 by omega]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    have he : a^(4*t+2) = 1 := by
      rw [show 4*t+2 = 2*(2*t+1) by omega, pow_mul, h₂, one_pow]
    simp only [pow_succ _ (4*t+2), pow_succ _ ((4*t+2)+1), pow_succ _ ((4*t+2)+1+1),
      he, one_mul, Nat.cast_succ]
    have haa : a*a = 1 := by simpa [pow_two] using h₂
    rw [haa, one_mul]
    linear_combination h₄

lemma powerSum (p k : ℕ) (hp : p % 4 = 1) (hk : k % 4 = 1) :
    (∑ i ∈ range (k+1), p^i) % 8 = (4*(k/4)+p+1) % 8 := by
  have hpk : (p : ZMod 8) = 1 ∨ (p : ZMod 8) = 5 := by
    have hh : p % 8 = 1 ∨ p % 8 = 5 := by omega
    rcases hh with hh | hh
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff' p 1 8).mpr hh)
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff' p 5 8).mpr hh)
  apply (ZMod.natCast_eq_natCast_iff' _ _ 8).mp
  push_cast
  have hk' : k+1 = 4*(k/4)+2 := by omega
  rw [hk']
  exact blocks (p : ZMod 8) (by rcases hpk with h | h <;> rw [h] <;> decide)
    (by rcases hpk with h | h <;> rw [h] <;> decide) (k/4)

end DivisorResidue

theorem OMA.solution : type_of% @OMA.S_mo_310919.main := by
  intro p k m hp hp4 hk4 hm hodd h
  have hcop : Nat.Coprime (p^k) (m^2) := hm.pow _ _
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_apply_prime_pow hp] at h
  simp only [mul_one] at h
  let s := ∑ i ∈ range (k+1), p^i
  let z := sigma 1 (m^2)
  change s*z = 2*(p^k*m^2) at h
  have hmod := DivisorResidue.powerSum p k hp4 hk4
  change s % 8 = _ at hmod
  have hpp : p^k % 4 = 1 := by
    rw [Nat.pow_mod, hp4, one_pow]
    decide
  have hmo : m % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (Nat.odd_mul.mp hodd).2)
  have hmm : m^2 % 4 = 1 := by
    have hh : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rw [Nat.pow_mod]
    rcases hh with hh | hh <;> rw [hh] <;> decide
  have hprod : (p^k*m^2) % 4 = 1 := by
    rw [Nat.mul_mod, hpp, hmm]
  have he : (s*z) % 8 = 2 := by omega
  have he' : ((s%8) * (z%8)) % 8 = 2 := by
    rw [← Nat.mul_mod, he]
  change (z % 4 = 1 ↔ p % 8 = k % 8) ∧
    (z % 4 = 3 ↔ p % 8 = (k + 4) % 8)
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  have hk8 : k % 8 = 1 ∨ k % 8 = 5 := by omega
  rcases hp8 with hp8 | hp8 <;> rcases hk8 with hk8 | hk8
  · have h₂ : s % 8 = 2 := by omega
    rw [h₂] at he'
    omega
  · have h₆ : s % 8 = 6 := by omega
    rw [h₆] at he'
    omega
  · have h₆ : s % 8 = 6 := by omega
    rw [h₆] at he'
    omega
  · have h₂ : s % 8 = 2 := by omega
    rw [h₂] at he'
    omega