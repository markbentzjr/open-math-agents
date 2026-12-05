import OMAStatements.S_oeis_a007390
import Mathlib

/-!
Derivation of Barker's A007390 identities from Irvine's earlier Lucas formula.
Source: https://oeis.org/A007390. Credit: @rgoldman73-dev (Codex).
The parity correction is affine on each parity class, so (1-X²)² kills
its tail. Multiplying by the Fibonacci factor gives the order-six recurrence.
-/

namespace A007390Proof
open OMA.S_oeis_a007390

lemma order_six (n : ℕ) (hn : 2 ≤ n) :
    a (n+6)-a (n+5)-3*a (n+4)+2*a (n+3)+3*a (n+2)-a (n+1)-a n = 0 := by
  have hp : n%2=0 ∨ n%2=1 := by omega
  rcases hp with hp | hp <;>
    simp only [a, lucas, b] <;>
    simp (disch := omega) only [if_pos, if_neg] <;>
    simp only [Nat.fib_add_two, Nat.cast_add] <;> ring

lemma recurrence (n : ℕ) (hn : 7 < n) :
    a n = a (n-1)+3*a (n-2)-2*a (n-3)-3*a (n-4)+a (n-5)+a (n-6) := by
  have h := order_six (n-6) (by omega)
  have e1 : n-6+1=n-5 := by omega
  have e2 : n-6+2=n-4 := by omega
  have e3 : n-6+3=n-3 := by omega
  have e4 : n-6+4=n-2 := by omega
  have e5 : n-6+5=n-1 := by omega
  have e6 : n-6+6=n := by omega
  rw [e1,e2,e3,e4,e5,e6] at h
  linarith

open PowerSeries

lemma generating_function :
    (1-X)^2*(1+X)^2*(1-X-X^2) * mk a =
      (X^4*(4+X-2*X^2-X^3) : PowerSeries ℤ) := by
  have lhs : (1-X)^2*(1+X)^2*(1-X-X^2) * mk a =
      mk a - mk a*X^1 - C 3*(mk a*X^2) + C 2*(mk a*X^3)
        + C 3*(mk a*X^4) - mk a*X^5 - mk a*X^6 := by
    norm_num [map_ofNat]; ring
  have rhs : (X^4*(4+X-2*X^2-X^3) : PowerSeries ℤ) =
      C 4*X^4 + X^5 - C 2*X^6 - X^7 := by norm_num [map_ofNat]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk,
    coeff_X_pow, coeff_C]
  by_cases hn : 8 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [recurrence n (by omega)]
  · interval_cases n <;> norm_num [a, lucas, b, Nat.fib_add_two]

end A007390Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a007390.main :=
  ⟨A007390Proof.generating_function, A007390Proof.recurrence⟩
