import OMAStatements.S_oeis_a072134
import Mathlib

/-!
Proof of all three Barker identities for A072134.
Source: https://oeis.org/A072134. Credit: @rgoldman73-dev (Codex).
We use the earlier published union description, as documented in the statement.
Solving its affine recurrence gives the even and odd subsequences; these give
the third-order recurrence and the real closed form. Coefficient extraction
then proves the generating function, including the exceptional first terms.
-/

namespace A072134Proof
open OMA.S_oeis_a072134

lemma v_formula (k : ℕ) : v k = 6*(3:ℤ)^k-1 := by
  induction k with
  | zero => norm_num [v]
  | succ k ih => simp only [v, ih, pow_succ]; ring

lemma a_formula (n : ℕ) (hn : 3 ≤ n) :
    a n = 2*(3:ℤ)^(n/2) - if n%2=0 then 1 else -1 := by
  simp (disch := omega) only [a, if_neg]
  rw [v_formula]
  have hp := pow_succ (3:ℤ) (n/2-1)
  rw [show n/2-1+1=n/2 by omega] at hp
  split_ifs <;> linarith

lemma order_three (n : ℕ) (hn : 3 ≤ n) :
    a (n+3)+a (n+2)-3*a (n+1)-3*a n = 0 := by
  simp (disch := omega) only [a_formula]
  have h2 : (n+2)/2=n/2+1 := by omega
  have h3 : (n+3)/2=(n+1)/2+1 := by omega
  rw [h2,h3]
  have hp : n%2=0 ∨ n%2=1 := by omega
  rcases hp with hp | hp <;>
    simp (disch := omega) only [if_pos, if_neg] <;>
    simp only [pow_succ] <;> ring

lemma recurrence (n : ℕ) (hn : 5<n) :
    a n = -a (n-1)+3*a (n-2)+3*a (n-3) := by
  have h := order_three (n-3) (by omega)
  have e1 : n-3+1=n-2 := by omega
  have e2 : n-3+2=n-1 := by omega
  have e3 : n-3+3=n := by omega
  rw [e1,e2,e3] at h
  linarith

lemma closed_form (n : ℕ) (hn : 2<n) :
    (a n : ℝ) = -(-1:ℝ)^n + (3:ℝ)^(((n:ℝ)-1)/2) *
      (1-(-1:ℝ)^n+Real.sqrt 3+(-1:ℝ)^n*Real.sqrt 3) := by
  rw [a_formula n (by omega)]
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k,rfl⟩ := he
    have hk : 2≤k := by omega
    have hdiv : (k+k)/2=k := by omega
    have hmod : (k+k)%2=0 := by omega
    rw [hdiv,if_pos hmod]
    push_cast
    have hm : (-1:ℝ)^(k+k)=1 := by
      rw [show k+k=2*k by omega,pow_mul]
      norm_num
    rw [hm]
    have he : (((k:ℝ)+k)-1)/2 = ((k-1:ℕ):ℝ)+1/2 := by
      rw [Nat.cast_sub (by omega : 1≤k)]; push_cast; ring
    rw [he,Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_natCast,← Real.sqrt_eq_rpow]
    have hp := pow_succ (3:ℝ) (k-1)
    rw [show k-1+1=k by omega] at hp
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    rw [hp]
    linear_combination -2*(3:ℝ)^(k-1)*hs
  · obtain ⟨k,rfl⟩ := ho
    have hdiv : (2*k+1)/2=k := by omega
    have hmod : (2*k+1)%2≠0 := by omega
    rw [hdiv,if_neg hmod]
    push_cast
    have hm : (-1:ℝ)^(2*k+1) = -1 := by simp [pow_add,pow_mul]
    rw [hm]
    have he : (((2:ℝ)*k+1)-1)/2=(k:ℝ) := by ring
    rw [he,Real.rpow_natCast]
    ring

open PowerSeries

lemma generating_function :
    (1+X)*(1-3*X^2)*mk a =
      (3+8*X+2*X^2-11*X^3-9*X^4-3*X^5 : PowerSeries ℤ) := by
  have lhs : (1+X)*(1-3*X^2)*mk a =
      mk a + mk a*X^1 - C 3*(mk a*X^2) - C 3*(mk a*X^3) := by
    norm_num [map_ofNat]; ring
  have rhs : (3+8*X+2*X^2-11*X^3-9*X^4-3*X^5 : PowerSeries ℤ) =
      C 3*X^0+C 8*X^1+C 2*X^2-C 11*X^3-C 9*X^4-C 3*X^5 := by
    norm_num [map_ofNat]
  rw [lhs,rhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  by_cases hn : 6≤n
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [recurrence n (by omega)]
  · interval_cases n <;> norm_num [a,v]

end A072134Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a072134.main :=
  ⟨A072134Proof.generating_function,A072134Proof.closed_form,A072134Proof.recurrence⟩
