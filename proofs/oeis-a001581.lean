import OMAStatements.S_oeis_a001581

namespace OMA.S_oeis_a001581

lemma Z1 : Monotone (fun m => (losingUpTo m).length) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [losingUpTo]
  split <;> simp

lemma Z6 {i x : ℕ} (hx : 0<x) (hi : i+2 ≤ (losingUpTo x).length)
    (hprev : (losingUpTo (x-1)).length < i+2) : a i=x := by
  change sInf {m : ℕ | i+2 ≤ (losingUpTo m).length}=x
  refine le_antisymm (Nat.sInf_le hi) ?_
  have w1 := Nat.sInf_mem (s := {m : ℕ | i+2 ≤ (losingUpTo m).length}) ⟨x,hi⟩
  by_contra! hbad
  have le' := Z1 (show sInf {m : ℕ | i+2 ≤ (losingUpTo m).length} ≤ x-1 by omega)
  exact (Nat.not_lt_of_ge (w1.trans le')) hprev

open PowerSeries

/-- Coefficients Z8 by the proposed rational function, in blocks of seven. -/
def Z8 (n : ℕ) : ℤ := (36 : ℤ) * (n/7 : ℕ) +
  ([4,10,14,20,24,30,36] : List ℤ)[n%7]!

lemma Z9 (n : ℕ) : Z8 (n+7)=Z8 n+36 := by
  simp [Z8,Nat.add_div_right,Nat.add_mod_right]
  ring

noncomputable def Z10 (z : PowerSeries ℤ) :=
  C 4 + C 6*z^1 + C 4*z^2 + C 6*z^3 + C 4*z^4 + C 6*z^5 + C 6*z^6

lemma Z11 (z : PowerSeries ℤ) :
    2*(1+z)*(3*z^5+2*z^3+z^2+z+2) = Z10 z := by
  norm_num [Z10]
  ring

lemma Z12 (s z : PowerSeries ℤ) :
    s*((z^6+z^5+z^4+z^3+z^2+z+1)*(z-1)^2) =
      s-s*z^1-s*z^7+s*z^8 := by ring

lemma Z13 (d : ℕ) : coeff d (Z10 X) =
    (if d=0 then 4 else 0) + (if d=1 then 6 else 0) + (if d=2 then 4 else 0) +
    (if d=3 then 6 else 0) + (if d=4 then 4 else 0) +
    (if d=5 then 6 else 0) + (if d=6 then 6 else 0) := by
  simp only [Z10,map_add,coeff_C,coeff_C_mul_X_pow]

/-- The displayed rational function has these coefficients in every degree. -/
lemma Z14 :
    (PowerSeries.mk Z8) * ((X^6+X^5+X^4+X^3+X^2+X+1)*(X-1)^2) =
      2*(1+X)*(3*X^5+2*X^3+X^2+X+2) := by
  rw [Z12,Z11]
  ext d
  simp only [map_add,map_sub,coeff_mul_X_pow',coeff_mk,Z13]
  by_cases h : d<8
  · interval_cases d <;> decide
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 8≤d by omega)
    simp only [show 1≤8+k by omega, show 7≤8+k by omega, show 8≤8+k by omega,
      if_true, show 8+k-1=k+7 by omega, show 8+k-7=k+1 by omega, show 8+k-8=k by omega]
    rw [show 8+k=(k+1)+7 by omega,Z9,Z9]
    simp (disch := omega)

end OMA.S_oeis_a001581

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a001581 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001581.main) := by
  intro h
  have w3 := h.trans Z14.symm
  have hd : ((X^6+X^5+X^4+X^3+X^2+X+1)*(X-1)^2 : PowerSeries ℤ) ≠ 0 := by
    intro he
    have := congrArg (constantCoeff (R := ℤ)) he
    norm_num at this
  have hs := mul_right_cancel₀ hd w3
  have hc := congrArg (coeff 27) hs
  have : a 27 = 150 := Z6 (by norm_num) (by decide +kernel) (by decide +kernel)
  simp only [series, coeff_mk, this, show Z8 27 = 144 by decide] at hc
  norm_num at hc
