import OMAStatements.S_mo_103986
import Mathlib

/-!
MathOverflow 103986: the proposed bound fails at `n = 2`, `d = 23`. The middle coefficient of
`(1 + x + x^2)^23` (degree 23) is 9513228123, while the largest multinomial coefficient
`binom(23; k_0, k_1, k_2)` is `23!/(8!^2 7!) = 3155170590`, and `binom(3, 1) * 3155170590 =
9465511770 < 9513228123`.
The coefficients are computed through a list of coefficients obtained by repeated convolution
with `[1, 1, 1, 1, 1]` (lemma `row_coeff`), the maximum multinomial coefficient by kernel
computation.
-/

namespace OMA.MO103986

open OMA.S_mo_103986 Polynomial

/-- Convolution of a coefficient list with `n + 1` ones. -/
def conv (n : ℕ) (l : List ℕ) : List ℕ :=
  (List.range (l.length + n)).map
    (fun k => ∑ i ∈ Finset.range (n + 1), if i ≤ k then l.getD (k - i) 0 else 0)

/-- The coefficient list of `(1 + x + ... + x^n)^d`. -/
def row (n : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | d + 1 => conv n (row n d)

lemma conv_getD (n : ℕ) (l : List ℕ) (k : ℕ) :
    (conv n l).getD k 0 =
      ∑ i ∈ Finset.range (n + 1), if i ≤ k then l.getD (k - i) 0 else 0 := by
  unfold conv
  by_cases hk : k < l.length + n
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    split_ifs with h
    · exact List.getD_eq_default _ _ (by omega)
    · rfl

lemma coeff_mul_sum (n : ℕ) (q : Polynomial ℕ) (k : ℕ) :
    ((∑ i ∈ Finset.range (n + 1), (X : Polynomial ℕ) ^ i) * q).coeff k =
      ∑ i ∈ Finset.range (n + 1), if i ≤ k then q.coeff (k - i) else 0 := by
  rw [Finset.sum_mul, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.coeff_X_pow_mul']

lemma row_coeff (n d k : ℕ) :
    ((∑ i ∈ Finset.range (n + 1), (X : Polynomial ℕ) ^ i) ^ d).coeff k = (row n d).getD k 0 := by
  induction d generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [row]
    · simp [row, Polynomial.coeff_one]
  | succ d ih =>
    rw [pow_succ', coeff_mul_sum, row, conv_getD]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ih]

lemma row_val : (row 2 23).getD 23 0 = 9513228123 := by decide +kernel

lemma C_le : OMA.S_mo_103986.C 2 23 ≤ 3155170590 := by
  unfold OMA.S_mo_103986.C
  decide +kernel

lemma M_ge : 9513228123 ≤ M 2 23 := by
  unfold M
  rw [← row_val, ← row_coeff]
  exact Finset.le_sup (f := fun k =>
    ((∑ i ∈ Finset.range (2 + 1), (X : Polynomial ℕ) ^ i) ^ 23).coeff k)
    (Finset.mem_range.mpr (by norm_num))

end OMA.MO103986

open OMA.S_mo_103986 OMA.MO103986 in
theorem OMA.solution : type_of% @OMA.S_mo_103986.main := by
  intro h
  have h1 := h 2 23
  have hch : (2 + 1).choose ((2 + 1) / 2) = 3 := by decide
  rw [hch] at h1
  have := M_ge
  have := C_le
  omega
