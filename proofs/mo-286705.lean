import OMAStatements.S_mo_286705
import Mathlib

open Polynomial Finset OMA.S_mo_286705

private theorem mul0 (p q : ℝ[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [Polynomial.coeff_mul]

private theorem mul1 (p q : ℝ[X]) : (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem mul2 (p q : ℝ[X]) : (p*q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem pow_coeff (p : ℝ[X]) (hp : p.coeff 0 = 1) (n : ℕ) :
    (p^n).coeff 0 = 1 ∧ (p^n).coeff 1 = n * p.coeff 1 ∧
    2 * (p^n).coeff 2 = (n : ℝ) * ((n : ℝ)-1) * p.coeff 1 ^ 2 + 2 * n * p.coeff 2 := by
  induction n with
  | zero => norm_num [Polynomial.coeff_one]
  | succ n ih =>
      rw [pow_succ, mul0, mul1, mul2]
      rcases ih with ⟨h0,h1,h2⟩
      rw [h0,h1,hp]
      push_cast
      constructor
      · ring
      constructor
      · ring
      · nlinarith
private theorem base_coeff (d : ℕ) (hd : 2 ≤ d) :
    (∑ j ∈ range (d+1), (X : ℝ[X])^j).coeff 0 = 1 ∧
    (∑ j ∈ range (d+1), (X : ℝ[X])^j).coeff 1 = 1 ∧
    (∑ j ∈ range (d+1), (X : ℝ[X])^j).coeff 2 = 1 := by
  simp [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, show 1 < d+1 by omega,
    show 2 < d+1 by omega]
private theorem value_coeff (d n : ℕ) (hd : 2 ≤ d) (i : Fin (n+1)) :
    value d 1 n i = (n : ℝ) - 2 * i.val ∧
    2 * value d 2 n i = ((n : ℝ) - 2 * i.val)^2 + ((n : ℝ) - 2 * i.val) := by
  let p : ℝ[X] := 1 - X
  let q : ℝ[X] := ∑ j ∈ range (d+1), X^j
  have hp0 : p.coeff 0 = 1 := by norm_num [p, coeff_sub, coeff_one, coeff_X]
  have hp1 : p.coeff 1 = -1 := by norm_num [p, coeff_sub, coeff_one, coeff_X]
  have hp2 : p.coeff 2 = 0 := by norm_num [p, coeff_sub, coeff_one, coeff_X]
  obtain ⟨hq0, hq1, hq2⟩ := base_coeff d hd
  have hq0' : q.coeff 0 = 1 := hq0
  have hq1' : q.coeff 1 = 1 := hq1
  have hq2' : q.coeff 2 = 1 := hq2
  obtain ⟨p0,p1,p2⟩ := pow_coeff p hp0 i.val
  obtain ⟨q0,q1,q2⟩ := pow_coeff q hq0' (n-i.val)
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hn : ((n - i.val : ℕ) : ℝ) = (n : ℝ) - i.val := by exact Nat.cast_sub hi
  rw [hn] at q2
  change (p ^ i.val * q ^ (n-i.val)).coeff 1 = _ ∧ 2 * (p ^ i.val * q ^ (n-i.val)).coeff 2 = _
  rw [mul1,mul2,p0,p1,q0,q1,hp1,hp2,hq1',hq2',hn] at *
  constructor <;> nlinarith
theorem OMA.solution : type_of% @OMA.S_mo_286705.main := by
  intro d n hd w hw
  constructor
  · rintro ⟨h1,h2⟩ i hi
    have hs : (∑ j : Fin (n+1), w j * ((n : ℝ) - 2*j.val)^2) = 0 := by
      calc
        _ = ∑ j : Fin (n+1), (2 * (w j * value d 2 n j) - w j * value d 1 n j) := by
          apply Finset.sum_congr rfl
          intro j hj
          obtain ⟨v1,v2⟩ := value_coeff d n hd j
          rw [v1]
          nlinarith [congrArg (fun t : ℝ => w j * t) v2]
        _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]; ring
    have ht : w i * ((n : ℝ) - 2*i.val)^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (sq_nonneg _))).mp hs i (Finset.mem_univ _)
    have hne : (n : ℝ) - 2*i.val ≠ 0 := by
      intro hzero
      apply hi
      have hcast : ((2*i.val : ℕ) : ℝ) = (n : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ hne)
  · intro hz
    constructor <;> apply Finset.sum_eq_zero <;> intro i hi
    all_goals
      by_cases h : 2*i.val = n
      · have hcast : (2 : ℝ) * i.val = n := by exact_mod_cast h
        obtain ⟨v1,v2⟩ := value_coeff d n hd i
        have ht : (n : ℝ) - 2*i.val = 0 := by linarith
        rw [ht] at v1 v2
        norm_num at v2
        have hv2 : value d 2 n i = 0 := by linarith
        simp [v1, hv2]
      · simp [hz i h]