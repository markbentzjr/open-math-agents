import OMAStatements.S_oeis_a399491
import Mathlib

/-!
# OEIS A399491: if the least m > n with (n^2+1)(m^2+1) a square is 4n^3+3n, there is exactly one fundamental solution

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Put D = n^2+1, u = 2n^2+1, v = 2n (u^2 - D v^2 = 1) and c = 4n^3+3n. A fundamental solution is a
positive solution (x, y) of x^2 - D y^2 = D with u*y < v*x; (D, n) is one. From u^2 y^2 < v^2 x^2 =
v^2 D (y^2+1) and u^2 - D v^2 = 1 one gets y^2 < 4n^2 D < (2n^2+1)^2, so y <= 2n^2 < c. Assume c is
the least m > n with D(m^2+1) a square, and let (x, y) be fundamental. If y > n then y is a smaller
admissible m: contradiction. If y < n, then x <= n^2 and x^2 - (ny+1)^2 = (n-y)^2 > 0 give x >=
ny+2; the pair (X, Y) = (u x - D v y, v x - u y) is again a solution, with Y >= 2n(ny+2) - (2n^2+1)y
= 4n - y > n and Y <= 2n x <= 2n^3 < c: contradiction again. So y = n and x = D: the fundamental
solution is unique.
-/

open OMA.S_oeis_a399491

namespace OMA.A399491Proof

lemma canonical (n : ℕ) (hn : 1 ≤ n) : IsFundamental n (n ^ 2 + 1) n := by
  refine ⟨by positivity, by omega, by ring, ?_⟩
  nlinarith

lemma reduced_bound (n x y : ℕ)
    (heq : x ^ 2 = (n ^ 2 + 1) * (y ^ 2 + 1))
    (hred : (2 * n ^ 2 + 1) * y < 2 * n * x) : y ≤ 2 * n ^ 2 := by
  have hs := Nat.pow_lt_pow_left hred (by decide : 2 ≠ 0)
  have hm := congrArg (fun t : ℕ => (2 * n) ^ 2 * t) heq
  have hy : y ^ 2 < (2 * n ^ 2 + 1) ^ 2 := by
    nlinarith only [hs, hm]
  have := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hy
  omega

lemma bound_lt_cubic (n : ℕ) (hn : 1 ≤ n) : 2 * n ^ 2 < 4 * n ^ 3 + 3 * n := by
  have h := Nat.mul_le_mul_left (n ^ 2) hn
  nlinarith only [h, hn]

lemma smaller_x_bounds (n x y : ℕ) (hyn : y < n)
    (heq : x ^ 2 = (n ^ 2 + 1) * (y ^ 2 + 1)) :
    x ≤ n ^ 2 ∧ n * y + 2 ≤ x := by
  have hy2 := Nat.pow_lt_pow_left hyn (by decide : 2 ≠ 0)
  have hy2' : y ^ 2 + 1 ≤ n ^ 2 := by omega
  have hm := Nat.mul_le_mul_left (n ^ 2 + 1) hy2'
  have hx2 : x ^ 2 < (n ^ 2 + 1) ^ 2 := by nlinarith only [heq, hm]
  have hx : x < n ^ 2 + 1 :=
    (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hx2
  have hdiff : 0 < ((n : ℤ) - y) ^ 2 := by
    have : (n : ℤ) - y ≠ 0 := by omega
    exact sq_pos_of_ne_zero this
  have hcross : 2 * n * y < n ^ 2 + y ^ 2 := by
    have hz : 2 * (n : ℤ) * y < (n : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
      nlinarith only [hdiff]
    exact_mod_cast hz
  have hlow2 : (n * y + 1) ^ 2 < x ^ 2 := by nlinarith only [heq, hcross]
  have hlow : n * y + 1 < x :=
    (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlow2
  omega

lemma reflected_equation (n x y : ℤ)
    (heq : x ^ 2 = (n ^ 2 + 1) * (y ^ 2 + 1)) :
    ((2 * n ^ 2 + 1) * x - (n ^ 2 + 1) * 2 * n * y) ^ 2 =
      (n ^ 2 + 1) * ((2 * n * x - (2 * n ^ 2 + 1) * y) ^ 2 + 1) := by
  calc
    _ = (n ^ 2 + 1) * (2 * n * x - (2 * n ^ 2 + 1) * y) ^ 2 +
        (x ^ 2 - (n ^ 2 + 1) * y ^ 2) := by ring
    _ = _ := by rw [heq]; ring

lemma smaller_impossible (n x y : ℕ) (hn : 1 ≤ n)
    (hleast : IsLeast {m : ℕ | n < m ∧ IsSquare ((n ^ 2 + 1) * (m ^ 2 + 1))}
      (4 * n ^ 3 + 3 * n))
    (hf : IsFundamental n x y) (hyn : y < n) : False := by
  obtain ⟨hxpos, hypos, heq, hred⟩ := hf
  obtain ⟨hxupper, hxlower⟩ := smaller_x_bounds n x y hyn heq
  let Y : ℕ := 2 * n * x - (2 * n ^ 2 + 1) * y
  have hYadd : Y + (2 * n ^ 2 + 1) * y = 2 * n * x :=
    Nat.sub_add_cancel (Nat.le_of_lt hred)
  have hmul_lower := Nat.mul_le_mul_left (2 * n) hxlower
  have hYlower : n < Y := by nlinarith only [hYadd, hmul_lower, hyn, hn]
  have hYupper : Y ≤ 2 * n ^ 3 := by
    have hm := Nat.mul_le_mul_left (2 * n) hxupper
    nlinarith only [hYadd, hm]
  have hYc : Y < 4 * n ^ 3 + 3 * n := by nlinarith only [hYupper, hn]
  let X : ℕ := ((2 * (n : ℤ) ^ 2 + 1) * x - ((n : ℤ) ^ 2 + 1) * 2 * n * y).natAbs
  have heqz : (x : ℤ) ^ 2 = ((n : ℤ) ^ 2 + 1) * ((y : ℤ) ^ 2 + 1) := by
    exact_mod_cast heq
  have hYaddz : (Y : ℤ) + (2 * (n : ℤ) ^ 2 + 1) * y = 2 * (n : ℤ) * x := by
    exact_mod_cast hYadd
  have hYz : (Y : ℤ) = 2 * (n : ℤ) * x - (2 * (n : ℤ) ^ 2 + 1) * y := by
    omega
  have hXeq : (X : ℤ) ^ 2 = ((n : ℤ) ^ 2 + 1) * ((Y : ℤ) ^ 2 + 1) := by
    dsimp [X]
    rw [Int.natAbs_sq, hYz]
    exact reflected_equation n x y heqz
  have hXeq_nat : X ^ 2 = (n ^ 2 + 1) * (Y ^ 2 + 1) := by exact_mod_cast hXeq
  have hsq : IsSquare ((n ^ 2 + 1) * (Y ^ 2 + 1)) :=
    ⟨X, by simpa only [pow_two] using hXeq_nat.symm⟩
  have hmin := hleast.2 ⟨hYlower, hsq⟩
  omega

lemma unique_coordinates (n x y : ℕ) (hn : 1 ≤ n)
    (hleast : IsLeast {m : ℕ | n < m ∧ IsSquare ((n ^ 2 + 1) * (m ^ 2 + 1))}
      (4 * n ^ 3 + 3 * n))
    (hf : IsFundamental n x y) : x = n ^ 2 + 1 ∧ y = n := by
  have heq := hf.2.2.1
  have hyupper := reduced_bound n x y heq hf.2.2.2
  have hc := bound_lt_cubic n hn
  have hy : y = n := by
    rcases lt_trichotomy y n with hlt | hequal | hgt
    · exact False.elim (smaller_impossible n x y hn hleast hf hlt)
    · exact hequal
    · have hsq : IsSquare ((n ^ 2 + 1) * (y ^ 2 + 1)) :=
        ⟨x, by simpa only [pow_two] using heq.symm⟩
      have hmin := hleast.2 ⟨hgt, hsq⟩
      omega
  refine ⟨?_, hy⟩
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  change x ^ 2 = (n ^ 2 + 1) ^ 2
  rw [heq, hy]
  ring

end OMA.A399491Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a399491.main := by
  intro n hn hleast
  refine ⟨(n ^ 2 + 1, n), OMA.A399491Proof.canonical n hn, ?_⟩
  rintro ⟨x, y⟩ hf
  obtain ⟨hx, hy⟩ := OMA.A399491Proof.unique_coordinates n x y hn hleast hf
  exact Prod.ext hx hy
