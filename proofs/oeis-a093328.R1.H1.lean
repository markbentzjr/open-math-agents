import OMAReductions.R_oeis_a093328_R1
import Mathlib

/-! `2 n^2 + 3` is never a cube.

Suppose `k^3 = 2 n^2 + 3`; then `k` is odd.

* `k^3 - 1 = (k - 1) (k^2 + k + 1) = 2 (n^2 + 1)`. If `k` is `1` mod `4`, then `k^2 + k + 1` is
  `3` mod `4` and divides `n^2 + 1`. If `k = 8 i + 7`, then `(k - 1) / 2 = 4 i + 3` divides
  `n^2 + 1`. Both are impossible: `-1` is not a square modulo a number that is `3` mod `4`.
* `k^3 + 1 = (k + 1) (k^2 - k + 1) = 2 (n^2 + 2)`. If `k = 8 i + 3`, then `k^2 - k + 1` is `7` mod
  `8` and divides `n^2 + 2`, impossible: `-2` is not a square modulo a number that is `7` mod `8`.

Both facts about squares are read off the Jacobi symbol, so no prime factor has to be chosen. -/

namespace A093328

/-- `-1` is not a square modulo a natural number congruent to `3` mod `4`. -/
lemma not_dvd_sq_add_one (n : ℤ) (d : ℕ) (hd : d % 4 = 3) (h : (d : ℤ) ∣ n ^ 2 + 1) : False := by
  obtain ⟨c, hc⟩ := h
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hcop : IsCoprime n (d : ℤ) := ⟨-n, c, by linear_combination (-1 : ℤ) * hc⟩
  have h1 : jacobiSym (n ^ 2) d = 1 := jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have h2 : jacobiSym (-1) d = jacobiSym (n ^ 2) d :=
    jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨c, by linear_combination hc⟩)
  have h3 : jacobiSym (-1) d = -1 := by
    rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four hd]
  rw [h2, h1] at h3
  norm_num at h3

/-- `-2` is not a square modulo a natural number congruent to `7` mod `8`. -/
lemma not_dvd_sq_add_two (n : ℤ) (d : ℕ) (hd : d % 8 = 7) (h : (d : ℤ) ∣ n ^ 2 + 2) : False := by
  obtain ⟨c, hc⟩ := h
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  obtain ⟨e, he⟩ : ∃ e : ℕ, d = 2 * e + 1 := ⟨d / 2, by omega⟩
  have hde : (d : ℤ) = 2 * e + 1 := by exact_mod_cast he
  have hcop : IsCoprime n (d : ℤ) := ⟨e * n, 1 - e * c, by linear_combination (e : ℤ) * hc + hde⟩
  have h1 : jacobiSym (n ^ 2) d = 1 := jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have h2 : jacobiSym (-2) d = jacobiSym (n ^ 2) d :=
    jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨c, by linear_combination hc⟩)
  have h3 : jacobiSym (-2) d = -1 := by
    rw [jacobiSym.at_neg_two hodd, ZMod.χ₈'_nat_eq_if_mod_eight]
    have h20 : d % 2 ≠ 0 := by omega
    have h81 : ¬ (d % 8 = 1 ∨ d % 8 = 3) := by omega
    rw [if_neg h20, if_neg h81]
  rw [h2, h1] at h3
  norm_num at h3

/-- The cube case: `2 n^2 + 3` is never a cube. -/
theorem cube_ne (n k : ℕ) : k ^ 3 ≠ 2 * n ^ 2 + 3 := by
  intro h
  have hz : (k : ℤ) ^ 3 = 2 * (n : ℤ) ^ 2 + 3 := by exact_mod_cast h
  have hodd : k % 2 = 1 := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ho
    · exfalso
      subst hm
      have h8 : (m + m) ^ 3 = 2 * (4 * m ^ 3) := by ring
      omega
    · exact Nat.odd_iff.mp ho
  obtain ⟨i, hi⟩ : ∃ i, k = 8 * i + k % 8 := ⟨k / 8, by omega⟩
  have hr : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] at hi <;> subst hi <;> push_cast at hz
  · -- `k = 8 i + 1`: `k^2 + k + 1` is `3` mod `4` and divides `n^2 + 1`
    refine not_dvd_sq_add_one (n : ℤ) ((8 * i + 1) ^ 2 + (8 * i + 1) + 1) ?_ ⟨4 * (i : ℤ), ?_⟩
    · have h4 : (8 * i + 1) ^ 2 + (8 * i + 1) + 1 = 4 * (16 * i ^ 2 + 6 * i) + 3 := by ring
      omega
    · push_cast
      have h2 : 2 * ((n : ℤ) ^ 2 + 1)
          = 2 * (((8 * (i : ℤ) + 1) ^ 2 + (8 * (i : ℤ) + 1) + 1) * (4 * (i : ℤ))) := by
        linear_combination (-1 : ℤ) * hz
      exact mul_left_cancel₀ (by norm_num) h2
  · -- `k = 8 i + 3`: `k^2 - k + 1 = 64 i^2 + 40 i + 7` is `7` mod `8` and divides `n^2 + 2`
    refine not_dvd_sq_add_two (n : ℤ) (64 * i ^ 2 + 40 * i + 7) ?_ ⟨4 * (i : ℤ) + 2, ?_⟩
    · omega
    · push_cast
      have h2 : 2 * ((n : ℤ) ^ 2 + 2)
          = 2 * ((64 * (i : ℤ) ^ 2 + 40 * (i : ℤ) + 7) * (4 * (i : ℤ) + 2)) := by
        linear_combination (-1 : ℤ) * hz
      exact mul_left_cancel₀ (by norm_num) h2
  · -- `k = 8 i + 5`: `k^2 + k + 1` is `3` mod `4` and divides `n^2 + 1`
    refine not_dvd_sq_add_one (n : ℤ) ((8 * i + 5) ^ 2 + (8 * i + 5) + 1) ?_ ⟨4 * (i : ℤ) + 2, ?_⟩
    · have h4 : (8 * i + 5) ^ 2 + (8 * i + 5) + 1 = 4 * (16 * i ^ 2 + 22 * i + 7) + 3 := by ring
      omega
    · push_cast
      have h2 : 2 * ((n : ℤ) ^ 2 + 1)
          = 2 * (((8 * (i : ℤ) + 5) ^ 2 + (8 * (i : ℤ) + 5) + 1) * (4 * (i : ℤ) + 2)) := by
        linear_combination (-1 : ℤ) * hz
      exact mul_left_cancel₀ (by norm_num) h2
  · -- `k = 8 i + 7`: `(k - 1) / 2 = 4 i + 3` divides `n^2 + 1`
    refine not_dvd_sq_add_one (n : ℤ) (4 * i + 3) (by omega)
      ⟨(8 * (i : ℤ) + 7) ^ 2 + (8 * (i : ℤ) + 7) + 1, ?_⟩
    push_cast
    have h2 : 2 * ((n : ℤ) ^ 2 + 1)
        = 2 * ((4 * (i : ℤ) + 3) * ((8 * (i : ℤ) + 7) ^ 2 + (8 * (i : ℤ) + 7) + 1)) := by
      linear_combination (-1 : ℤ) * hz
    exact mul_left_cancel₀ (by norm_num) h2

end A093328

theorem OMA.solution : OMA.R_oeis_a093328_R1.H1 :=
  fun n k => A093328.cube_ne n k
