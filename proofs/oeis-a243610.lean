import OMAStatements.S_oeis_a243610
import Mathlib

/-!
Disproof of Kimberling's conjecture on OEIS A243610: row 43 contains no Fibonacci number and no
negative of one. This is the counterexample of D. Cox and K. McLellan, Fibonacci Quart. 55
(2017), 105-113 (linked from the entry), whose generations `G_i` agree with the rows for `i ≥ 3`.

Membership in a row is decided by descent: `2x` is even and `1 - 2x` is odd, so for `n ≥ 5`,
`z ∈ row n` iff `z` is even and `z/2 ∈ row (n-1)`, or `z` is odd and `(1-z)/2 ∈ row (n-2)`.
This gives a fast Boolean test `memB`. Elements of row `n` satisfy `|z| ≤ 2^n`, and
`F(64) > 2^43`, so only `F(0), ..., F(63)` and their negatives need testing in row 43.
-/

namespace OMA.A243610Proof

open OMA.S_oeis_a243610

/-- Boolean membership test for `row n`, by descent. -/
def memB : ℕ → ℤ → Bool
  | 0, _ => false
  | 1, z => z = 1
  | 2, z => z = 0 || z = 2
  | 3, z => z = -1 || z = 4
  | 4, z => z = -3 || z = -2 || z = 8
  | n + 5, z => if z % 2 = 0 then memB (n + 4) (z / 2) else memB (n + 3) ((1 - z) / 2)

theorem mem_row_succ (n : ℕ) (z : ℤ) :
    z ∈ row (n + 5) ↔
      (z % 2 = 0 ∧ z / 2 ∈ row (n + 4)) ∨ (z % 2 ≠ 0 ∧ (1 - z) / 2 ∈ row (n + 3)) := by
  simp only [row, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · left
      refine ⟨by omega, ?_⟩
      rwa [show 2 * x / 2 = x by omega]
    · right
      refine ⟨by omega, ?_⟩
      rwa [show (1 - (1 - 2 * x)) / 2 = x by omega]
  · rintro (⟨h, hx⟩ | ⟨h, hx⟩)
    · exact Or.inl ⟨z / 2, hx, by omega⟩
    · exact Or.inr ⟨(1 - z) / 2, hx, by omega⟩

theorem mem_iff : ∀ n (z : ℤ), z ∈ row n ↔ memB n z = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z
    match n, ih with
    | 0, _ => simp [row, memB]
    | 1, _ => simp [row, memB]
    | 2, _ => simp [row, memB]
    | 3, _ => simp [row, memB]
    | 4, _ => simp [row, memB]; tauto
    | n + 5, ih =>
      rw [mem_row_succ, ih (n + 4) (by omega), ih (n + 3) (by omega)]
      simp only [memB]
      split_ifs with h <;> simp [h]

theorem bound : ∀ n (z : ℤ), z ∈ row n → -2 ^ n ≤ z ∧ z ≤ 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz
    match n, ih, hz with
    | 0, _, hz => simp [row] at hz
    | 1, _, hz => simp [row] at hz; subst hz; norm_num
    | 2, _, hz => simp [row] at hz; rcases hz with rfl | rfl <;> norm_num
    | 3, _, hz => simp [row] at hz; rcases hz with rfl | rfl <;> norm_num
    | 4, _, hz => simp [row] at hz; rcases hz with rfl | rfl | rfl <;> norm_num
    | n + 5, ih, hz =>
      simp only [row, Finset.mem_union, Finset.mem_image] at hz
      have e4 : (2 : ℤ) ^ (n + 5) = 2 * 2 ^ (n + 4) := by ring
      have e3 : (2 : ℤ) ^ (n + 4) = 2 * 2 ^ (n + 3) := by ring
      have hp : (1 : ℤ) ≤ 2 ^ (n + 3) := one_le_pow₀ (by norm_num)
      rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have := ih (n + 4) (by omega) x hx
        constructor <;> nlinarith
      · have := ih (n + 3) (by omega) x hx
        constructor <;> nlinarith

theorem check : ∀ k < 64, memB 43 (Nat.fib k : ℤ) = false ∧ memB 43 (-(Nat.fib k : ℤ)) = false := by
  decide +kernel

theorem fib_64 : Nat.fib 64 = 10610209857723 := by decide +kernel

end OMA.A243610Proof

open OMA.S_oeis_a243610 OMA.A243610Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243610.main) := by
  intro h
  -- `row 43` is kept behind a variable `n = 43` so that it is never unfolded during elaboration
  have key : ∀ n, n = 43 → ¬ ∃ k, (Nat.fib k : ℤ) ∈ row n ∨ -(Nat.fib k : ℤ) ∈ row n := by
    rintro n hn ⟨k, hk⟩
    rcases Nat.lt_or_ge k 64 with hlt | hge
    · obtain ⟨c1, c2⟩ := check k hlt
      rw [mem_iff, mem_iff, hn, c1, c2] at hk
      simp at hk
    · have hf : ((Nat.fib 64 : ℕ) : ℤ) ≤ (Nat.fib k : ℤ) := by exact_mod_cast Nat.fib_mono hge
      rw [fib_64] at hf
      have h43 : (2 : ℤ) ^ n = 8796093022208 := by rw [hn]; norm_num
      rcases hk with hk | hk
      · have b := bound n _ hk
        rw [h43] at b
        omega
      · have b := bound n _ hk
        rw [h43] at b
        omega
  exact key 43 rfl (h 43 (by norm_num))
