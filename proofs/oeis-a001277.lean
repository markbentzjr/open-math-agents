import OMAStatements.S_oeis_a001277
import Mathlib

/-!
Proof for OEIS A001277. The recursion `avoid` has the inclusion-exclusion closed form
sum_i (-1)^i C(b,i) (r-i)!, so `avoid r r` is the derangement number D(r) and
`avoid (r+1) r` is D(r+1) + D(r). Hence a(n+1) - a(n) = n (D(n) + D(n-1)) = D(n+1) for n >= 1,
and fixedBlock grows by (n+1) D(n). Both claims follow from the derangement recurrences.
-/

namespace OMA.Helpers

open OMA.S_oeis_a001277

/-- Inclusion-exclusion closed form of `avoid`. -/
def a001277F (r b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (b + 1), (-1 : ℤ) ^ i * (b.choose i : ℤ) * ((r - i).factorial : ℤ)

theorem a001277F_succ (r b : ℕ) :
    a001277F r (b + 1) = a001277F r b - a001277F (r - 1) b := by
  unfold a001277F
  rw [Finset.sum_range_succ' _ (b + 1)]
  have h1 : ∀ i ∈ Finset.range (b + 1),
      (-1 : ℤ) ^ (i + 1) * ((b + 1).choose (i + 1) : ℤ) * ((r - (i + 1)).factorial : ℤ)
      = -((-1 : ℤ) ^ i * (b.choose i : ℤ) * ((r - 1 - i).factorial : ℤ)) +
        (-1 : ℤ) ^ (i + 1) * (b.choose (i + 1) : ℤ) * ((r - (i + 1)).factorial : ℤ) := by
    intro i _
    rw [Nat.choose_succ_succ, show r - (i + 1) = r - 1 - i by omega]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h2 : ∑ i ∈ Finset.range (b + 1),
      (-1 : ℤ) ^ (i + 1) * (b.choose (i + 1) : ℤ) * ((r - (i + 1)).factorial : ℤ) +
        (-1 : ℤ) ^ 0 * (b.choose 0 : ℤ) * ((r - 0).factorial : ℤ)
      = ∑ i ∈ Finset.range (b + 1), (-1 : ℤ) ^ i * (b.choose i : ℤ) * ((r - i).factorial : ℤ) := by
    rw [← Finset.sum_range_succ' (fun i => (-1 : ℤ) ^ i * (b.choose i : ℤ) *
      ((r - i).factorial : ℤ)) (b + 1)]
    rw [Finset.sum_range_succ, Nat.choose_succ_self]
    simp
  simp only [Nat.choose_zero_right] at h2 ⊢
  linarith

theorem a001277_avoid_eq (b : ℕ) : ∀ r, avoid r b = a001277F r b := by
  induction b with
  | zero => intro r; simp [avoid, a001277F]
  | succ b ih =>
    intro r
    rw [a001277F_succ, ← ih, ← ih]
    rfl

theorem a001277_diag (r : ℕ) : avoid r r = (numDerangements r : ℤ) := by
  rw [a001277_avoid_eq, numDerangements_sum, a001277F]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have e : r.choose k * (r - k).factorial = (k + 1).ascFactorial (r - k) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hk'
    have h2 := Nat.factorial_mul_ascFactorial k (r - k)
    rw [Nat.add_sub_cancel' hk'] at h2
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
    rw [h2, ← h1]
    ring
  rw [mul_assoc, ← Nat.cast_mul, e]

theorem a001277_offdiag (r : ℕ) :
    avoid (r + 1) r = (numDerangements (r + 1) : ℤ) + numDerangements r := by
  have h : avoid (r + 1) (r + 1) = avoid (r + 1) r - avoid r r := rfl
  rw [a001277_diag, a001277_diag] at h
  linarith

/-- The inner block of `a`. -/
def a001277G (m : ℕ) : ℤ := ∑ _start ∈ Finset.range m, avoid m (m - 1)

theorem a001277G_zero : a001277G 0 = 0 := rfl

theorem a001277G_succ (r : ℕ) : a001277G (r + 1) = (numDerangements (r + 2) : ℤ) := by
  unfold a001277G
  rw [Finset.sum_const, Finset.card_range, show r + 1 - 1 = r by omega, a001277_offdiag,
    numDerangements_add_two]
  push_cast
  ring

theorem a001277_a_eq (n : ℕ) : a n = ∑ j ∈ Finset.Ico 1 n, a001277G j := by
  unfold a
  have := Finset.sum_Ico_reflect a001277G 1 (m := n) (n := n) (by omega)
  rw [show n + 1 - n = 1 by omega, show n + 1 - 1 = n by omega] at this
  rw [← this]
  rfl

theorem a001277_a_succ (n : ℕ) : a (n + 1) = a n + a001277G n := by
  rw [a001277_a_eq, a001277_a_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a001277G_zero]
  · exact Finset.sum_Ico_succ_top hn _

theorem a001277_fb_succ (n : ℕ) :
    fixedBlock (n + 1) = fixedBlock n + ((n : ℤ) + 1) * numDerangements n := by
  unfold fixedBlock
  rw [Finset.sum_range_succ, Finset.sum_const, Finset.card_range, a001277_diag]
  push_cast
  ring

theorem a001277_diff (n : ℕ) : a n - fixedBlock n = if Even n then 0 else -1 := by
  induction n with
  | zero => simp [a, fixedBlock]
  | succ n ih =>
    rw [a001277_a_succ, a001277_fb_succ]
    rcases n with _ | r
    · simp [a, fixedBlock, a001277G_zero]
    · rw [a001277G_succ]
      have hD := numDerangements_succ (r + 1)
      push_cast at hD ⊢
      rcases Nat.even_or_odd (r + 1) with he | ho
      · have h2 : ¬ Even (r + 1 + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
        rw [if_pos he] at ih
        rw [if_neg h2]
        rw [Even.neg_one_pow he] at hD
        linarith
      · have h2 : Even (r + 1 + 1) := by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr ho
        rw [if_neg (Nat.not_even_iff_odd.mpr ho)] at ih
        rw [if_pos h2]
        rw [Odd.neg_one_pow ho] at hD
        linarith

end OMA.Helpers

open OMA.S_oeis_a001277 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a001277.main := by
  refine ⟨fun n _ => ?_, fun n hn => ?_⟩
  · have h := a001277_diff n
    split_ifs with he
    · rw [if_pos he] at h; linarith
    · rw [if_neg he] at h; linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 3 = k + 2 by omega]
    have e5 := a001277_a_succ (k + 4)
    have e4 := a001277_a_succ (k + 3)
    have e3 := a001277_a_succ (k + 2)
    rw [show k + 4 = (k + 3) + 1 by rfl, a001277G_succ] at e5
    rw [show k + 3 = (k + 2) + 1 by rfl, a001277G_succ] at e4
    rw [show k + 2 = (k + 1) + 1 by rfl, a001277G_succ] at e3
    have hD := numDerangements_add_two (k + 3)
    have hD' : (numDerangements (k + 3 + 2) : ℤ) =
        ((k : ℤ) + 4) * (numDerangements (k + 3) + numDerangements (k + 3 + 1)) := by
      rw [hD]; push_cast; ring
    push_cast
    simp only [show k + 3 + 1 + 1 = k + 3 + 2 by rfl] at e5
    linear_combination e5 - ((k : ℤ) + 4) * e4 - ((k : ℤ) + 4) * e3 + hD'
-- Re-run after the statement or reduction merged upstream.
