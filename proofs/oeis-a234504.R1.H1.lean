import OMAReductions.R_oeis_a234504_R1
import Mathlib

-- Step oeis-a234504.R1.H1: hypothesis H1 of reduction oeis-a234504.R1
-- Credit: @prathameshnium. Finite check for 11 ≤ n ≤ 140.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 4294967291.

/-! Step oeis-a234504.R1.H1. -/

namespace OMA.Aoeis_a234504Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `65537` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 65537 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 65537 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [k, m, e] => (decide (0 < k) && (decide (0 < m) && (decide (k + m = n) && (decide (4 * Nat.totient k + Nat.totient m = 4 * e) && isPrimeB (2 ^ e - 5)))))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := core n w

/-- `checkList n l`: entry `i` of `l` is a witness that `good (n + i) _` holds. -/
def checkList : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List (List ℕ)) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

theorem core_sound (n : ℕ) (w : List ℕ) (h : core n w = true) :
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      4 * Nat.totient k + Nat.totient m = 4 * e ∧ (2 ^ e - 5).Prime := by
  unfold core at h
  split at h
  next k m e =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    exact ⟨k, m, e, a0, a1, a2, a3, isPrimeB_sound _ a4⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 11, …, 140`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[3, 8, 3], [4, 8, 3], [3, 10, 3], [1, 13, 4], [2, 13, 4], [1, 15, 3], [1, 16, 3], [2, 16, 3], [3, 16, 4], [3, 17, 6], [1, 20, 3], [1, 21, 4], [2, 21, 4], [4, 20, 4], [1, 24, 3], [1, 25, 6], [1, 26, 4], [2, 26, 4], [1, 28, 4], [1, 29, 8], [1, 30, 3], [2, 30, 3], [3, 30, 4], [1, 33, 6], [2, 33, 6]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 11 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[4, 32, 6], [1, 36, 4], [1, 37, 10], [2, 37, 10], [5, 35, 10], [6, 35, 8], [3, 39, 8], [1, 42, 4], [2, 42, 4], [1, 44, 6], [2, 44, 6], [6, 41, 12], [3, 45, 8], [4, 45, 8], [5, 45, 10], [1, 50, 6], [2, 50, 6], [5, 48, 8], [3, 51, 10], [3, 52, 8], [4, 52, 8], [5, 52, 10], [1, 57, 10], [1, 58, 8], [2, 58, 8]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 36 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[5, 56, 10], [6, 56, 8], [3, 60, 6], [1, 63, 10], [2, 63, 10], [6, 60, 6], [1, 66, 6], [2, 66, 6], [5, 64, 12], [1, 69, 12], [2, 69, 12], [4, 68, 10], [3, 70, 8], [4, 70, 8], [1, 74, 10], [2, 74, 10], [1, 76, 10], [2, 76, 10], [4, 75, 12], [8, 72, 10], [3, 78, 8], [4, 78, 8], [3, 80, 10], [4, 80, 10], [3, 82, 12]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 61 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[4, 82, 12], [3, 84, 8], [3, 85, 18], [4, 85, 18], [5, 85, 20], [3, 88, 12], [4, 88, 12], [1, 92, 12], [2, 92, 12], [4, 91, 20], [6, 90, 8], [6, 91, 20], [3, 95, 20], [3, 96, 10], [3, 97, 26], [4, 97, 26], [1, 101, 26], [2, 101, 26], [4, 100, 12], [3, 102, 10], [4, 102, 10], [5, 102, 12], [6, 102, 10], [1, 108, 10], [2, 108, 10]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 86 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[7, 104, 18], [7, 105, 18], [3, 110, 12], [3, 111, 20], [1, 114, 10], [2, 114, 10], [6, 111, 20], [5, 113, 32], [7, 112, 18], [3, 117, 20], [4, 117, 20], [3, 119, 26], [3, 120, 10], [4, 120, 10], [5, 120, 12], [1, 125, 26], [1, 126, 10], [2, 126, 10], [13, 116, 26], [7, 123, 26], [3, 128, 18], [4, 128, 18], [5, 128, 20], [6, 128, 18], [3, 132, 12]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 111 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[4, 132, 12], [7, 130, 18], [3, 135, 20], [1, 138, 12], [2, 138, 12]]
theorem len5 : w5.length = 5 := rfl
theorem ok5 : checkList 136 w5 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `11 ≤ n ≤ 140` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 11 ≤ n) (h2 : n ≤ 140) : ∃ x, good n x = true := by
  by_cases c0 : n < 36
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 61
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 86
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 111
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 136
  · exact chunk ok4 len4 (by omega) (by omega)
  exact chunk ok5 len5 (by omega) (by omega)

end OMA.Aoeis_a234504Tab

open OMA.Aoeis_a234504Tab in
theorem OMA.solution : OMA.R_oeis_a234504_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
