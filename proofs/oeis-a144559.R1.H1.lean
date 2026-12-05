import OMAReductions.R_oeis_a144559_R1
import Mathlib

-- Step oeis-a144559.R1.H1: hypothesis H1 of reduction oeis-a144559.R1
-- Credit: @prathameshnium. Finite check for 5 ≤ n ≤ 1004.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 997.

/-! Step oeis-a144559.R1.H1. -/

namespace OMA.Aoeis_a144559Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `33` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 33 2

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
  have hnd := noDiv_sound p 33 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [p, a, b] => (isPrimeB (p) && (decide (p ≠ 2) && (decide (Odd (Nat.fib a)) && (decide (0 < Nat.fib b) && decide (p + Nat.fib a + Nat.fib b = n)))))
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
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧
      p + Nat.fib a + Nat.fib b = n := by
  unfold core at h
  split at h
  next p a b =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    exact ⟨p, a, b, isPrimeB_sound _ a0, a1, a2, a3, a4⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 5, …, 1004`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[3, 1, 1], [3, 1, 3], [5, 1, 1], [5, 1, 3], [7, 1, 1], [7, 1, 3], [7, 1, 4], [3, 1, 6], [11, 1, 1], [11, 1, 3], [13, 1, 1], [13, 1, 3], [13, 1, 4], [13, 4, 3], [17, 1, 1], [17, 1, 3], [19, 1, 1], [19, 1, 3], [19, 1, 4], [19, 4, 3], [23, 1, 1], [23, 1, 3], [23, 1, 4], [19, 1, 6], [23, 1, 5]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 5 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[19, 4, 6], [29, 1, 1], [29, 1, 3], [31, 1, 1], [31, 1, 3], [31, 1, 4], [31, 4, 3], [31, 1, 5], [29, 1, 6], [37, 1, 1], [37, 1, 3], [37, 1, 4], [7, 1, 9], [41, 1, 1], [41, 1, 3], [43, 1, 1], [43, 1, 3], [43, 1, 4], [13, 1, 9], [47, 1, 1], [47, 1, 3], [47, 1, 4], [43, 1, 6], [47, 1, 5], [19, 1, 9]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 30 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[53, 1, 1], [53, 1, 3], [53, 1, 4], [23, 1, 9], [53, 1, 5], [23, 4, 9], [59, 1, 1], [59, 1, 3], [61, 1, 1], [61, 1, 3], [61, 1, 4], [31, 1, 9], [61, 1, 5], [59, 1, 6], [67, 1, 1], [67, 1, 3], [67, 1, 4], [37, 1, 9], [71, 1, 1], [71, 1, 3], [73, 1, 1], [73, 1, 3], [73, 1, 4], [43, 1, 9], [73, 1, 5]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 55 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[71, 1, 6], [79, 1, 1], [79, 1, 3], [79, 1, 4], [79, 4, 3], [83, 1, 1], [83, 1, 3], [83, 1, 4], [79, 1, 6], [83, 1, 5], [79, 4, 6], [89, 1, 1], [89, 1, 3], [89, 1, 4], [59, 1, 9], [89, 1, 5], [61, 1, 9], [83, 1, 7], [89, 1, 6], [97, 1, 1], [97, 1, 3], [97, 1, 4], [67, 1, 9], [101, 1, 1], [101, 1, 3]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 80 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[103, 1, 1], [103, 1, 3], [103, 1, 4], [73, 1, 9], [107, 1, 1], [107, 1, 3], [109, 1, 1], [109, 1, 3], [109, 1, 4], [79, 1, 9], [113, 1, 1], [113, 1, 3], [113, 1, 4], [109, 1, 6], [113, 1, 5], [109, 4, 6], [107, 1, 7], [113, 1, 6], [109, 1, 7], [89, 1, 9], [103, 1, 8], [89, 4, 9], [113, 1, 7], [89, 5, 9], [127, 1, 1]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 105 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[127, 1, 3], [127, 1, 4], [97, 1, 9], [131, 1, 1], [131, 1, 3], [131, 1, 4], [127, 1, 6], [131, 1, 5], [103, 1, 9], [137, 1, 1], [137, 1, 3], [139, 1, 1], [139, 1, 3], [139, 1, 4], [109, 1, 9], [139, 1, 5], [137, 1, 6], [139, 4, 5], [139, 1, 6], [127, 1, 8], [5, 1, 12], [149, 1, 1], [149, 1, 3], [151, 1, 1], [151, 1, 3]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 130 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[151, 1, 4], [11, 1, 12], [151, 1, 5], [149, 1, 6], [157, 1, 1], [157, 1, 3], [157, 1, 4], [127, 1, 9], [157, 1, 5], [19, 1, 12], [163, 1, 1], [163, 1, 3], [163, 1, 4], [23, 1, 12], [167, 1, 1], [167, 1, 3], [167, 1, 4], [163, 1, 6], [167, 1, 5], [139, 1, 9], [173, 1, 1], [173, 1, 3], [173, 1, 4], [173, 4, 3], [173, 1, 5]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 155 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[173, 5, 3], [179, 1, 1], [179, 1, 3], [181, 1, 1], [181, 1, 3], [181, 1, 4], [151, 1, 9], [181, 1, 5], [179, 1, 6], [167, 1, 8], [181, 1, 6], [101, 1, 11], [157, 1, 9], [191, 1, 1], [191, 1, 3], [193, 1, 1], [193, 1, 3], [193, 1, 4], [163, 1, 9], [197, 1, 1], [197, 1, 3], [199, 1, 1], [199, 1, 3], [199, 1, 4], [59, 1, 12]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 180 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[199, 1, 5], [197, 1, 6], [193, 1, 7], [199, 1, 6], [193, 4, 7], [199, 4, 6], [197, 1, 7], [67, 1, 12], [211, 1, 1], [211, 1, 3], [211, 1, 4], [181, 1, 9], [211, 1, 5], [73, 1, 12], [197, 1, 8], [211, 1, 6], [199, 1, 8], [211, 4, 6], [167, 1, 10], [79, 1, 12], [223, 1, 1], [223, 1, 3], [223, 1, 4], [193, 1, 9], [227, 1, 1]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 205 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[227, 1, 3], [229, 1, 1], [229, 1, 3], [229, 1, 4], [199, 1, 9], [233, 1, 1], [233, 1, 3], [233, 1, 4], [229, 1, 6], [233, 1, 5], [229, 4, 6], [239, 1, 1], [239, 1, 3], [241, 1, 1], [241, 1, 3], [241, 1, 4], [211, 1, 9], [241, 1, 5], [239, 1, 6], [227, 1, 8], [241, 1, 6], [229, 1, 8], [107, 1, 12], [251, 1, 1], [251, 1, 3]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 230 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[251, 1, 4], [251, 4, 3], [251, 1, 5], [223, 1, 9], [257, 1, 1], [257, 1, 3], [257, 1, 4], [227, 1, 9], [257, 1, 5], [229, 1, 9], [263, 1, 1], [263, 1, 3], [263, 1, 4], [233, 1, 9], [263, 1, 5], [233, 4, 9], [269, 1, 1], [269, 1, 3], [271, 1, 1], [271, 1, 3], [271, 1, 4], [241, 1, 9], [271, 1, 5], [269, 1, 6], [277, 1, 1]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 255 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[277, 1, 3], [277, 1, 4], [137, 1, 12], [281, 1, 1], [281, 1, 3], [283, 1, 1], [283, 1, 3], [283, 1, 4], [283, 4, 3], [283, 1, 5], [281, 1, 6], [277, 1, 7], [283, 1, 6], [271, 1, 8], [149, 1, 12], [293, 1, 1], [293, 1, 3], [293, 1, 4], [263, 1, 9], [293, 1, 5], [263, 4, 9], [211, 1, 11], [293, 1, 6], [281, 1, 8], [269, 1, 9]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 280 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[283, 1, 8], [271, 1, 9], [293, 1, 7], [163, 1, 12], [307, 1, 1], [307, 1, 3], [307, 1, 4], [277, 1, 9], [311, 1, 1], [311, 1, 3], [313, 1, 1], [313, 1, 3], [313, 1, 4], [283, 1, 9], [317, 1, 1], [317, 1, 3], [317, 1, 4], [313, 1, 6], [317, 1, 5], [179, 1, 12], [311, 1, 7], [317, 1, 6], [313, 1, 7], [293, 1, 9], [307, 1, 8]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 305 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[293, 4, 9], [317, 1, 7], [293, 5, 9], [331, 1, 1], [331, 1, 3], [331, 1, 4], [191, 1, 12], [331, 1, 5], [193, 1, 12], [337, 1, 1], [337, 1, 3], [337, 1, 4], [307, 1, 9], [337, 1, 5], [199, 1, 12], [331, 1, 7], [337, 1, 6], [257, 1, 11], [313, 1, 9], [347, 1, 1], [347, 1, 3], [349, 1, 1], [349, 1, 3], [349, 1, 4], [349, 4, 3]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 330 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[353, 1, 1], [353, 1, 3], [353, 1, 4], [349, 1, 6], [353, 1, 5], [349, 4, 6], [359, 1, 1], [359, 1, 3], [359, 1, 4], [359, 4, 3], [359, 1, 5], [331, 1, 9], [353, 1, 7], [359, 1, 6], [367, 1, 1], [367, 1, 3], [367, 1, 4], [337, 1, 9], [367, 1, 5], [229, 1, 12], [373, 1, 1], [373, 1, 3], [373, 1, 4], [233, 1, 12], [373, 1, 5]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 355 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[233, 4, 12], [379, 1, 1], [379, 1, 3], [379, 1, 4], [349, 1, 9], [383, 1, 1], [383, 1, 3], [383, 1, 4], [379, 1, 6], [383, 1, 5], [379, 4, 6], [389, 1, 1], [389, 1, 3], [389, 1, 4], [359, 1, 9], [389, 1, 5], [251, 1, 12], [383, 1, 7], [389, 1, 6], [397, 1, 1], [397, 1, 3], [397, 1, 4], [367, 1, 9], [401, 1, 1], [401, 1, 3]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 380 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[401, 1, 4], [397, 1, 6], [401, 1, 5], [373, 1, 9], [353, 1, 10], [401, 1, 6], [409, 1, 1], [409, 1, 3], [409, 1, 4], [379, 1, 9], [409, 1, 5], [271, 1, 12], [409, 4, 5], [409, 1, 6], [397, 1, 8], [409, 4, 6], [419, 1, 1], [419, 1, 3], [421, 1, 1], [421, 1, 3], [421, 1, 4], [281, 1, 12], [421, 1, 5], [419, 1, 6], [373, 1, 10]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 405 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[421, 1, 6], [409, 1, 8], [397, 1, 9], [431, 1, 1], [431, 1, 3], [433, 1, 1], [433, 1, 3], [433, 1, 4], [293, 1, 12], [433, 1, 5], [431, 1, 6], [439, 1, 1], [439, 1, 3], [439, 1, 4], [409, 1, 9], [443, 1, 1], [443, 1, 3], [443, 1, 4], [439, 1, 6], [443, 1, 5], [439, 4, 6], [449, 1, 1], [449, 1, 3], [449, 1, 4], [419, 1, 9]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 430 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[449, 1, 5], [421, 1, 9], [443, 1, 7], [449, 1, 6], [457, 1, 1], [457, 1, 3], [457, 1, 4], [317, 1, 12], [461, 1, 1], [461, 1, 3], [463, 1, 1], [463, 1, 3], [463, 1, 4], [433, 1, 9], [467, 1, 1], [467, 1, 3], [467, 1, 4], [463, 1, 6], [467, 1, 5], [439, 1, 9], [461, 1, 7], [467, 1, 6], [463, 1, 7], [443, 1, 9], [457, 1, 8]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 455 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[443, 4, 9], [479, 1, 1], [479, 1, 3], [479, 1, 4], [449, 1, 9], [479, 1, 5], [449, 4, 9], [431, 1, 10], [479, 1, 6], [487, 1, 1], [487, 1, 3], [487, 1, 4], [457, 1, 9], [491, 1, 1], [491, 1, 3], [491, 1, 4], [487, 1, 6], [491, 1, 5], [463, 1, 9], [443, 1, 10], [491, 1, 6], [499, 1, 1], [499, 1, 3], [499, 1, 4], [359, 1, 12]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 480 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[503, 1, 1], [503, 1, 3], [503, 1, 4], [499, 1, 6], [503, 1, 5], [499, 4, 6], [509, 1, 1], [509, 1, 3], [509, 1, 4], [479, 1, 9], [509, 1, 5], [479, 4, 9], [503, 1, 7], [509, 1, 6], [463, 1, 10], [509, 4, 6], [499, 1, 8], [487, 1, 9], [521, 1, 1], [521, 1, 3], [523, 1, 1], [523, 1, 3], [523, 1, 4], [383, 1, 12], [523, 1, 5]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 505 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[521, 1, 6], [509, 1, 8], [523, 1, 6], [443, 1, 11], [499, 1, 9], [521, 1, 7], [499, 4, 9], [523, 1, 7], [503, 1, 9], [449, 1, 11], [503, 4, 9], [307, 1, 13], [397, 1, 12], [541, 1, 1], [541, 1, 3], [541, 1, 4], [401, 1, 12], [541, 1, 5], [401, 4, 12], [547, 1, 1], [547, 1, 3], [547, 1, 4], [547, 4, 3], [547, 1, 5], [409, 1, 12]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 530 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[541, 1, 7], [547, 1, 6], [467, 1, 11], [523, 1, 9], [557, 1, 1], [557, 1, 3], [557, 1, 4], [557, 4, 3], [557, 1, 5], [419, 1, 12], [563, 1, 1], [563, 1, 3], [563, 1, 4], [563, 4, 3], [563, 1, 5], [563, 5, 3], [569, 1, 1], [569, 1, 3], [571, 1, 1], [571, 1, 3], [571, 1, 4], [541, 1, 9], [571, 1, 5], [569, 1, 6], [577, 1, 1]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 555 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[577, 1, 3], [577, 1, 4], [547, 1, 9], [577, 1, 5], [439, 1, 12], [571, 1, 7], [577, 1, 6], [353, 1, 13], [443, 1, 12], [587, 1, 1], [587, 1, 3], [587, 1, 4], [557, 1, 9], [587, 1, 5], [449, 1, 12], [593, 1, 1], [593, 1, 3], [593, 1, 4], [563, 1, 9], [593, 1, 5], [563, 4, 9], [599, 1, 1], [599, 1, 3], [601, 1, 1], [601, 1, 3]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 580 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[601, 1, 4], [571, 1, 9], [601, 1, 5], [599, 1, 6], [607, 1, 1], [607, 1, 3], [607, 1, 4], [577, 1, 9], [607, 1, 5], [3, 1, 15], [613, 1, 1], [613, 1, 3], [613, 1, 4], [7, 1, 15], [617, 1, 1], [617, 1, 3], [619, 1, 1], [619, 1, 3], [619, 1, 4], [479, 1, 12], [619, 1, 5], [617, 1, 6], [613, 1, 7], [619, 1, 6], [607, 1, 8]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 605 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[19, 1, 15], [617, 1, 7], [487, 1, 12], [631, 1, 1], [631, 1, 3], [631, 1, 4], [601, 1, 9], [631, 1, 5], [601, 4, 9], [617, 1, 8], [631, 1, 6], [619, 1, 8], [607, 1, 9], [641, 1, 1], [641, 1, 3], [643, 1, 1], [643, 1, 3], [643, 1, 4], [613, 1, 9], [647, 1, 1], [647, 1, 3], [647, 1, 4], [643, 1, 6], [647, 1, 5], [619, 1, 9]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 630 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[653, 1, 1], [653, 1, 3], [653, 1, 4], [47, 1, 15], [653, 1, 5], [47, 4, 15], [659, 1, 1], [659, 1, 3], [661, 1, 1], [661, 1, 3], [661, 1, 4], [631, 1, 9], [661, 1, 5], [659, 1, 6], [647, 1, 8], [661, 1, 6], [293, 1, 14], [61, 1, 15], [659, 1, 7], [61, 4, 15], [673, 1, 1], [673, 1, 3], [673, 1, 4], [643, 1, 9], [677, 1, 1]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 655 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[677, 1, 3], [677, 1, 4], [673, 1, 6], [677, 1, 5], [73, 1, 15], [683, 1, 1], [683, 1, 3], [683, 1, 4], [653, 1, 9], [683, 1, 5], [79, 1, 15], [677, 1, 7], [683, 1, 6], [691, 1, 1], [691, 1, 3], [691, 1, 4], [661, 1, 9], [691, 1, 5], [661, 4, 9], [677, 1, 8], [691, 1, 6], [467, 1, 13], [557, 1, 12], [701, 1, 1], [701, 1, 3]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 680 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[701, 1, 4], [701, 4, 3], [701, 1, 5], [673, 1, 9], [653, 1, 10], [701, 1, 6], [709, 1, 1], [709, 1, 3], [709, 1, 4], [569, 1, 12], [709, 1, 5], [571, 1, 12], [661, 1, 10], [709, 1, 6], [661, 4, 10], [109, 1, 15], [719, 1, 1], [719, 1, 3], [719, 1, 4], [113, 1, 15], [719, 1, 5], [691, 1, 9], [349, 1, 14], [719, 1, 6], [727, 1, 1]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 705 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[727, 1, 3], [727, 1, 4], [587, 1, 12], [727, 1, 5], [587, 4, 12], [733, 1, 1], [733, 1, 3], [733, 1, 4], [593, 1, 12], [733, 1, 5], [593, 4, 12], [739, 1, 1], [739, 1, 3], [739, 1, 4], [709, 1, 9], [743, 1, 1], [743, 1, 3], [743, 1, 4], [739, 1, 6], [743, 1, 5], [139, 1, 15], [661, 1, 11], [743, 1, 6], [751, 1, 1], [751, 1, 3]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 730 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[751, 1, 4], [751, 4, 3], [751, 1, 5], [613, 1, 12], [757, 1, 1], [757, 1, 3], [757, 1, 4], [727, 1, 9], [761, 1, 1], [761, 1, 3], [761, 1, 4], [757, 1, 6], [761, 1, 5], [733, 1, 9], [761, 4, 5], [761, 1, 6], [769, 1, 1], [769, 1, 3], [769, 1, 4], [739, 1, 9], [773, 1, 1], [773, 1, 3], [773, 1, 4], [769, 1, 6], [773, 1, 5]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 755 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[769, 4, 6], [691, 1, 11], [773, 1, 6], [769, 1, 7], [173, 1, 15], [769, 4, 7], [751, 1, 9], [773, 1, 7], [643, 1, 12], [787, 1, 1], [787, 1, 3], [787, 1, 4], [757, 1, 9], [787, 1, 5], [757, 4, 9], [773, 1, 8], [787, 1, 6], [563, 1, 13], [653, 1, 12], [797, 1, 1], [797, 1, 3], [797, 1, 4], [191, 1, 15], [797, 1, 5], [769, 1, 9]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 780 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[571, 1, 13], [797, 1, 6], [751, 1, 10], [773, 1, 9], [787, 1, 8], [199, 1, 15], [809, 1, 1], [809, 1, 3], [811, 1, 1], [811, 1, 3], [811, 1, 4], [811, 4, 3], [811, 1, 5], [809, 1, 6], [797, 1, 8], [811, 1, 6], [587, 1, 13], [787, 1, 9], [821, 1, 1], [821, 1, 3], [823, 1, 1], [823, 1, 3], [823, 1, 4], [683, 1, 12], [827, 1, 1]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 805 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[827, 1, 3], [829, 1, 1], [829, 1, 3], [829, 1, 4], [223, 1, 15], [829, 1, 5], [827, 1, 6], [823, 1, 7], [829, 1, 6], [461, 1, 14], [229, 1, 15], [839, 1, 1], [839, 1, 3], [839, 1, 4], [809, 1, 9], [839, 1, 5], [811, 1, 9], [757, 1, 11], [839, 1, 6], [827, 1, 8], [239, 1, 15], [829, 1, 8], [241, 1, 15], [839, 1, 7], [709, 1, 12]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 830 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[853, 1, 1], [853, 1, 3], [853, 1, 4], [823, 1, 9], [857, 1, 1], [857, 1, 3], [859, 1, 1], [859, 1, 3], [859, 1, 4], [829, 1, 9], [863, 1, 1], [863, 1, 3], [863, 1, 4], [859, 1, 6], [863, 1, 5], [859, 4, 6], [857, 1, 7], [863, 1, 6], [859, 1, 7], [839, 1, 9], [853, 1, 8], [839, 4, 9], [863, 1, 7], [733, 1, 12], [877, 1, 1]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 855 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[877, 1, 3], [877, 1, 4], [271, 1, 15], [881, 1, 1], [881, 1, 3], [883, 1, 1], [883, 1, 3], [883, 1, 4], [853, 1, 9], [887, 1, 1], [887, 1, 3], [887, 1, 4], [883, 1, 6], [887, 1, 5], [859, 1, 9], [881, 1, 7], [887, 1, 6], [883, 1, 7], [863, 1, 9], [877, 1, 8], [863, 4, 9], [887, 1, 7], [757, 1, 12], [881, 1, 8], [293, 1, 15]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 880 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[883, 1, 8], [761, 1, 12], [673, 1, 13], [761, 4, 12], [907, 1, 1], [907, 1, 3], [907, 1, 4], [877, 1, 9], [911, 1, 1], [911, 1, 3], [911, 1, 4], [907, 1, 6], [911, 1, 5], [883, 1, 9], [863, 1, 10], [911, 1, 6], [919, 1, 1], [919, 1, 3], [919, 1, 4], [313, 1, 15], [919, 1, 5], [313, 4, 15], [919, 4, 5], [919, 1, 6], [907, 1, 8]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 905 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[919, 4, 6], [929, 1, 1], [929, 1, 3], [929, 1, 4], [929, 4, 3], [929, 1, 5], [929, 5, 3], [881, 1, 10], [929, 1, 6], [937, 1, 1], [937, 1, 3], [937, 1, 4], [907, 1, 9], [941, 1, 1], [941, 1, 3], [941, 1, 4], [937, 1, 6], [941, 1, 5], [337, 1, 15], [947, 1, 1], [947, 1, 3], [947, 1, 4], [947, 4, 3], [947, 1, 5], [919, 1, 9]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 930 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[953, 1, 1], [953, 1, 3], [953, 1, 4], [347, 1, 15], [953, 1, 5], [349, 1, 15], [947, 1, 7], [953, 1, 6], [941, 1, 8], [929, 1, 9], [587, 1, 14], [821, 1, 12], [953, 1, 7], [823, 1, 12], [967, 1, 1], [967, 1, 3], [967, 1, 4], [937, 1, 9], [971, 1, 1], [971, 1, 3], [971, 1, 4], [967, 1, 6], [971, 1, 5], [367, 1, 15], [977, 1, 1]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 955 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[977, 1, 3], [977, 1, 4], [947, 1, 9], [977, 1, 5], [839, 1, 12], [983, 1, 1], [983, 1, 3], [983, 1, 4], [953, 1, 9], [983, 1, 5], [379, 1, 15], [977, 1, 7], [983, 1, 6], [991, 1, 1], [991, 1, 3], [991, 1, 4], [991, 4, 3], [991, 1, 5], [853, 1, 12], [997, 1, 1], [997, 1, 3], [997, 1, 4], [967, 1, 9], [997, 1, 5], [859, 1, 12]]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 980 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `5 ≤ n ≤ 1004` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 5 ≤ n) (h2 : n ≤ 1004) : ∃ x, good n x = true := by
  by_cases c0 : n < 30
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 55
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 80
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 105
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 130
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 155
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 180
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 205
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 230
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 255
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 280
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 305
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 330
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 355
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 380
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 405
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 430
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 455
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 480
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 505
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 530
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 555
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 580
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 605
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 630
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 655
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 680
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 705
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 730
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 755
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 780
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 805
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 830
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 855
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 880
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 905
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 930
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 955
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 980
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.Aoeis_a144559Tab

open OMA.Aoeis_a144559Tab in
theorem OMA.solution : OMA.R_oeis_a144559_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
