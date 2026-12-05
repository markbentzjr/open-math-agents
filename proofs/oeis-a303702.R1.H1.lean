import OMAReductions.R_oeis_a303702_R1
import Mathlib

-- Step oeis-a303702.R1.H1: hypothesis H1 of reduction oeis-a303702.R1
-- Credit: @prathameshnium. Finite check for 2 ≤ n ≤ 1001.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 1999.

/-! Step oeis-a303702.R1.H1. -/

namespace OMA.Aoeis_a303702Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `46` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 46 2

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
  have hnd := noDiv_sound p 46 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [p, k, m] => (isPrimeB (p) && decide (p + 2 ^ k + 3 ^ m = 2 * n))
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  unfold core at h
  split at h
  next p k m =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1⟩ := h
    exact ⟨p, k, m, isPrimeB_sound _ a0, a1⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 2, …, 1001`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[2, 0, 0], [2, 0, 1], [5, 1, 0], [7, 1, 0], [2, 0, 2], [11, 1, 0], [13, 1, 0], [13, 1, 1], [17, 1, 0], [19, 1, 0], [19, 1, 1], [23, 1, 0], [23, 1, 1], [2, 0, 3], [29, 1, 0], [31, 1, 0], [31, 1, 1], [31, 2, 1], [37, 1, 0], [37, 1, 1], [41, 1, 0], [43, 1, 0], [43, 1, 1], [47, 1, 0], [47, 1, 1]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 2 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[43, 1, 2], [53, 1, 0], [53, 1, 1], [31, 1, 3], [59, 1, 0], [61, 1, 0], [61, 1, 1], [61, 2, 1], [67, 1, 0], [67, 1, 1], [71, 1, 0], [73, 1, 0], [73, 1, 1], [73, 2, 1], [79, 1, 0], [2, 0, 4], [83, 1, 0], [83, 1, 1], [79, 1, 2], [89, 1, 0], [89, 1, 1], [67, 1, 3], [67, 2, 3], [97, 1, 0], [97, 1, 1]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 27 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[101, 1, 0], [103, 1, 0], [103, 1, 1], [107, 1, 0], [109, 1, 0], [109, 1, 1], [113, 1, 0], [113, 1, 1], [109, 1, 2], [109, 2, 2], [113, 1, 2], [97, 1, 3], [97, 2, 3], [127, 1, 0], [127, 1, 1], [131, 1, 0], [131, 1, 1], [127, 1, 2], [137, 1, 0], [139, 1, 0], [139, 1, 1], [139, 2, 1], [137, 1, 2], [139, 1, 2], [149, 1, 0]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 52 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[151, 1, 0], [151, 1, 1], [151, 2, 1], [157, 1, 0], [157, 1, 1], [157, 2, 1], [163, 1, 0], [163, 1, 1], [167, 1, 0], [167, 1, 1], [163, 1, 2], [173, 1, 0], [173, 1, 1], [151, 1, 3], [179, 1, 0], [181, 1, 0], [181, 1, 1], [181, 2, 1], [179, 1, 2], [181, 1, 2], [191, 1, 0], [193, 1, 0], [193, 1, 1], [197, 1, 0], [199, 1, 0]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 77 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[199, 1, 1], [199, 2, 1], [197, 1, 2], [199, 1, 2], [199, 2, 2], [211, 1, 0], [211, 1, 1], [211, 2, 1], [191, 1, 3], [211, 1, 2], [211, 2, 2], [223, 1, 0], [223, 1, 1], [227, 1, 0], [229, 1, 0], [229, 1, 1], [233, 1, 0], [233, 1, 1], [229, 1, 2], [239, 1, 0], [241, 1, 0], [2, 0, 5], [3, 1, 5], [239, 1, 2], [241, 1, 2]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 102 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[251, 1, 0], [251, 1, 1], [229, 1, 3], [257, 1, 0], [257, 1, 1], [181, 1, 4], [263, 1, 0], [263, 1, 1], [241, 1, 3], [269, 1, 0], [271, 1, 0], [271, 1, 1], [271, 2, 1], [277, 1, 0], [277, 1, 1], [281, 1, 0], [283, 1, 0], [283, 1, 1], [283, 2, 1], [281, 1, 2], [283, 1, 2], [293, 1, 0], [293, 1, 1], [271, 1, 3], [271, 2, 3]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 127 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[293, 1, 2], [277, 1, 3], [277, 2, 3], [307, 1, 0], [307, 1, 1], [311, 1, 0], [313, 1, 0], [313, 1, 1], [317, 1, 0], [317, 1, 1], [313, 1, 2], [313, 2, 2], [317, 1, 2], [317, 2, 2], [313, 4, 1], [331, 1, 0], [331, 1, 1], [331, 2, 1], [337, 1, 0], [337, 1, 1], [337, 2, 1], [317, 1, 3], [337, 1, 2], [347, 1, 0], [349, 1, 0]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 152 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[349, 1, 1], [353, 1, 0], [353, 1, 1], [349, 1, 2], [359, 1, 0], [359, 1, 1], [337, 1, 3], [337, 2, 3], [367, 1, 0], [367, 1, 1], [367, 2, 1], [373, 1, 0], [373, 1, 1], [373, 2, 1], [379, 1, 0], [379, 1, 1], [383, 1, 0], [383, 1, 1], [379, 1, 2], [389, 1, 0], [389, 1, 1], [367, 1, 3], [367, 2, 3], [397, 1, 0], [397, 1, 1]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 177 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[401, 1, 0], [401, 1, 1], [397, 1, 2], [397, 2, 2], [409, 1, 0], [409, 1, 1], [409, 2, 1], [389, 1, 3], [409, 1, 2], [419, 1, 0], [421, 1, 0], [421, 1, 1], [421, 2, 1], [419, 1, 2], [421, 1, 2], [431, 1, 0], [433, 1, 0], [433, 1, 1], [433, 2, 1], [439, 1, 0], [439, 1, 1], [443, 1, 0], [443, 1, 1], [439, 1, 2], [449, 1, 0]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 202 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[449, 1, 1], [373, 1, 4], [373, 2, 4], [457, 1, 0], [457, 1, 1], [461, 1, 0], [463, 1, 0], [463, 1, 1], [467, 1, 0], [467, 1, 1], [463, 1, 2], [463, 2, 2], [467, 1, 2], [397, 1, 4], [479, 1, 0], [479, 1, 1], [457, 1, 3], [457, 2, 3], [487, 1, 0], [487, 1, 1], [491, 1, 0], [491, 1, 1], [487, 1, 2], [487, 2, 2], [499, 1, 0]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 227 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[499, 1, 1], [503, 1, 0], [503, 1, 1], [499, 1, 2], [509, 1, 0], [509, 1, 1], [487, 1, 3], [487, 2, 3], [509, 1, 2], [439, 1, 4], [521, 1, 0], [523, 1, 0], [523, 1, 1], [523, 2, 1], [521, 1, 2], [523, 1, 2], [523, 2, 2], [509, 1, 3], [457, 1, 4], [457, 2, 4], [541, 1, 0], [541, 1, 1], [541, 2, 1], [547, 1, 0], [547, 1, 1]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 252 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[547, 2, 1], [311, 1, 5], [547, 1, 2], [557, 1, 0], [557, 1, 1], [557, 2, 1], [563, 1, 0], [563, 1, 1], [541, 1, 3], [569, 1, 0], [571, 1, 0], [571, 1, 1], [571, 2, 1], [577, 1, 0], [577, 1, 1], [577, 2, 1], [557, 1, 3], [577, 1, 2], [587, 1, 0], [587, 1, 1], [349, 1, 5], [593, 1, 0], [593, 1, 1], [571, 1, 3], [599, 1, 0]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 277 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[601, 1, 0], [601, 1, 1], [601, 2, 1], [607, 1, 0], [607, 1, 1], [607, 2, 1], [613, 1, 0], [613, 1, 1], [617, 1, 0], [619, 1, 0], [619, 1, 1], [619, 2, 1], [617, 1, 2], [619, 1, 2], [619, 2, 2], [631, 1, 0], [631, 1, 1], [631, 2, 1], [557, 1, 4], [631, 1, 2], [641, 1, 0], [643, 1, 0], [643, 1, 1], [647, 1, 0], [647, 1, 1]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 302 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[643, 1, 2], [653, 1, 0], [653, 1, 1], [631, 1, 3], [659, 1, 0], [661, 1, 0], [661, 1, 1], [661, 2, 1], [659, 1, 2], [661, 1, 2], [661, 2, 2], [673, 1, 0], [673, 1, 1], [677, 1, 0], [677, 1, 1], [673, 1, 2], [683, 1, 0], [683, 1, 1], [661, 1, 3], [661, 2, 3], [691, 1, 0], [691, 1, 1], [691, 2, 1], [617, 1, 4], [691, 1, 2]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 327 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[701, 1, 0], [701, 1, 1], [463, 1, 5], [463, 2, 5], [709, 1, 0], [709, 1, 1], [709, 2, 1], [709, 3, 0], [709, 1, 2], [719, 1, 0], [719, 1, 1], [643, 1, 4], [643, 2, 4], [727, 1, 0], [2, 0, 6], [3, 1, 6], [733, 1, 0], [733, 1, 1], [733, 2, 1], [739, 1, 0], [739, 1, 1], [743, 1, 0], [743, 1, 1], [739, 1, 2], [739, 2, 2]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 352 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[751, 1, 0], [751, 1, 1], [751, 2, 1], [757, 1, 0], [757, 1, 1], [761, 1, 0], [761, 1, 1], [757, 1, 2], [757, 2, 2], [769, 1, 0], [769, 1, 1], [773, 1, 0], [773, 1, 1], [769, 1, 2], [769, 2, 2], [773, 1, 2], [757, 1, 3], [757, 2, 3], [787, 1, 0], [787, 1, 1], [787, 2, 1], [787, 3, 0], [787, 1, 2], [797, 1, 0], [797, 1, 1]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 377 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[73, 1, 6], [73, 2, 6], [797, 1, 2], [727, 1, 4], [809, 1, 0], [811, 1, 0], [811, 1, 1], [811, 2, 1], [809, 1, 2], [811, 1, 2], [821, 1, 0], [823, 1, 0], [823, 1, 1], [827, 1, 0], [829, 1, 0], [829, 1, 1], [829, 2, 1], [827, 1, 2], [829, 1, 2], [839, 1, 0], [839, 1, 1], [601, 1, 5], [601, 2, 5], [839, 1, 2], [823, 1, 3]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 402 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[823, 2, 3], [853, 1, 0], [853, 1, 1], [857, 1, 0], [859, 1, 0], [859, 1, 1], [863, 1, 0], [863, 1, 1], [859, 1, 2], [859, 2, 2], [863, 1, 2], [631, 1, 5], [631, 2, 5], [877, 1, 0], [877, 1, 1], [881, 1, 0], [883, 1, 0], [883, 1, 1], [887, 1, 0], [887, 1, 1], [883, 1, 2], [883, 2, 2], [887, 1, 2], [887, 2, 2], [883, 4, 1]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 427 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[821, 1, 4], [877, 1, 3], [877, 2, 3], [907, 1, 0], [907, 1, 1], [911, 1, 0], [911, 1, 1], [907, 1, 2], [907, 2, 2], [919, 1, 0], [919, 1, 1], [919, 2, 1], [683, 1, 5], [919, 1, 2], [929, 1, 0], [929, 1, 1], [907, 1, 3], [907, 2, 3], [937, 1, 0], [937, 1, 1], [941, 1, 0], [941, 1, 1], [937, 1, 2], [947, 1, 0], [947, 1, 1]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 452 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[709, 1, 5], [953, 1, 0], [953, 1, 1], [877, 1, 4], [877, 2, 4], [953, 1, 2], [937, 1, 3], [937, 2, 3], [967, 1, 0], [967, 1, 1], [971, 1, 0], [971, 1, 1], [967, 1, 2], [977, 1, 0], [977, 1, 1], [739, 1, 5], [983, 1, 0], [983, 1, 1], [907, 1, 4], [907, 2, 4], [991, 1, 0], [991, 1, 1], [991, 2, 1], [997, 1, 0], [997, 1, 1]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 477 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[997, 2, 1], [977, 1, 3], [997, 1, 2], [997, 2, 2], [1009, 1, 0], [1009, 1, 1], [1013, 1, 0], [1013, 1, 1], [1009, 1, 2], [1019, 1, 0], [1021, 1, 0], [1021, 1, 1], [1021, 2, 1], [1019, 1, 2], [1021, 1, 2], [1031, 1, 0], [1033, 1, 0], [1033, 1, 1], [1033, 2, 1], [1039, 1, 0], [1039, 1, 1], [1039, 2, 1], [1019, 1, 3], [1039, 1, 2], [1049, 1, 0]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 502 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[1051, 1, 0], [1051, 1, 1], [1051, 2, 1], [1049, 1, 2], [1051, 1, 2], [1061, 1, 0], [1063, 1, 0], [1063, 1, 1], [1063, 2, 1], [1069, 1, 0], [1069, 1, 1], [1069, 2, 1], [1049, 1, 3], [1069, 1, 2], [1069, 2, 2], [839, 1, 5], [839, 2, 5], [1069, 4, 1], [1087, 1, 0], [1087, 1, 1], [1091, 1, 0], [1093, 1, 0], [1093, 1, 1], [1097, 1, 0], [1097, 1, 1]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 527 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[1093, 1, 2], [1103, 1, 0], [1103, 1, 1], [379, 1, 6], [1109, 1, 0], [1109, 1, 1], [1087, 1, 3], [1087, 2, 3], [1117, 1, 0], [1117, 1, 1], [1117, 2, 1], [1123, 1, 0], [1123, 1, 1], [1123, 2, 1], [1129, 1, 0], [1129, 1, 1], [1129, 2, 1], [1109, 1, 3], [1129, 1, 2], [1129, 2, 2], [1061, 1, 4], [1117, 1, 3], [1117, 2, 3], [419, 1, 6], [1123, 1, 3]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 552 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[1151, 1, 0], [1153, 1, 0], [1153, 1, 1], [1153, 2, 1], [1151, 1, 2], [1153, 1, 2], [1163, 1, 0], [1163, 1, 1], [1087, 1, 4], [1087, 2, 4], [1171, 1, 0], [1171, 1, 1], [1171, 2, 1], [1151, 1, 3], [1171, 1, 2], [1181, 1, 0], [1181, 1, 1], [457, 1, 6], [1187, 1, 0], [1187, 1, 1], [463, 1, 6], [1193, 1, 0], [1193, 1, 1], [1171, 1, 3], [1171, 2, 3]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 577 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[1201, 1, 0], [1201, 1, 1], [1201, 2, 1], [1181, 1, 3], [1201, 1, 2], [1201, 2, 2], [1213, 1, 0], [1213, 1, 1], [1217, 1, 0], [1217, 1, 1], [1213, 1, 2], [1223, 1, 0], [1223, 1, 1], [1201, 1, 3], [1229, 1, 0], [1231, 1, 0], [1231, 1, 1], [1231, 2, 1], [1237, 1, 0], [1237, 1, 1], [1237, 2, 1], [1217, 1, 3], [1237, 1, 2], [1237, 2, 2], [1249, 1, 0]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 602 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[1249, 1, 1], [1249, 2, 1], [1229, 1, 3], [1249, 1, 2], [1259, 1, 0], [1259, 1, 1], [1237, 1, 3], [1237, 2, 3], [1259, 1, 2], [541, 1, 6], [541, 2, 6], [1193, 1, 4], [1249, 1, 3], [1277, 1, 0], [1279, 1, 0], [1279, 1, 1], [1283, 1, 0], [1283, 1, 1], [1279, 1, 2], [1289, 1, 0], [1291, 1, 0], [1291, 1, 1], [1291, 2, 1], [1297, 1, 0], [1297, 1, 1]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 627 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[1301, 1, 0], [1303, 1, 0], [1303, 1, 1], [1307, 1, 0], [1307, 1, 1], [1303, 1, 2], [1303, 2, 2], [1307, 1, 2], [1291, 1, 3], [1319, 1, 0], [1321, 1, 0], [1321, 1, 1], [1321, 2, 1], [1327, 1, 0], [1327, 1, 1], [1327, 2, 1], [1307, 1, 3], [1327, 1, 2], [1327, 2, 2], [1259, 1, 4], [613, 1, 6], [613, 2, 6], [1319, 1, 3], [1321, 1, 3], [1321, 2, 3]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 652 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[1109, 1, 5], [1327, 1, 3], [1327, 2, 3], [1277, 1, 4], [1279, 1, 4], [1361, 1, 0], [1361, 1, 1], [1123, 1, 5], [1367, 1, 0], [1367, 1, 1], [1291, 1, 4], [1373, 1, 0], [1373, 1, 1], [1297, 1, 4], [1297, 2, 4], [1381, 1, 0], [1381, 1, 1], [1381, 2, 1], [1361, 1, 3], [1381, 1, 2], [1381, 2, 2], [1367, 1, 3], [1153, 1, 5], [1153, 2, 5], [1399, 1, 0]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 677 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[1399, 1, 1], [1399, 2, 1], [1163, 1, 5], [1399, 1, 2], [1409, 1, 0], [1409, 1, 1], [1171, 1, 5], [1171, 2, 5], [1409, 1, 2], [691, 1, 6], [691, 2, 6], [1423, 1, 0], [1423, 1, 1], [1427, 1, 0], [1429, 1, 0], [1429, 1, 1], [1433, 1, 0], [1433, 1, 1], [1429, 1, 2], [1439, 1, 0], [1439, 1, 1], [1201, 1, 5], [1201, 2, 5], [1447, 1, 0], [1447, 1, 1]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 702 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[1451, 1, 0], [1453, 1, 0], [1453, 1, 1], [1453, 2, 1], [1459, 1, 0], [1459, 1, 1], [1459, 2, 1], [1439, 1, 3], [1459, 1, 2], [1459, 2, 2], [1471, 1, 0], [1471, 1, 1], [1471, 2, 1], [1451, 1, 3], [1471, 1, 2], [1481, 1, 0], [1483, 1, 0], [1483, 1, 1], [1487, 1, 0], [1489, 1, 0], [1489, 1, 1], [1493, 1, 0], [1493, 1, 1], [1489, 1, 2], [1499, 1, 0]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 727 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[1499, 1, 1], [1423, 1, 4], [1423, 2, 4], [1499, 1, 2], [1483, 1, 3], [1511, 1, 0], [1511, 1, 1], [1489, 1, 3], [1489, 2, 3], [1511, 1, 2], [1279, 1, 5], [1523, 1, 0], [1523, 1, 1], [1447, 1, 4], [1447, 2, 4], [1531, 1, 0], [1531, 1, 1], [1531, 2, 1], [1511, 1, 3], [1531, 1, 2], [1531, 2, 2], [1543, 1, 0], [1543, 1, 1], [1543, 2, 1], [1549, 1, 0]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 752 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[1549, 1, 1], [1553, 1, 0], [1553, 1, 1], [1549, 1, 2], [1559, 1, 0], [1559, 1, 1], [1483, 1, 4], [1483, 2, 4], [1567, 1, 0], [1567, 1, 1], [1571, 1, 0], [1571, 1, 1], [1567, 1, 2], [1567, 2, 2], [1579, 1, 0], [1579, 1, 1], [1583, 1, 0], [1583, 1, 1], [1579, 1, 2], [1579, 2, 2], [1583, 1, 2], [1567, 1, 3], [1567, 2, 3], [1597, 1, 0], [1597, 1, 1]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 777 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[1601, 1, 0], [1601, 1, 1], [1597, 1, 2], [1607, 1, 0], [1609, 1, 0], [1609, 1, 1], [1613, 1, 0], [1613, 1, 1], [1609, 1, 2], [1619, 1, 0], [1621, 1, 0], [1621, 1, 1], [1621, 2, 1], [1627, 1, 0], [1627, 1, 1], [1627, 2, 1], [1607, 1, 3], [1627, 1, 2], [1637, 1, 0], [1637, 1, 1], [1399, 1, 5], [1399, 2, 5], [1637, 1, 2], [1621, 1, 3], [1621, 2, 3]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 802 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[1571, 1, 4], [1627, 1, 3], [1627, 2, 3], [1657, 1, 0], [1657, 1, 1], [1657, 2, 1], [1663, 1, 0], [1663, 1, 1], [1667, 1, 0], [1669, 1, 0], [1669, 1, 1], [1669, 2, 1], [1667, 1, 2], [1669, 1, 2], [1669, 2, 2], [1601, 1, 4], [1657, 1, 3], [1657, 2, 3], [1607, 1, 4], [1663, 1, 3], [1663, 2, 3], [1693, 1, 0], [1693, 1, 1], [1697, 1, 0], [1699, 1, 0]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 827 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[1699, 1, 1], [1699, 2, 1], [1697, 1, 2], [1699, 1, 2], [1709, 1, 0], [1709, 1, 1], [1471, 1, 5], [1471, 2, 5], [1709, 1, 2], [1693, 1, 3], [1721, 1, 0], [1723, 1, 0], [1723, 1, 1], [1723, 2, 1], [1721, 1, 2], [1723, 1, 2], [1733, 1, 0], [1733, 1, 1], [1657, 1, 4], [1657, 2, 4], [1741, 1, 0], [1741, 1, 1], [1741, 2, 1], [1747, 1, 0], [1747, 1, 1]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 852 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[1747, 2, 1], [1753, 1, 0], [1753, 1, 1], [1753, 2, 1], [1759, 1, 0], [1759, 1, 1], [1759, 2, 1], [1523, 1, 5], [1759, 1, 2], [1759, 2, 2], [1523, 3, 5], [1747, 1, 3], [1747, 2, 3], [1777, 1, 0], [1777, 1, 1], [1777, 2, 1], [1783, 1, 0], [1783, 1, 1], [1787, 1, 0], [1789, 1, 0], [1789, 1, 1], [1789, 2, 1], [1787, 1, 2], [1789, 1, 2], [1789, 2, 2]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 877 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[1801, 1, 0], [1801, 1, 1], [1801, 2, 1], [1801, 3, 0], [1801, 1, 2], [1811, 1, 0], [1811, 1, 1], [1789, 1, 3], [1789, 2, 3], [1811, 1, 2], [1741, 1, 4], [1823, 1, 0], [1823, 1, 1], [1801, 1, 3], [1801, 2, 3], [1831, 1, 0], [1831, 1, 1], [1831, 2, 1], [1811, 1, 3], [1831, 1, 2], [1831, 2, 2], [1601, 1, 5], [1117, 1, 6], [1847, 1, 0], [1847, 1, 1]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 902 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[1609, 1, 5], [1609, 2, 5], [1847, 1, 2], [1831, 1, 3], [1831, 2, 3], [1861, 1, 0], [1861, 1, 1], [1861, 2, 1], [1867, 1, 0], [1867, 1, 1], [1871, 1, 0], [1873, 1, 0], [1873, 1, 1], [1877, 1, 0], [1879, 1, 0], [1879, 1, 1], [1879, 2, 1], [1877, 1, 2], [1879, 1, 2], [1889, 1, 0], [1889, 1, 1], [1867, 1, 3], [1867, 2, 3], [1889, 1, 2], [1873, 1, 3]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 927 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[1901, 1, 0], [1901, 1, 1], [1879, 1, 3], [1907, 1, 0], [1907, 1, 1], [1831, 1, 4], [1913, 1, 0], [1913, 1, 1], [1913, 2, 1], [1913, 3, 0], [1913, 1, 2], [1913, 2, 2], [1831, 4, 4], [1901, 1, 3], [1201, 1, 6], [1931, 1, 0], [1933, 1, 0], [1933, 1, 1], [1933, 2, 1], [1931, 1, 2], [1933, 1, 2], [1933, 2, 2], [1217, 1, 6], [1867, 1, 4], [1949, 1, 0]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 952 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[1951, 1, 0], [1951, 1, 1], [1951, 2, 1], [1949, 1, 2], [1951, 1, 2], [1951, 2, 2], [1721, 1, 5], [1723, 1, 5], [1723, 2, 5], [1889, 1, 4], [1889, 2, 4], [1973, 1, 0], [1973, 1, 1], [1951, 1, 3], [1979, 1, 0], [1979, 1, 1], [1741, 1, 5], [1741, 2, 5], [1987, 1, 0], [1987, 1, 1], [1987, 2, 1], [1993, 1, 0], [1993, 1, 1], [1997, 1, 0], [1999, 1, 0]]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 977 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `2 ≤ n ≤ 1001` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 1001) : ∃ x, good n x = true := by
  by_cases c0 : n < 27
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 52
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 77
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 102
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 127
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 152
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 177
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 202
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 227
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 252
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 277
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 302
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 327
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 352
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 377
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 402
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 427
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 452
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 477
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 502
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 527
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 552
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 577
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 602
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 627
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 652
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 677
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 702
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 727
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 752
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 777
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 802
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 827
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 852
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 877
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 902
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 927
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 952
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 977
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.Aoeis_a303702Tab

open OMA.Aoeis_a303702Tab in
theorem OMA.solution : OMA.R_oeis_a303702_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
