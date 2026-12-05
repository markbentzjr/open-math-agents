import OMAReductions.R_oeis_a397155_R1
import Mathlib

-- Step oeis-a397155.R1.H1: hypothesis H1 of reduction oeis-a397155.R1
-- Credit: @prathameshnium. Finite check for 2 ≤ n ≤ 250.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 15624979.

/-! Step oeis-a397155.R1.H1. -/

namespace OMA.Aoeis_a397155Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `3954` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 3954 2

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
  have hnd := noDiv_sound p 3954 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [p, q, r] => (isPrimeB (p) && (isPrimeB (q) && (isPrimeB (r) && decide (n ^ 3 = p * q + r))))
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
    ∃ p q r : ℕ,
    p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r := by
  unfold core at h
  split at h
  next p q r =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3⟩ := h
    exact ⟨p, q, r, isPrimeB_sound _ a0, isPrimeB_sound _ a1, isPrimeB_sound _ a2, a3⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 2, …, 250`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[2, 3, 2], [2, 2, 23], [3, 7, 43], [2, 11, 103], [5, 5, 191], [2, 3, 337], [3, 3, 503], [2, 5, 719], [3, 3, 991], [2, 2, 1327], [5, 7, 1693], [2, 43, 2111], [3, 5, 2729], [2, 2, 3371], [3, 13, 4057], [2, 2, 4909], [5, 5, 5807], [2, 13, 6833], [3, 17, 7949], [2, 2, 9257], [3, 3, 10639], [2, 2, 12163], [5, 5, 13799], [2, 3, 15619], [3, 19, 17519]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 2 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[2, 11, 19661], [3, 3, 21943], [2, 5, 24379], [7, 7, 26951], [2, 19, 29753], [3, 17, 32717], [2, 2, 35933], [3, 29, 39217], [2, 11, 42853], [5, 11, 46601], [2, 3, 50647], [3, 7, 54851], [2, 19, 59281], [3, 17, 63949], [2, 2, 68917], [5, 23, 73973], [2, 7, 79493], [3, 17, 85133], [2, 2, 91121], [3, 3, 97327], [2, 5, 103813], [5, 5, 110567], [2, 3, 117643], [3, 3, 124991], [2, 2, 132647]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 27 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[3, 5, 140593], [2, 2, 148873], [5, 7, 157429], [2, 13, 166349], [3, 5, 175601], [2, 2, 185189], [3, 3, 195103], [2, 11, 205357], [7, 13, 215909], [2, 19, 226943], [3, 5, 238313], [2, 2, 250043], [3, 11, 262111], [2, 17, 274591], [5, 31, 287341], [2, 3, 300757], [3, 3, 314423], [2, 83, 328343], [3, 17, 342949], [2, 41, 357829], [5, 7, 373213], [2, 7, 389003], [3, 59, 405047], [2, 37, 421801], [3, 3, 438967]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 52 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[2, 2, 456529], [5, 11, 474497], [2, 13, 493013], [3, 3, 511991], [2, 29, 531383], [3, 7, 551347], [2, 2, 571783], [5, 11, 592649], [2, 31, 614063], [3, 11, 636023], [2, 13, 658477], [3, 7, 681451], [2, 11, 704947], [7, 17, 728881], [2, 37, 753497], [3, 7, 778667], [2, 37, 804283], [3, 11, 830551], [2, 3, 857369], [5, 17, 884651], [2, 13, 912647], [3, 11, 941159], [2, 19, 970261], [3, 7, 999979], [2, 2, 1030297]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 77 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[5, 13, 1061143], [2, 7, 1092713], [3, 11, 1124831], [2, 2, 1157621], [3, 11, 1190983], [2, 17, 1225009], [5, 7, 1259677], [2, 13, 1295003], [3, 13, 1330961], [2, 7, 1367617], [3, 3, 1404919], [2, 5, 1442887], [5, 11, 1481489], [2, 37, 1520801], [3, 71, 1560683], [2, 2, 1601609], [3, 31, 1642939], [2, 3, 1685153], [7, 7, 1727951], [2, 139, 1771283], [3, 3, 1815839], [2, 5, 1860857], [3, 7, 1906603], [2, 41, 1953043], [5, 5, 2000351]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 102 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[2, 7, 2048369], [3, 3, 2097143], [2, 13, 2146663], [3, 7, 2196979], [2, 2, 2248087], [5, 7, 2299933], [2, 3, 2352631], [3, 7, 2406083], [2, 37, 2460301], [3, 13, 2515417], [2, 23, 2571307], [5, 17, 2627987], [2, 19, 2685581], [3, 3, 2743991], [2, 17, 2803187], [3, 97, 2862997], [2, 89, 2924029], [5, 7, 2985949], [2, 7, 3048611], [3, 3, 3112127], [2, 2, 3176519], [3, 3, 3241783], [2, 5, 3307939], [7, 11, 3374923], [2, 19, 3442913]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 127 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[3, 3, 3511799], [2, 13, 3581551], [3, 31, 3652171], [2, 2, 3723871], [5, 5, 3796391], [2, 43, 3869807], [3, 31, 3944219], [2, 11, 4019657], [3, 3, 4095991], [2, 2, 4173277], [5, 7, 4251493], [2, 37, 4330673], [3, 11, 4410911], [2, 19, 4492087], [3, 3, 4574287], [2, 5, 4657453], [5, 11, 4741577], [2, 19, 4826771], [3, 3, 4912991], [2, 5, 5000201], [3, 3, 5088439], [2, 29, 5177659], [5, 31, 5267869], [2, 79, 5359217], [3, 13, 5451737]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 152 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[2, 2, 5545229], [3, 47, 5639611], [2, 59, 5735221], [7, 7, 5831951], [2, 37, 5929667], [3, 19, 6028511], [2, 5, 6128477], [3, 11, 6229471], [2, 11, 6331603], [5, 41, 6434651], [2, 13, 6539177], [3, 17, 6644621], [2, 13, 6751243], [3, 7, 6858979], [2, 5, 6967861], [5, 7, 7077853], [2, 157, 7188743], [3, 5, 7301369], [2, 11, 7414853], [3, 31, 7529443], [2, 23, 7645327], [5, 7, 7762357], [2, 79, 7880441], [3, 29, 7999913], [2, 2, 8120597]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 177 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[3, 43, 8242279], [2, 3, 8365421], [5, 5, 8489639], [2, 13, 8615099], [3, 5, 8741801], [2, 13, 8869717], [3, 17, 8998861], [2, 89, 9129151], [11, 13, 9260857], [2, 127, 9393677], [3, 3, 9528119], [2, 5, 9663587], [3, 11, 9800311], [2, 47, 9938281], [5, 13, 10077631], [2, 37, 10218239], [3, 7, 10360211], [2, 23, 10503413], [3, 7, 10647979], [2, 5, 10793851], [5, 107, 10940513], [2, 7, 11089553], [3, 19, 11239367], [2, 37, 11390551], [3, 3, 11543167]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 202 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[2, 2, 11697079], [5, 5, 11852327], [2, 13, 12008963], [3, 3, 12166991], [2, 31, 12326329], [3, 7, 12487147], [2, 23, 12649291], [5, 17, 12812819], [2, 3, 12977869], [3, 19, 13144199], [2, 5, 13312043], [3, 5, 13481257], [2, 5, 13651909], [7, 7, 13823951], [2, 19, 13997483], [3, 3, 14172479], [2, 47, 14348813], [3, 5, 14526769], [2, 3, 14706119], [5, 13, 14886871], [2, 37, 15069149], [3, 7, 15252971], [2, 31, 15438187], [3, 7, 15624979]]
theorem len9 : w9.length = 24 := rfl
theorem ok9 : checkList 227 w9 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `2 ≤ n ≤ 250` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 250) : ∃ x, good n x = true := by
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
  exact chunk ok9 len9 (by omega) (by omega)

end OMA.Aoeis_a397155Tab

open OMA.Aoeis_a397155Tab in
theorem OMA.solution : OMA.R_oeis_a397155_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
