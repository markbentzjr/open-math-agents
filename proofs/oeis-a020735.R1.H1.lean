import OMAReductions.R_oeis_a020735_R1
import Mathlib

-- Step oeis-a020735.R1.H1: hypothesis H1 of reduction oeis-a020735.R1
-- Credit: @prathameshnium. Finite check for 5 ≤ n ≤ 1004.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 997.

/-! Step oeis-a020735.R1.H1. -/

namespace OMA.Aoeis_a020735Tab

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
  | [m, p] => (isPrimeB (p) && decide (n = m ^ 2 + m + p))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := (!(decide (n % 2 = 1)) || core n w)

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
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  unfold core at h
  split at h
  next m p =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1⟩ := h
    exact ⟨m, p, isPrimeB_sound _ a0, a1⟩
  next => exact absurd h Bool.false_ne_true

theorem good_sound (n : ℕ) (w : List ℕ) (hh0 : n % 2 = 1) (hh1 : 5 ≤ n)
    (h : good n w = true) : ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  simp only [good, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd hh0 (by simpa using h)
  · exact core_sound n w h

/-! One witness for each `n = 5, …, 1004`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[0, 5], [], [0, 7], [], [1, 7], [], [0, 11], [], [0, 13], [], [1, 13], [], [0, 17], [], [0, 19], [], [1, 19], [], [0, 23], [], [1, 23], [], [4, 7], [], [0, 29]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 5 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[], [0, 31], [], [1, 31], [], [2, 29], [], [0, 37], [], [1, 37], [], [0, 41], [], [0, 43], [], [1, 43], [], [0, 47], [], [1, 47], [], [4, 31], [], [0, 53], []]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 30 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[1, 53], [], [4, 37], [], [0, 59], [], [0, 61], [], [1, 61], [], [2, 59], [], [0, 67], [], [1, 67], [], [0, 71], [], [0, 73], [], [1, 73], [], [2, 71], [], [0, 79]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 55 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[], [1, 79], [], [0, 83], [], [1, 83], [], [4, 67], [], [0, 89], [], [1, 89], [], [4, 73], [], [2, 89], [], [0, 97], [], [1, 97], [], [0, 101], [], [0, 103], []]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 80 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[1, 103], [], [0, 107], [], [0, 109], [], [1, 109], [], [0, 113], [], [1, 113], [], [4, 97], [], [2, 113], [], [3, 109], [], [4, 103], [], [3, 113], [], [0, 127], [], [1, 127]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 105 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[], [0, 131], [], [1, 131], [], [7, 79], [], [0, 137], [], [0, 139], [], [1, 139], [], [2, 137], [], [2, 139], [], [4, 127], [], [0, 149], [], [0, 151], [], [1, 151], []]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 130 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[2, 149], [], [0, 157], [], [1, 157], [], [3, 149], [], [0, 163], [], [1, 163], [], [0, 167], [], [1, 167], [], [4, 151], [], [0, 173], [], [1, 173], [], [4, 157], [], [0, 179]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 155 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[], [0, 181], [], [1, 181], [], [2, 179], [], [2, 181], [], [10, 79], [], [0, 191], [], [0, 193], [], [1, 193], [], [0, 197], [], [0, 199], [], [1, 199], [], [2, 197], []]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 180 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[2, 199], [], [7, 151], [], [3, 197], [], [0, 211], [], [1, 211], [], [6, 173], [], [2, 211], [], [4, 199], [], [5, 191], [], [0, 223], [], [1, 223], [], [0, 227], [], [0, 229]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 205 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[], [1, 229], [], [0, 233], [], [1, 233], [], [7, 181], [], [0, 239], [], [0, 241], [], [1, 241], [], [2, 239], [], [2, 241], [], [4, 229], [], [0, 251], [], [1, 251], []]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 230 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[7, 199], [], [0, 257], [], [1, 257], [], [4, 241], [], [0, 263], [], [1, 263], [], [7, 211], [], [0, 269], [], [0, 271], [], [1, 271], [], [2, 269], [], [0, 277], [], [1, 277]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 255 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[], [0, 281], [], [0, 283], [], [1, 283], [], [2, 281], [], [2, 283], [], [4, 271], [], [0, 293], [], [1, 293], [], [4, 277], [], [2, 293], [], [4, 281], [], [4, 283], []]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 280 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[3, 293], [], [0, 307], [], [1, 307], [], [0, 311], [], [0, 313], [], [1, 313], [], [0, 317], [], [1, 317], [], [10, 211], [], [2, 317], [], [3, 313], [], [4, 307], [], [3, 317]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 305 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[], [0, 331], [], [1, 331], [], [6, 293], [], [0, 337], [], [1, 337], [], [5, 311], [], [2, 337], [], [13, 163], [], [0, 347], [], [0, 349], [], [1, 349], [], [0, 353], []]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 330 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[1, 353], [], [4, 337], [], [0, 359], [], [1, 359], [], [7, 307], [], [2, 359], [], [0, 367], [], [1, 367], [], [3, 359], [], [0, 373], [], [1, 373], [], [5, 347], [], [0, 379]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 355 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[], [1, 379], [], [0, 383], [], [1, 383], [], [4, 367], [], [0, 389], [], [1, 389], [], [4, 373], [], [2, 389], [], [0, 397], [], [1, 397], [], [0, 401], [], [1, 401], []]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 380 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[7, 349], [], [2, 401], [], [0, 409], [], [1, 409], [], [3, 401], [], [2, 409], [], [4, 397], [], [0, 419], [], [0, 421], [], [1, 421], [], [2, 419], [], [2, 421], [], [4, 409]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 405 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[], [0, 431], [], [0, 433], [], [1, 433], [], [2, 431], [], [0, 439], [], [1, 439], [], [0, 443], [], [1, 443], [], [10, 337], [], [0, 449], [], [1, 449], [], [4, 433], []]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 430 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[2, 449], [], [0, 457], [], [1, 457], [], [0, 461], [], [0, 463], [], [1, 463], [], [0, 467], [], [1, 467], [], [16, 199], [], [2, 467], [], [3, 463], [], [4, 457], [], [0, 479]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 455 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[], [1, 479], [], [4, 463], [], [2, 479], [], [0, 487], [], [1, 487], [], [0, 491], [], [1, 491], [], [7, 439], [], [2, 491], [], [0, 499], [], [1, 499], [], [0, 503], []]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 480 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[1, 503], [], [4, 487], [], [0, 509], [], [1, 509], [], [7, 457], [], [2, 509], [], [5, 487], [], [4, 499], [], [0, 521], [], [0, 523], [], [1, 523], [], [2, 521], [], [2, 523]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 505 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[], [10, 421], [], [3, 521], [], [3, 523], [], [19, 157], [], [5, 509], [], [0, 541], [], [1, 541], [], [6, 503], [], [0, 547], [], [1, 547], [], [5, 521], [], [2, 547], []]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 530 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[7, 499], [], [0, 557], [], [1, 557], [], [4, 541], [], [0, 563], [], [1, 563], [], [4, 547], [], [0, 569], [], [0, 571], [], [1, 571], [], [2, 569], [], [0, 577], [], [1, 577]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 555 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[], [3, 569], [], [2, 577], [], [16, 313], [], [0, 587], [], [1, 587], [], [4, 571], [], [0, 593], [], [1, 593], [], [4, 577], [], [0, 599], [], [0, 601], [], [1, 601], []]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 580 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[2, 599], [], [0, 607], [], [1, 607], [], [3, 599], [], [0, 613], [], [1, 613], [], [0, 617], [], [0, 619], [], [1, 619], [], [2, 617], [], [2, 619], [], [4, 607], [], [3, 617]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 605 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[], [0, 631], [], [1, 631], [], [6, 593], [], [2, 631], [], [4, 619], [], [0, 641], [], [0, 643], [], [1, 643], [], [0, 647], [], [1, 647], [], [4, 631], [], [0, 653], []]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 630 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[1, 653], [], [7, 601], [], [0, 659], [], [0, 661], [], [1, 661], [], [2, 659], [], [2, 661], [], [7, 613], [], [3, 659], [], [0, 673], [], [1, 673], [], [0, 677], [], [1, 677]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 655 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[], [4, 661], [], [0, 683], [], [1, 683], [], [7, 631], [], [2, 683], [], [0, 691], [], [1, 691], [], [3, 683], [], [2, 691], [], [7, 643], [], [0, 701], [], [1, 701], []]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 680 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[13, 523], [], [2, 701], [], [0, 709], [], [1, 709], [], [3, 701], [], [2, 709], [], [7, 661], [], [0, 719], [], [1, 719], [], [10, 613], [], [2, 719], [], [0, 727], [], [1, 727]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 705 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[], [3, 719], [], [0, 733], [], [1, 733], [], [9, 647], [], [0, 739], [], [1, 739], [], [0, 743], [], [1, 743], [], [4, 727], [], [2, 743], [], [0, 751], [], [1, 751], []]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 730 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[3, 743], [], [0, 757], [], [1, 757], [], [0, 761], [], [1, 761], [], [7, 709], [], [2, 761], [], [0, 769], [], [1, 769], [], [0, 773], [], [1, 773], [], [4, 757], [], [2, 773]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 755 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[], [3, 769], [], [7, 727], [], [3, 773], [], [0, 787], [], [1, 787], [], [5, 761], [], [2, 787], [], [7, 739], [], [0, 797], [], [1, 797], [], [10, 691], [], [2, 797], []]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 780 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[8, 733], [], [4, 787], [], [0, 809], [], [0, 811], [], [1, 811], [], [2, 809], [], [2, 811], [], [10, 709], [], [0, 821], [], [0, 823], [], [1, 823], [], [0, 827], [], [0, 829]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 805 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[], [1, 829], [], [2, 827], [], [2, 829], [], [10, 727], [], [0, 839], [], [1, 839], [], [4, 823], [], [2, 839], [], [4, 827], [], [4, 829], [], [3, 839], [], [0, 853], []]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 830 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[1, 853], [], [0, 857], [], [0, 859], [], [1, 859], [], [0, 863], [], [1, 863], [], [7, 811], [], [2, 863], [], [3, 859], [], [4, 853], [], [3, 863], [], [0, 877], [], [1, 877]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 855 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[], [0, 881], [], [0, 883], [], [1, 883], [], [0, 887], [], [1, 887], [], [13, 709], [], [2, 887], [], [3, 883], [], [4, 877], [], [3, 887], [], [4, 881], [], [4, 883], []]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 880 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[6, 863], [], [0, 907], [], [1, 907], [], [0, 911], [], [1, 911], [], [7, 859], [], [2, 911], [], [0, 919], [], [1, 919], [], [3, 911], [], [2, 919], [], [4, 907], [], [0, 929]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 905 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[], [1, 929], [], [7, 877], [], [2, 929], [], [0, 937], [], [1, 937], [], [0, 941], [], [1, 941], [], [16, 673], [], [0, 947], [], [1, 947], [], [13, 769], [], [0, 953], []]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 930 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[1, 953], [], [4, 937], [], [2, 953], [], [4, 941], [], [7, 907], [], [3, 953], [], [0, 967], [], [1, 967], [], [0, 971], [], [1, 971], [], [7, 919], [], [0, 977], [], [1, 977]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 955 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[], [16, 709], [], [0, 983], [], [1, 983], [], [4, 967], [], [2, 983], [], [0, 991], [], [1, 991], [], [3, 983], [], [0, 997], [], [1, 997], [], [5, 971], [], [2, 997], []]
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

end OMA.Aoeis_a020735Tab

open OMA.Aoeis_a020735Tab in
theorem OMA.solution : OMA.R_oeis_a020735_R1.H1 := by
  intro n hh0 hh1 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact good_sound n w hh0 hh1 hw
