import OMAReductions.R_oeis_a014091_R1
import Mathlib

-- Step oeis-a014091.R1.H1: hypothesis H1 of reduction oeis-a014091.R1
-- Credit: @prathameshnium. Finite check for 3 ≤ n ≤ 1002.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 997.

/-! Step oeis-a014091.R1.H1. -/

namespace OMA.Aoeis_a014091Tab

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
  | [p, q] => (isPrimeB (p) && (isPrimeB (q) && decide (n = p + q)))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := (!(decide (n % 2 = 0)) || core n w)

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
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  unfold core at h
  split at h
  next p q =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2⟩ := h
    exact ⟨p, q, isPrimeB_sound _ a0, isPrimeB_sound _ a1, a2⟩
  next => exact absurd h Bool.false_ne_true

theorem good_sound (n : ℕ) (w : List ℕ) (hh0 : 2 < n) (hh1 : n % 2 = 0)
    (h : good n w = true) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  simp only [good, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd hh1 (by simpa using h)
  · exact core_sound n w h

/-! One witness for each `n = 3, …, 1002`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[], [2, 2], [], [3, 3], [], [3, 5], [], [3, 7], [], [5, 7], [], [3, 11], [], [3, 13], [], [5, 13], [], [3, 17], [], [3, 19], [], [5, 19], [], [3, 23], []]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 3 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[5, 23], [], [7, 23], [], [3, 29], [], [3, 31], [], [5, 31], [], [7, 31], [], [3, 37], [], [5, 37], [], [3, 41], [], [3, 43], [], [5, 43], [], [3, 47], [], [5, 47]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 28 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[], [7, 47], [], [3, 53], [], [5, 53], [], [7, 53], [], [3, 59], [], [3, 61], [], [5, 61], [], [7, 61], [], [3, 67], [], [5, 67], [], [3, 71], [], [3, 73], []]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 53 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[5, 73], [], [7, 73], [], [3, 79], [], [5, 79], [], [3, 83], [], [5, 83], [], [7, 83], [], [3, 89], [], [5, 89], [], [7, 89], [], [19, 79], [], [3, 97], [], [5, 97]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 78 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[], [3, 101], [], [3, 103], [], [5, 103], [], [3, 107], [], [3, 109], [], [5, 109], [], [3, 113], [], [5, 113], [], [7, 113], [], [13, 109], [], [11, 113], [], [13, 113], []]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 103 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[19, 109], [], [3, 127], [], [5, 127], [], [3, 131], [], [5, 131], [], [7, 131], [], [3, 137], [], [3, 139], [], [5, 139], [], [7, 139], [], [11, 137], [], [11, 139], [], [3, 149]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 128 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[], [3, 151], [], [5, 151], [], [7, 151], [], [3, 157], [], [5, 157], [], [7, 157], [], [3, 163], [], [5, 163], [], [3, 167], [], [5, 167], [], [7, 167], [], [3, 173], []]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 153 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[5, 173], [], [7, 173], [], [3, 179], [], [3, 181], [], [5, 181], [], [7, 181], [], [11, 179], [], [11, 181], [], [3, 191], [], [3, 193], [], [5, 193], [], [3, 197], [], [3, 199]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 178 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[], [5, 199], [], [7, 199], [], [11, 197], [], [11, 199], [], [13, 199], [], [3, 211], [], [5, 211], [], [7, 211], [], [23, 197], [], [11, 211], [], [13, 211], [], [3, 223], []]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 203 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[5, 223], [], [3, 227], [], [3, 229], [], [5, 229], [], [3, 233], [], [5, 233], [], [7, 233], [], [3, 239], [], [3, 241], [], [5, 241], [], [7, 241], [], [11, 239], [], [11, 241]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 228 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[], [3, 251], [], [5, 251], [], [7, 251], [], [3, 257], [], [5, 257], [], [7, 257], [], [3, 263], [], [5, 263], [], [7, 263], [], [3, 269], [], [3, 271], [], [5, 271], []]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 253 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[7, 271], [], [3, 277], [], [5, 277], [], [3, 281], [], [3, 283], [], [5, 283], [], [7, 283], [], [11, 281], [], [11, 283], [], [3, 293], [], [5, 293], [], [7, 293], [], [19, 283]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 278 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[], [11, 293], [], [13, 293], [], [31, 277], [], [3, 307], [], [5, 307], [], [3, 311], [], [3, 313], [], [5, 313], [], [3, 317], [], [5, 317], [], [7, 317], [], [13, 313], []]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 303 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[11, 317], [], [13, 317], [], [19, 313], [], [3, 331], [], [5, 331], [], [7, 331], [], [3, 337], [], [5, 337], [], [7, 337], [], [29, 317], [], [11, 337], [], [3, 347], [], [3, 349]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 328 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[], [5, 349], [], [3, 353], [], [5, 353], [], [7, 353], [], [3, 359], [], [5, 359], [], [7, 359], [], [19, 349], [], [3, 367], [], [5, 367], [], [7, 367], [], [3, 373], []]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 353 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[5, 373], [], [7, 373], [], [3, 379], [], [5, 379], [], [3, 383], [], [5, 383], [], [7, 383], [], [3, 389], [], [5, 389], [], [7, 389], [], [19, 379], [], [3, 397], [], [5, 397]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 378 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[], [3, 401], [], [5, 401], [], [7, 401], [], [13, 397], [], [3, 409], [], [5, 409], [], [7, 409], [], [17, 401], [], [11, 409], [], [3, 419], [], [3, 421], [], [5, 421], []]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 403 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[7, 421], [], [11, 419], [], [11, 421], [], [3, 431], [], [3, 433], [], [5, 433], [], [7, 433], [], [3, 439], [], [5, 439], [], [3, 443], [], [5, 443], [], [7, 443], [], [3, 449]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 428 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[], [5, 449], [], [7, 449], [], [19, 439], [], [3, 457], [], [5, 457], [], [3, 461], [], [3, 463], [], [5, 463], [], [3, 467], [], [5, 467], [], [7, 467], [], [13, 463], []]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 453 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[11, 467], [], [13, 467], [], [3, 479], [], [5, 479], [], [7, 479], [], [31, 457], [], [3, 487], [], [5, 487], [], [3, 491], [], [5, 491], [], [7, 491], [], [13, 487], [], [3, 499]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 478 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[], [5, 499], [], [3, 503], [], [5, 503], [], [7, 503], [], [3, 509], [], [5, 509], [], [7, 509], [], [19, 499], [], [11, 509], [], [13, 509], [], [3, 521], [], [3, 523], []]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 503 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[5, 523], [], [7, 523], [], [11, 521], [], [11, 523], [], [13, 523], [], [17, 521], [], [17, 523], [], [19, 523], [], [3, 541], [], [5, 541], [], [7, 541], [], [3, 547], [], [5, 547]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 528 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[], [7, 547], [], [47, 509], [], [11, 547], [], [3, 557], [], [5, 557], [], [7, 557], [], [3, 563], [], [5, 563], [], [7, 563], [], [3, 569], [], [3, 571], [], [5, 571], []]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 553 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[7, 571], [], [3, 577], [], [5, 577], [], [7, 577], [], [17, 569], [], [11, 577], [], [3, 587], [], [5, 587], [], [7, 587], [], [3, 593], [], [5, 593], [], [7, 593], [], [3, 599]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 578 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[], [3, 601], [], [5, 601], [], [7, 601], [], [3, 607], [], [5, 607], [], [7, 607], [], [3, 613], [], [5, 613], [], [3, 617], [], [3, 619], [], [5, 619], [], [7, 619], []]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 603 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[11, 617], [], [11, 619], [], [13, 619], [], [3, 631], [], [5, 631], [], [7, 631], [], [23, 617], [], [11, 631], [], [3, 641], [], [3, 643], [], [5, 643], [], [3, 647], [], [5, 647]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 628 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[], [7, 647], [], [3, 653], [], [5, 653], [], [7, 653], [], [3, 659], [], [3, 661], [], [5, 661], [], [7, 661], [], [11, 659], [], [11, 661], [], [13, 661], [], [3, 673], []]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 653 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[5, 673], [], [3, 677], [], [5, 677], [], [7, 677], [], [3, 683], [], [5, 683], [], [7, 683], [], [19, 673], [], [3, 691], [], [5, 691], [], [7, 691], [], [17, 683], [], [11, 691]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 678 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[], [3, 701], [], [5, 701], [], [7, 701], [], [19, 691], [], [3, 709], [], [5, 709], [], [7, 709], [], [17, 701], [], [11, 709], [], [3, 719], [], [5, 719], [], [7, 719], []]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 703 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[19, 709], [], [3, 727], [], [5, 727], [], [7, 727], [], [3, 733], [], [5, 733], [], [7, 733], [], [3, 739], [], [5, 739], [], [3, 743], [], [5, 743], [], [7, 743], [], [13, 739]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 728 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[], [3, 751], [], [5, 751], [], [7, 751], [], [3, 757], [], [5, 757], [], [3, 761], [], [5, 761], [], [7, 761], [], [13, 757], [], [3, 769], [], [5, 769], [], [3, 773], []]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 753 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[5, 773], [], [7, 773], [], [13, 769], [], [11, 773], [], [13, 773], [], [19, 769], [], [3, 787], [], [5, 787], [], [7, 787], [], [23, 773], [], [11, 787], [], [3, 797], [], [5, 797]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 778 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[], [7, 797], [], [19, 787], [], [11, 797], [], [13, 797], [], [3, 809], [], [3, 811], [], [5, 811], [], [7, 811], [], [11, 809], [], [11, 811], [], [3, 821], [], [3, 823], []]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 803 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[5, 823], [], [3, 827], [], [3, 829], [], [5, 829], [], [7, 829], [], [11, 827], [], [11, 829], [], [3, 839], [], [5, 839], [], [7, 839], [], [19, 829], [], [11, 839], [], [13, 839]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 828 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[], [31, 823], [], [3, 853], [], [5, 853], [], [3, 857], [], [3, 859], [], [5, 859], [], [3, 863], [], [5, 863], [], [7, 863], [], [13, 859], [], [11, 863], [], [13, 863], []]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 853 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[19, 859], [], [3, 877], [], [5, 877], [], [3, 881], [], [3, 883], [], [5, 883], [], [3, 887], [], [5, 887], [], [7, 887], [], [13, 883], [], [11, 887], [], [13, 887], [], [19, 883]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 878 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[], [17, 887], [], [19, 887], [], [31, 877], [], [3, 907], [], [5, 907], [], [3, 911], [], [5, 911], [], [7, 911], [], [13, 907], [], [3, 919], [], [5, 919], [], [7, 919], []]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 903 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[17, 911], [], [11, 919], [], [3, 929], [], [5, 929], [], [7, 929], [], [19, 919], [], [3, 937], [], [5, 937], [], [3, 941], [], [5, 941], [], [7, 941], [], [3, 947], [], [5, 947]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 928 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[], [7, 947], [], [3, 953], [], [5, 953], [], [7, 953], [], [43, 919], [], [11, 953], [], [13, 953], [], [31, 937], [], [3, 967], [], [5, 967], [], [3, 971], [], [5, 971], []]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 953 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[7, 971], [], [3, 977], [], [5, 977], [], [7, 977], [], [3, 983], [], [5, 983], [], [7, 983], [], [73, 919], [], [3, 991], [], [5, 991], [], [7, 991], [], [3, 997], [], [5, 997]]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 978 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `3 ≤ n ≤ 1002` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 3 ≤ n) (h2 : n ≤ 1002) : ∃ x, good n x = true := by
  by_cases c0 : n < 28
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 53
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 78
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 103
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 128
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 153
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 178
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 203
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 228
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 253
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 278
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 303
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 328
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 353
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 378
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 403
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 428
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 453
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 478
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 503
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 528
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 553
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 578
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 603
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 628
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 653
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 678
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 703
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 728
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 753
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 778
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 803
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 828
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 853
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 878
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 903
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 928
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 953
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 978
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.Aoeis_a014091Tab

open OMA.Aoeis_a014091Tab in
theorem OMA.solution : OMA.R_oeis_a014091_R1.H1 := by
  intro n hh0 hh1 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact good_sound n w hh0 hh1 hw
