import OMAReductions.R_oeis_a237184_R1
import Mathlib

-- Step oeis-a237184.R1.H1: hypothesis H1 of reduction oeis-a237184.R1
-- Credit: @prathameshnium. Finite check for 24 ≤ n ≤ 1023.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 991.

/-! Step oeis-a237184.R1.H1. -/

namespace OMA.Aoeis_a237184Tab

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
  | [p, q] => (isPrimeB (p) && (isPrimeB (q) && (decide (n = (1 + n % 2) * p + q) && (isPrimeB (Nat.totient (p + 1) - 1) && isPrimeB (Nat.totient (q - 1) + 1)))))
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime := by
  unfold core at h
  split at h
  next p q =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    exact ⟨p, q, isPrimeB_sound _ a0, isPrimeB_sound _ a1, a2, isPrimeB_sound _ a3, isPrimeB_sound _ a4⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 24, …, 1023`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[11, 13], [7, 11], [7, 19], [7, 13], [17, 11], [11, 7], [7, 23], [13, 5], [13, 19], [7, 19], [11, 23], [11, 13], [7, 29], [7, 23], [19, 19], [13, 13], [11, 29], [11, 19], [13, 29], [7, 29], [7, 37], [11, 23], [17, 29], [17, 13], [7, 41]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 24 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[13, 23], [7, 43], [7, 37], [11, 41], [17, 19], [7, 47], [7, 41], [13, 43], [7, 43], [11, 47], [11, 37], [13, 47], [7, 47], [19, 43], [11, 41], [17, 47], [11, 43], [7, 59], [13, 41], [7, 61], [11, 47], [11, 59], [17, 37], [11, 61], [7, 59]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 49 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[13, 61], [7, 61], [17, 59], [17, 43], [17, 61], [19, 41], [19, 61], [11, 59], [23, 59], [11, 61], [23, 61], [13, 59], [43, 43], [13, 61], [29, 59], [23, 43], [7, 83], [43, 5], [79, 13], [17, 59], [11, 83], [17, 61], [7, 89], [7, 83], [37, 61]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 74 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[19, 61], [11, 89], [29, 43], [13, 89], [7, 89], [43, 61], [11, 83], [17, 89], [23, 61], [7, 101], [13, 83], [67, 43], [11, 89], [11, 101], [53, 7], [7, 107], [7, 101], [7, 109], [17, 83], [11, 107], [29, 61], [11, 109], [7, 107], [13, 109], [7, 109]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 99 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[17, 107], [41, 43], [17, 109], [13, 101], [19, 109], [11, 107], [23, 107], [11, 109], [23, 109], [13, 107], [7, 127], [13, 109], [29, 107], [67, 3], [11, 127], [19, 101], [13, 127], [7, 127], [41, 101], [17, 109], [17, 127], [19, 107], [19, 127], [19, 109], [41, 107]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 124 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[11, 127], [23, 127], [61, 29], [43, 109], [13, 127], [53, 101], [23, 109], [7, 149], [37, 83], [7, 151], [29, 101], [11, 149], [17, 127], [11, 151], [7, 149], [13, 151], [7, 151], [17, 149], [29, 109], [17, 151], [43, 83], [19, 151], [11, 149], [23, 149], [11, 151]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 149 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[7, 167], [13, 149], [67, 109], [13, 151], [11, 167], [71, 37], [13, 167], [7, 167], [139, 43], [17, 149], [17, 167], [17, 151], [7, 179], [19, 149], [37, 151], [11, 167], [11, 179], [41, 109], [13, 179], [7, 179], [43, 151], [23, 149], [17, 179], [23, 151], [7, 191]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 174 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[79, 41], [139, 61], [11, 179], [11, 191], [71, 61], [13, 191], [7, 191], [7, 199], [29, 149], [17, 191], [29, 151], [11, 199], [61, 89], [13, 199], [7, 199], [23, 191], [53, 109], [17, 199], [13, 191], [19, 199], [79, 61], [29, 191], [11, 199], [23, 199], [37, 149]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 199 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[97, 127], [13, 199], [137, 89], [83, 61], [29, 199], [19, 191], [7, 223], [41, 149], [41, 191], [17, 199], [7, 227], [43, 149], [7, 229], [7, 223], [11, 227], [89, 61], [7, 233], [7, 227], [13, 229], [7, 229], [11, 233], [11, 223], [7, 239], [7, 233], [19, 229]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 224 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[11, 227], [11, 239], [11, 229], [13, 239], [7, 239], [103, 151], [11, 233], [17, 239], [17, 223], [7, 251], [13, 233], [37, 223], [11, 239], [11, 251], [17, 229], [13, 251], [7, 251], [37, 229], [17, 233], [17, 251], [23, 223], [7, 263], [19, 233], [43, 229], [11, 251]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 249 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[11, 263], [23, 229], [13, 263], [7, 263], [7, 271], [23, 233], [17, 263], [29, 223], [11, 271], [67, 149], [7, 277], [7, 271], [23, 263], [29, 229], [7, 281], [13, 263], [13, 277], [7, 277], [11, 281], [11, 271], [13, 281], [7, 281], [19, 277], [13, 271], [17, 281]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 274 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[11, 277], [19, 281], [19, 263], [79, 223], [11, 281], [23, 281], [17, 271], [29, 277], [13, 281], [37, 271], [19, 271], [29, 281], [17, 277], [41, 271], [37, 239], [7, 307], [17, 281], [53, 263], [23, 271], [11, 307], [19, 281], [7, 313], [7, 307], [41, 281], [23, 277]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 299 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[7, 317], [37, 251], [13, 313], [7, 313], [11, 317], [11, 307], [13, 317], [7, 317], [19, 313], [13, 307], [17, 317], [11, 313], [19, 317], [37, 263], [61, 277], [11, 317], [23, 317], [17, 307], [29, 313], [13, 317], [7, 337], [19, 307], [29, 317], [17, 313], [11, 337]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 324 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[43, 263], [13, 337], [7, 337], [71, 281], [23, 307], [7, 347], [19, 317], [7, 349], [43, 271], [11, 347], [11, 337], [11, 349], [7, 347], [13, 349], [7, 349], [17, 347], [29, 307], [7, 359], [43, 281], [19, 349], [11, 347], [11, 359], [11, 349], [13, 359], [7, 359]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 349 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[37, 337], [13, 349], [17, 359], [53, 271], [19, 359], [139, 101], [43, 337], [11, 359], [23, 359], [17, 349], [37, 347], [13, 359], [7, 379], [19, 349], [29, 359], [41, 307], [7, 383], [37, 317], [13, 379], [7, 379], [11, 383], [23, 349], [7, 389], [7, 383], [19, 379]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 374 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[41, 317], [11, 389], [11, 379], [13, 389], [7, 389], [67, 337], [11, 383], [17, 389], [29, 349], [19, 389], [13, 383], [61, 349], [11, 389], [23, 389], [17, 379], [67, 347], [13, 389], [37, 379], [17, 383], [29, 389], [41, 337], [37, 383], [19, 383], [43, 379], [17, 389]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 399 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[41, 383], [23, 379], [7, 419], [19, 389], [7, 421], [23, 383], [11, 419], [41, 349], [11, 421], [7, 419], [13, 421], [7, 421], [17, 419], [29, 379], [17, 421], [61, 317], [19, 421], [11, 419], [23, 419], [11, 421], [23, 421], [13, 419], [67, 379], [13, 421], [29, 419]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 424 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[71, 307], [7, 443], [67, 317], [103, 349], [17, 419], [11, 443], [17, 421], [7, 449], [7, 443], [37, 421], [19, 421], [11, 449], [41, 379], [13, 449], [7, 449], [43, 421], [11, 443], [17, 449], [23, 421], [19, 449], [13, 443], [163, 307], [11, 449], [23, 449], [83, 307]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 449 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[7, 467], [13, 449], [97, 379], [17, 443], [11, 467], [29, 421], [13, 467], [7, 467], [61, 421], [17, 449], [17, 467], [53, 379], [7, 479], [19, 449], [67, 421], [11, 467], [11, 479], [71, 349], [13, 479], [7, 479], [7, 487], [23, 449], [17, 479], [137, 223], [11, 487]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 474 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[199, 101], [13, 487], [7, 487], [23, 479], [41, 421], [17, 487], [13, 479], [19, 487], [29, 449], [29, 479], [11, 487], [7, 503], [61, 389], [163, 349], [13, 487], [11, 503], [83, 349], [13, 503], [7, 503], [97, 421], [101, 317], [17, 503], [17, 487], [19, 503], [37, 449]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 499 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[37, 487], [11, 503], [23, 503], [53, 421], [7, 521], [13, 503], [43, 487], [41, 449], [11, 521], [23, 487], [13, 521], [7, 521], [199, 337], [17, 503], [17, 521], [101, 337], [19, 521], [19, 503], [163, 379], [11, 521], [23, 521], [29, 487], [43, 503], [13, 521], [61, 487]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 524 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[23, 503], [29, 521], [101, 349], [103, 449], [37, 479], [67, 487], [17, 521], [53, 503], [89, 379], [37, 521], [19, 521], [139, 421], [29, 503], [41, 521], [71, 421], [7, 557], [43, 479], [79, 487], [23, 521], [11, 557], [41, 487], [7, 563], [7, 557], [151, 421], [43, 487]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 549 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[11, 563], [233, 109], [7, 569], [7, 563], [199, 379], [11, 557], [11, 569], [101, 379], [13, 569], [7, 569], [7, 577], [11, 563], [17, 569], [83, 421], [11, 577], [13, 563], [13, 577], [7, 577], [23, 569], [53, 487], [7, 587], [13, 569], [19, 577], [17, 563], [11, 587]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 574 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[11, 577], [13, 587], [7, 587], [181, 421], [13, 577], [17, 587], [167, 271], [19, 587], [19, 569], [271, 337], [11, 587], [23, 587], [17, 577], [43, 569], [13, 587], [37, 577], [19, 577], [29, 587], [197, 223], [41, 577], [151, 317], [7, 613], [17, 587], [53, 569], [23, 577]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 599 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[7, 617], [19, 587], [13, 613], [7, 613], [11, 617], [71, 487], [13, 617], [7, 617], [19, 613], [23, 587], [17, 617], [11, 613], [19, 617], [37, 563], [61, 577], [11, 617], [23, 617], [167, 307], [29, 613], [13, 617], [67, 577], [29, 587], [29, 617], [17, 613], [7, 641]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 624 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[43, 563], [37, 613], [17, 617], [11, 641], [83, 487], [13, 641], [7, 641], [43, 613], [89, 479], [17, 641], [23, 613], [19, 641], [37, 587], [241, 421], [11, 641], [23, 641], [89, 487], [7, 659], [13, 641], [181, 487], [41, 587], [11, 659], [29, 613], [13, 659], [7, 659]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 649 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[61, 613], [17, 641], [17, 659], [227, 223], [19, 659], [19, 641], [7, 673], [11, 659], [23, 659], [53, 577], [7, 677], [13, 659], [13, 673], [7, 673], [11, 677], [101, 487], [13, 677], [7, 677], [19, 673], [17, 659], [17, 677], [11, 673], [19, 677], [19, 659], [211, 487]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 674 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[11, 677], [23, 677], [197, 307], [29, 673], [13, 677], [283, 421], [23, 659], [29, 677], [17, 673], [7, 701], [61, 587], [37, 673], [17, 677], [11, 701], [167, 379], [13, 701], [7, 701], [7, 709], [29, 659], [17, 701], [23, 673], [11, 709], [67, 587], [13, 709], [7, 709]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 699 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[23, 701], [227, 271], [7, 719], [13, 701], [19, 709], [71, 587], [11, 719], [11, 709], [13, 719], [7, 719], [61, 673], [13, 709], [17, 719], [179, 379], [19, 719], [19, 701], [7, 733], [11, 719], [23, 719], [17, 709], [11, 733], [13, 719], [7, 739], [7, 733], [29, 719]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 724 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[263, 223], [7, 743], [37, 677], [13, 739], [7, 739], [11, 743], [11, 733], [13, 743], [7, 743], [19, 739], [13, 733], [17, 743], [11, 739], [19, 743], [43, 677], [151, 613], [11, 743], [23, 743], [17, 733], [29, 739], [13, 743], [37, 733], [19, 733], [29, 743], [17, 739]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 749 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[41, 733], [37, 701], [7, 769], [17, 743], [101, 677], [23, 733], [11, 769], [19, 743], [13, 769], [7, 769], [41, 743], [23, 739], [17, 769], [43, 701], [19, 769], [23, 743], [71, 719], [11, 769], [23, 769], [37, 719], [61, 733], [13, 769], [53, 743], [29, 739], [29, 769]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 774 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[61, 677], [61, 739], [29, 743], [83, 719], [17, 769], [7, 797], [43, 719], [37, 769], [19, 769], [11, 797], [251, 307], [13, 797], [7, 797], [43, 769], [37, 739], [17, 797], [23, 769], [7, 809], [37, 743], [79, 739], [11, 797], [11, 809], [41, 739], [13, 809], [7, 809]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 799 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[151, 673], [41, 743], [17, 809], [29, 769], [19, 809], [43, 743], [61, 769], [11, 809], [23, 809], [227, 379], [7, 827], [13, 809], [67, 769], [89, 659], [11, 827], [53, 733], [13, 827], [7, 827], [103, 739], [17, 809], [17, 827], [53, 739], [7, 839], [19, 809], [79, 769]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 824 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[11, 827], [11, 839], [41, 769], [13, 839], [7, 839], [181, 673], [23, 809], [17, 839], [293, 271], [19, 839], [79, 701], [7, 853], [11, 839], [23, 839], [257, 349], [11, 853], [13, 839], [7, 859], [7, 853], [29, 839], [433, 3], [7, 863], [37, 797], [13, 859], [7, 859]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 849 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[11, 863], [11, 853], [13, 863], [7, 863], [19, 859], [13, 853], [17, 863], [11, 859], [19, 863], [37, 809], [151, 733], [11, 863], [23, 863], [17, 853], [29, 859], [13, 863], [37, 853], [19, 853], [29, 863], [17, 859], [7, 887], [43, 809], [37, 859], [17, 863], [11, 887]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 874 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[23, 853], [13, 887], [7, 887], [43, 859], [53, 797], [17, 887], [23, 859], [19, 887], [103, 701], [139, 769], [11, 887], [23, 887], [29, 853], [53, 859], [13, 887], [61, 853], [53, 809], [29, 887], [29, 859], [79, 839], [61, 797], [61, 859], [17, 887], [83, 839], [251, 421]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 899 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[37, 887], [19, 887], [67, 859], [37, 853], [41, 887], [401, 127], [43, 887], [61, 809], [79, 853], [23, 887], [71, 863], [41, 853], [7, 929], [37, 863], [79, 859], [43, 853], [11, 929], [41, 859], [13, 929], [7, 929], [211, 733], [29, 887], [17, 929], [89, 769], [19, 929]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 924 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[43, 863], [97, 853], [11, 929], [23, 929], [233, 487], [7, 947], [13, 929], [97, 859], [197, 563], [11, 947], [53, 853], [13, 947], [7, 947], [103, 859], [17, 929], [17, 947], [53, 859], [19, 947], [19, 929], [199, 769], [11, 947], [23, 947], [101, 769], [43, 929], [13, 947]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 949 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[241, 733], [23, 929], [29, 947], [479, 19], [139, 839], [139, 701], [211, 769], [17, 947], [53, 929], [137, 709], [37, 947], [19, 947], [277, 709], [29, 929], [41, 947], [251, 487], [7, 983], [97, 797], [139, 853], [23, 947], [11, 983], [71, 853], [13, 983], [7, 983], [7, 991]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 974 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[101, 797], [17, 983], [71, 859], [11, 991], [37, 929], [13, 991], [7, 991], [23, 983], [137, 733], [17, 991], [13, 983], [19, 991], [41, 929], [29, 983], [11, 991], [23, 991], [43, 929], [163, 853], [13, 991], [71, 947], [83, 853], [29, 991], [19, 983], [163, 859], [227, 569]]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 999 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `24 ≤ n ≤ 1023` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 24 ≤ n) (h2 : n ≤ 1023) : ∃ x, good n x = true := by
  by_cases c0 : n < 49
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 74
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 99
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 124
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 149
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 174
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 199
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 224
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 249
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 274
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 299
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 324
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 349
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 374
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 399
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 424
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 449
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 474
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 499
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 524
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 549
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 574
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 599
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 624
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 649
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 674
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 699
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 724
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 749
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 774
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 799
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 824
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 849
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 874
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 899
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 924
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 949
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 974
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 999
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.Aoeis_a237184Tab

open OMA.Aoeis_a237184Tab in
theorem OMA.solution : OMA.R_oeis_a237184_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
