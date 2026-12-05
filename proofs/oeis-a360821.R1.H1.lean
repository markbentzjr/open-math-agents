import OMAReductions.R_oeis_a360821_R1
import Mathlib

-- Step oeis-a360821.R1.H1: hypothesis H1 of reduction oeis-a360821.R1
-- Credit: @prathameshnium. Finite check for 2 ≤ n ≤ 886.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 792101.

/-! Step oeis-a360821.R1.H1. -/

namespace OMA.Aoeis_a360821Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `892` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 892 2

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
  have hnd := noDiv_sound p 892 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [k] => (isPrimeB (k ^ 2 + 1) && (decide (n ^ 2 < k ^ 2 + 1) && decide (k ^ 2 + 1 < 2 * n ^ 2)))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := (!(decide (n ≠ 7)) || core n w)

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
    ∃ k : ℕ, Nat.Prime (k ^ 2 + 1) ∧ n ^ 2 < k ^ 2 + 1 ∧ k ^ 2 + 1 < 2 * n ^ 2 := by
  unfold core at h
  split at h
  next k =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2⟩ := h
    exact ⟨k, isPrimeB_sound _ a0, a1, a2⟩
  next => exact absurd h Bool.false_ne_true

theorem good_sound (n : ℕ) (w : List ℕ) (hh0 : 1 < n) (hh1 : n ≠ 7)
    (h : good n w = true) : ∃ k : ℕ, Nat.Prime (k ^ 2 + 1) ∧ n ^ 2 < k ^ 2 + 1 ∧ k ^ 2 + 1 < 2 * n ^ 2 := by
  simp only [good, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd hh1 (by simpa using h)
  · exact core_sound n w h

/-! One witness for each `n = 2, …, 886`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[2], [4], [4], [6], [6], [], [10], [10], [10], [14], [14], [14], [14], [16], [16], [20], [20], [20], [20], [24], [24], [24], [24], [26], [26]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 2 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[36], [36], [36], [36], [36], [36], [36], [36], [36], [36], [40], [40], [40], [40], [54], [54], [54], [54], [54], [54], [54], [54], [54], [54], [54]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 27 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[54], [54], [54], [56], [56], [66], [66], [66], [66], [66], [66], [66], [66], [66], [66], [74], [74], [74], [74], [74], [74], [74], [74], [84], [84]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 52 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[84], [84], [84], [84], [84], [84], [84], [84], [90], [90], [90], [90], [90], [90], [94], [94], [94], [94], [110], [110], [110], [110], [110], [110], [110]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 77 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[110], [110], [110], [110], [110], [110], [110], [110], [110], [116], [116], [116], [116], [116], [116], [120], [120], [120], [120], [124], [124], [124], [124], [126], [126]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 102 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[130], [130], [130], [130], [134], [134], [134], [134], [146], [146], [146], [146], [146], [146], [146], [146], [146], [146], [146], [146], [150], [150], [150], [150], [156]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 127 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[156], [156], [156], [156], [156], [160], [160], [160], [160], [170], [170], [170], [170], [170], [170], [170], [170], [170], [170], [176], [176], [176], [176], [176], [176]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 152 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[180], [180], [180], [180], [184], [184], [184], [184], [204], [204], [204], [204], [204], [204], [204], [204], [204], [204], [204], [204], [204], [204], [204], [204], [204]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 177 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[204], [204], [204], [206], [206], [210], [210], [210], [210], [224], [224], [224], [224], [224], [224], [224], [224], [224], [224], [224], [224], [224], [224], [230], [230]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 202 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[230], [230], [230], [230], [236], [236], [236], [236], [236], [236], [240], [240], [240], [240], [250], [250], [250], [250], [250], [250], [250], [250], [250], [250], [256]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 227 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[256], [256], [256], [256], [256], [260], [260], [260], [260], [264], [264], [264], [264], [270], [270], [270], [270], [270], [270], [280], [280], [280], [280], [280], [280]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 252 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[280], [280], [280], [280], [284], [284], [284], [284], [300], [300], [300], [300], [300], [300], [300], [300], [300], [300], [300], [300], [300], [300], [300], [300], [306]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 277 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[306], [306], [306], [306], [306], [314], [314], [314], [314], [314], [314], [314], [314], [326], [326], [326], [326], [326], [326], [326], [326], [326], [326], [326], [326]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 302 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[340], [340], [340], [340], [340], [340], [340], [340], [340], [340], [340], [340], [340], [340], [350], [350], [350], [350], [350], [350], [350], [350], [350], [350], [384]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 327 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384], [384]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 352 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[384], [384], [384], [384], [384], [384], [384], [384], [386], [386], [396], [396], [396], [396], [396], [396], [396], [396], [396], [396], [400], [400], [400], [400], [406]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 377 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[406], [406], [406], [406], [406], [420], [420], [420], [420], [420], [420], [420], [420], [420], [420], [420], [420], [420], [420], [430], [430], [430], [430], [430], [430]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 402 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[430], [430], [430], [430], [436], [436], [436], [436], [436], [436], [440], [440], [440], [440], [444], [444], [444], [444], [464], [464], [464], [464], [464], [464], [464]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 427 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[464], [464], [464], [464], [464], [464], [464], [464], [464], [464], [464], [464], [464], [466], [466], [470], [470], [470], [470], [474], [474], [474], [474], [490], [490]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 452 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[490], [490], [490], [490], [490], [490], [490], [490], [490], [490], [490], [490], [490], [490], [496], [496], [496], [496], [496], [496], [536], [536], [536], [536], [536]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 477 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [536]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 502 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[536], [536], [536], [536], [536], [536], [536], [536], [536], [536], [544], [544], [544], [544], [544], [544], [544], [544], [556], [556], [556], [556], [556], [556], [556]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 527 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[556], [556], [556], [556], [556], [570], [570], [570], [570], [570], [570], [570], [570], [570], [570], [570], [570], [570], [570], [576], [576], [576], [576], [576], [576]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 552 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[584], [584], [584], [584], [584], [584], [584], [584], [594], [594], [594], [594], [594], [594], [594], [594], [594], [594], [634], [634], [634], [634], [634], [634], [634]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 577 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634], [634]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 602 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[634], [634], [634], [634], [634], [634], [634], [634], [636], [636], [644], [644], [644], [644], [644], [644], [644], [644], [646], [646], [654], [654], [654], [654], [654]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 627 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[654], [654], [654], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [674], [680], [680]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 652 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[680], [680], [680], [680], [686], [686], [686], [686], [686], [686], [690], [690], [690], [690], [696], [696], [696], [696], [696], [696], [700], [700], [700], [700], [704]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 677 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[704], [704], [704], [714], [714], [714], [714], [714], [714], [714], [714], [714], [714], [716], [716], [740], [740], [740], [740], [740], [740], [740], [740], [740], [740]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 702 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[740], [740], [740], [740], [740], [740], [740], [740], [740], [740], [740], [740], [740], [740], [750], [750], [750], [750], [750], [750], [750], [750], [750], [750], [760]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 727 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[760], [760], [760], [760], [760], [760], [760], [760], [760], [764], [764], [764], [764], [780], [780], [780], [780], [780], [780], [780], [780], [780], [780], [780], [780]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 752 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[780], [780], [780], [780], [784], [784], [784], [784], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 777 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [816], [826], [826], [826], [826], [826], [826], [826], [826], [826], [826]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 802 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860], [860]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 827 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[860], [860], [860], [860], [860], [860], [860], [860], [860], [864], [864], [864], [864], [890], [890], [890], [890], [890], [890], [890], [890], [890], [890], [890], [890]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 852 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[890], [890], [890], [890], [890], [890], [890], [890], [890], [890]]
theorem len35 : w35.length = 10 := rfl
theorem ok35 : checkList 877 w35 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `2 ≤ n ≤ 886` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 886) : ∃ x, good n x = true := by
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
  exact chunk ok35 len35 (by omega) (by omega)

end OMA.Aoeis_a360821Tab

open OMA.Aoeis_a360821Tab in
theorem OMA.solution : OMA.R_oeis_a360821_R1.H1 := by
  intro n hh0 hh1 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact good_sound n w hh0 hh1 hw
