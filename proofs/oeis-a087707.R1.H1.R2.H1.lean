import OMAReductions.R_oeis_a087707_R1_H1_R2
import Mathlib

/-! `f (5/3 · c) = 5/3 · ⌈5c/3⌉` with `⌈5(3w+1)/3⌉ = 5w + 2`, `⌈5(3w+2)/3⌉ = 5w + 4`; on the class
`n = 3^j q + r` every `c_i` is linear in `q` until the first one divisible by `3`. -/

lemma OMA.A087707.base (n : ℕ) : OMA.S_oeis_a087707.f (n : ℚ) = 5 / 3 * (n : ℚ) := by
  unfold OMA.S_oeis_a087707.f; rw [Int.ceil_natCast]; push_cast; ring

lemma OMA.A087707.st1 {x : ℚ} {w : ℕ} (h : x = 5 / 3 * ((3 * w + 1 : ℕ) : ℚ)) :
    OMA.S_oeis_a087707.f x = 5 / 3 * ((5 * w + 2 : ℕ) : ℚ) := by
  have hc : ⌈x⌉ = ((5 * w + 2 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff, h]; push_cast; constructor <;> linarith
  unfold OMA.S_oeis_a087707.f; rw [hc]; push_cast; ring

lemma OMA.A087707.st2 {x : ℚ} {w : ℕ} (h : x = 5 / 3 * ((3 * w + 2 : ℕ) : ℚ)) :
    OMA.S_oeis_a087707.f x = 5 / 3 * ((5 * w + 4 : ℕ) : ℚ) := by
  have hc : ⌈x⌉ = ((5 * w + 4 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff, h]; push_cast; constructor <;> linarith
  unfold OMA.S_oeis_a087707.f; rw [hc]; push_cast; ring


lemma OMA.A087707.c7_49 (n : ℕ) (h : n % 2187 = 49) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 49 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 49 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 82 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 16) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 27) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 45) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 76) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 127) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 1062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 212) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 1770 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 1770 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 1770)

lemma OMA.A087707.c7_121 (n : ℕ) (h : n % 2187 = 121) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 121 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 121 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 202 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 40) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 337 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 67) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 112) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 187) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 1562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 312) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 2604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 520) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 4340 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 4340 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 4340)

lemma OMA.A087707.c7_130 (n : ℕ) (h : n % 2187 = 130) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 130 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 130 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 217 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 43) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 362 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 72) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 120) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 1007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 201) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 1679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 335) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 2799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 559) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 4665 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 4665 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 4665)

lemma OMA.A087707.c7_163 (n : ℕ) (h : n % 2187 = 163) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 163 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 163 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 272 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 54) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 454 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 90) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 151) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 1262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 252) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 2104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 420) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 3507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 701) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 5845 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 5845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 5845)

lemma OMA.A087707.c7_175 (n : ℕ) (h : n % 2187 = 175) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 175 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 175 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 292 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 58) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 487 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 97) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 162) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 1354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 270) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 2257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 451) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 3762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 752) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 6270 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 6270 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 6270)

lemma OMA.A087707.c7_184 (n : ℕ) (h : n % 2187 = 184) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 184 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 184 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 307 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 61) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 102) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 170) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 1424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 284) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 2374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 474) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 3957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 791) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 6595 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 6595 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 6595)

lemma OMA.A087707.c7_256 (n : ℕ) (h : n % 2187 = 256) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 256 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 256 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 427 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 85) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 712 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 142) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 1187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 237) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 1979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 395) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 3299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 659) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 5499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 1099) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 9165 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 9165 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 9165)

lemma OMA.A087707.c7_364 (n : ℕ) (h : n % 2187 = 364) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 364 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 364 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 607 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 121) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 1012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 202) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 1687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 337) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 2812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 562) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 4687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 937) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 7812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 1562) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 13020 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 13020 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 13020)

lemma OMA.A087707.c7_373 (n : ℕ) (h : n % 2187 = 373) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 373 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 373 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 622 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 124) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 1037 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 207) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 1729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 345) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 2882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 576) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 4804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 960) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 8007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 1601) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 13345 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 13345 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 13345)

lemma OMA.A087707.c7_445 (n : ℕ) (h : n % 2187 = 445) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 445 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 445 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 742 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 148) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 1237 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 247) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 2062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 412) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 3437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 687) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 5729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 1145) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 9549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 1909) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 15915 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 15915 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 15915)

lemma OMA.A087707.c7_499 (n : ℕ) (h : n % 2187 = 499) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 499 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 499 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 166) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 1387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 277) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 2312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 462) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 3854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 770) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 6424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 1284) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 10707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 2141) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 17845 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 17845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 17845)

lemma OMA.A087707.c7_688 (n : ℕ) (h : n % 2187 = 688) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 688 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 688 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 1147 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 229) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 1912 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 382) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 3187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 637) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 5312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 1062) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 8854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 1770) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 14757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 2951) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 24595 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 24595 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 24595)

lemma OMA.A087707.c7_1279 (n : ℕ) (h : n % 2187 = 1279) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1279 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1279 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 2132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 426) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 3554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 710) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 5924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1184) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 9874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 1974) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 16457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 3291) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 27429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 5485) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 45715 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 45715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 45715)

lemma OMA.A087707.c7_1468 (n : ℕ) (h : n % 2187 = 1468) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1468 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1468 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 2447 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 489) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 4079 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 815) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 6799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1359) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 11332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 2266) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 18887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 3777) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 31479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 6295) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 52465 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 52465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 52465)

lemma OMA.A087707.c7_1522 (n : ℕ) (h : n % 2187 = 1522) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1522 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1522 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 2537 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 507) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 4229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 845) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 7049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1409) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 11749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 2349) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 19582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 3916) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 32637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 6527) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 54395 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 54395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 54395)

lemma OMA.A087707.c7_1594 (n : ℕ) (h : n % 2187 = 1594) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1594 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1594 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 2657 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 531) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 4429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 885) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 7382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 1476) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 12304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 2460) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 20507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 4101) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 34179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 6835) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 56965 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 56965 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 56965)

lemma OMA.A087707.c7_1603 (n : ℕ) (h : n % 2187 = 1603) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1603 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1603 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 2672 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 534) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 4454 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 890) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 7424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1484) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 12374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 2474) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 20624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 4124) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 34374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 6874) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 57290 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 57290 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 57290)

lemma OMA.A087707.c7_1711 (n : ℕ) (h : n % 2187 = 1711) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1711 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1711 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 2852 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 570) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 4754 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 950) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 7924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1584) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 13207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 2641) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 22012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 4402) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 36687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 7337) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 61145 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 61145 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 61145)

lemma OMA.A087707.c7_1783 (n : ℕ) (h : n % 2187 = 1783) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1783 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1783 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 2972 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 594) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 4954 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 990) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 8257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 1651) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 13762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 2752) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 22937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 4587) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 38229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 7645) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 63715 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 63715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 63715)

lemma OMA.A087707.c7_1792 (n : ℕ) (h : n % 2187 = 1792) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1792 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1792 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 2987 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 597) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 4979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 995) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 8299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1659) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 13832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 2766) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 23054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 4610) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 38424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 7684) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 64040 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 64040 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 64040)

lemma OMA.A087707.c7_1804 (n : ℕ) (h : n % 2187 = 1804) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1804 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1804 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 601) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 1002) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 8354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1670) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 13924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 2784) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 23207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 4641) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 38679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 7735) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 64465 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 64465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 64465)

lemma OMA.A087707.c7_1837 (n : ℕ) (h : n % 2187 = 1837) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1837 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1837 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 612) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 1020) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 8507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 1701) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 14179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 2835) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 23632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 4726) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 39387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 7877) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 65645 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 65645 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 65645)

lemma OMA.A087707.c7_1846 (n : ℕ) (h : n % 2187 = 1846) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1846 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1846 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3077 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 615) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5129 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 1025) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 8549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1709) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 14249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 2849) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 23749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 4749) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 39582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 7916) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 65970 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 65970 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 65970)

lemma OMA.A087707.c7_1918 (n : ℕ) (h : n % 2187 = 1918) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1918 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1918 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3197 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 639) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5329 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 1065) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 8882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 1776) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 14804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 2960) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 24674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 4934) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 41124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 8224) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 68540 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 68540 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 68540)

lemma OMA.A087707.c7_1993 (n : ℕ) (h : n % 2187 = 1993) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 1993 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 1993 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3322 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 664) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5537 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 1107) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 9229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1845) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 15382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 3076) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 25637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 5127) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 42729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 8545) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 71215 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 71215 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 71215)

lemma OMA.A087707.c7_2026 (n : ℕ) (h : n % 2187 = 2026) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 2026 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 2026 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3377 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 675) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5629 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 1125) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 9382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 1876) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 15637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 3127) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 26062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 5212) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 43437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 8687) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 72395 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 72395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 72395)

lemma OMA.A087707.c7_2035 (n : ℕ) (h : n % 2187 = 2035) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 2035 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 2035 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3392 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 678) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5654 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 1130) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 9424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1884) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 15707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 3141) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 26179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 5235) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 43632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 8726) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 72720 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 72720 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 72720)

lemma OMA.A087707.c7_2047 (n : ℕ) (h : n % 2187 = 2047) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 2047 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 2047 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3412 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 682) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 1137) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 9479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1895) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 15799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 3159) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 26332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 5266) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 43887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 8777) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 73145 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 73145 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 73145)

lemma OMA.A087707.c7_2107 (n : ℕ) (h : n % 2187 = 2107) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 2107 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 2107 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 702) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 1170) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 9757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 1951) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 16262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 3375 * q + 3252) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 27104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 5420) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 45174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 9034) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 75290 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 75290 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 75290)

lemma OMA.A087707.c7_2119 (n : ℕ) (h : n % 2187 = 2119) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 2119 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 2119 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3532 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 706) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 1177) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 9812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 1962) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 16354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 3270) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 27257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 5625 * q + 5451) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 45429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 9085) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 75715 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 75715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 75715)

lemma OMA.A087707.c7_2128 (n : ℕ) (h : n % 2187 = 2128) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 2128 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 2128 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3547 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 709) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 5912 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 1215 * q + 1182) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 9854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 2025 * q + 1970) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 16424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 3284) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 27374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 5474) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 45624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 9375 * q + 9124) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 76040 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 76040 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 76040)

lemma OMA.A087707.c7_2161 (n : ℕ) (h : n % 2187 = 2161) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 2187 * q + 2161 := ⟨n / 2187, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((2187 * q + 2161 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((3645 * q + 3602 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 729 * q + 720) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((6075 * q + 6004 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 1215 * q + 1200) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((10125 * q + 10007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 2025 * q + 2001) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((16875 * q + 16679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 3375 * q + 3335) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((28125 * q + 27799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 5625 * q + 5559) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((46875 * q + 46332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 9375 * q + 9266) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[7] (n : ℚ) = ((78125 * q + 77220 : ℕ) : ℚ) := by rw [e7]; push_cast; ring
  refine ⟨7, by rw [ef]; generalize (78125 * q + 77220 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 78125 * q + 77220)

theorem OMA.solution : OMA.R_oeis_a087707_R1_H1_R2.H1 := by
  intro n _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.A087707.c7_49 n h
  · exact OMA.A087707.c7_121 n h
  · exact OMA.A087707.c7_130 n h
  · exact OMA.A087707.c7_163 n h
  · exact OMA.A087707.c7_175 n h
  · exact OMA.A087707.c7_184 n h
  · exact OMA.A087707.c7_256 n h
  · exact OMA.A087707.c7_364 n h
  · exact OMA.A087707.c7_373 n h
  · exact OMA.A087707.c7_445 n h
  · exact OMA.A087707.c7_499 n h
  · exact OMA.A087707.c7_688 n h
  · exact OMA.A087707.c7_1279 n h
  · exact OMA.A087707.c7_1468 n h
  · exact OMA.A087707.c7_1522 n h
  · exact OMA.A087707.c7_1594 n h
  · exact OMA.A087707.c7_1603 n h
  · exact OMA.A087707.c7_1711 n h
  · exact OMA.A087707.c7_1783 n h
  · exact OMA.A087707.c7_1792 n h
  · exact OMA.A087707.c7_1804 n h
  · exact OMA.A087707.c7_1837 n h
  · exact OMA.A087707.c7_1846 n h
  · exact OMA.A087707.c7_1918 n h
  · exact OMA.A087707.c7_1993 n h
  · exact OMA.A087707.c7_2026 n h
  · exact OMA.A087707.c7_2035 n h
  · exact OMA.A087707.c7_2047 n h
  · exact OMA.A087707.c7_2107 n h
  · exact OMA.A087707.c7_2119 n h
  · exact OMA.A087707.c7_2128 n h
  · exact OMA.A087707.c7_2161 n h
