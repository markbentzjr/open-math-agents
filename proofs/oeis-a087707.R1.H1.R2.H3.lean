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


lemma OMA.A087707.c9_145 (n : ℕ) (h : n % 19683 = 145) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 145 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 145 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 242 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 48) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 404 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 80) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 134) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 1124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 224) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 1874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 374) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 3124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 624) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 5207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 1041) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 8679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 1735) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 14465 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 14465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 14465)

lemma OMA.A087707.c9_334 (n : ℕ) (h : n % 19683 = 334) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 334 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 334 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 557 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 111) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 185) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 1549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 309) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 2582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 516) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 4304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 860) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 7174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 1434) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 11957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 2391) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 19929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 3985) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 33215 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 33215 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 33215)

lemma OMA.A087707.c9_346 (n : ℕ) (h : n % 19683 = 346) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 346 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 346 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 577 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 115) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 962 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 192) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 1604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 320) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 2674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 534) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 4457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 891) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 7429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 1485) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 12382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 2476) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 20637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 4127) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 34395 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 34395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 34395)

lemma OMA.A087707.c9_460 (n : ℕ) (h : n % 19683 = 460) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 460 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 460 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 767 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 153) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 1279 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 255) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 2132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 426) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 3554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 710) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 5924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 1184) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 9874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 1974) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 16457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 3291) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 27429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 5485) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 45715 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 45715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 45715)

lemma OMA.A087707.c9_535 (n : ℕ) (h : n % 19683 = 535) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 535 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 535 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 892 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 178) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 1487 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 297) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 2479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 495) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 4132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 826) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 6887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 1377) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 11479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 2295) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 19132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 3826) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 31887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 6377) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 53145 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 53145 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 53145)

lemma OMA.A087707.c9_649 (n : ℕ) (h : n % 19683 = 649) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 649 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 649 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 1082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 216) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 1804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 360) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 3007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 601) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 5012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 1002) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 8354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 1670) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 13924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 2784) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 23207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 4641) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 38679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 7735) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 64465 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 64465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 64465)

lemma OMA.A087707.c9_661 (n : ℕ) (h : n % 19683 = 661) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 661 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 661 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 1102 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 220) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 1837 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 367) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 3062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 612) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 5104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 1020) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 8507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 1701) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 14179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 2835) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 23632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 4726) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 39387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 7877) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 65645 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 65645 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 65645)

lemma OMA.A087707.c9_850 (n : ℕ) (h : n % 19683 = 850) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 850 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 850 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 1417 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 283) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 2362 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 472) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 3937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 787) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 6562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 1312) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 10937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 2187) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 18229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 3645) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 30382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 6076) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 50637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 10127) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 84395 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 84395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 84395)

lemma OMA.A087707.c9_1117 (n : ℕ) (h : n % 19683 = 1117) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 1117 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 1117 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 1862 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 372) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 3104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 620) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 5174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 1034) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 8624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 1724) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 14374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 2874) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 23957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 4791) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 39929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 7985) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 66549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 13309) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 110915 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 110915 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 110915)

lemma OMA.A087707.c9_1306 (n : ℕ) (h : n % 19683 = 1306) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 1306 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 1306 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 2177 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 435) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 3629 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 725) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 6049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 1209) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 10082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 2016) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 16804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 3360) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 28007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 5601) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 46679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 9335) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 77799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 15559) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 129665 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 129665 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 129665)

lemma OMA.A087707.c9_1318 (n : ℕ) (h : n % 19683 = 1318) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 1318 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 1318 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 2197 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 439) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 3662 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 732) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 6104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 1220) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 10174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 2034) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 16957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 3391) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 28262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 5652) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 47104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 9420) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 78507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 15701) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 130845 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 130845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 130845)

lemma OMA.A087707.c9_1432 (n : ℕ) (h : n % 19683 = 1432) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 1432 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 1432 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 2387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 477) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 3979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 795) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 6632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 1326) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 11054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 2210) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 18424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 3684) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 30707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 6141) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 51179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 10235) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 85299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 17059) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 142165 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 142165 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 142165)

lemma OMA.A087707.c9_1507 (n : ℕ) (h : n % 19683 = 1507) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 1507 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 1507 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 2512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 502) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 4187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 837) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 6979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 1395) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 11632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 2326) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 19387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 3877) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 32312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 6462) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 53854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 10770) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 89757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 17951) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 149595 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 149595 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 149595)

lemma OMA.A087707.c9_1621 (n : ℕ) (h : n % 19683 = 1621) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 1621 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 1621 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 2702 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 540) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 4504 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 900) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 7507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 1501) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 12512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 2502) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 20854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 4170) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 34757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 6951) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 57929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 11585) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 96549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 19309) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 160915 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 160915 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 160915)

lemma OMA.A087707.c9_1633 (n : ℕ) (h : n % 19683 = 1633) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 1633 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 1633 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 2722 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 544) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 4537 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 907) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 7562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 1512) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 12604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 2520) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 21007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 4201) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 35012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 7002) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 58354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 11670) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 97257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 19451) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 162095 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 162095 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 162095)

lemma OMA.A087707.c9_1822 (n : ℕ) (h : n % 19683 = 1822) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 1822 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 1822 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 3037 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 607) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 5062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 1012) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 8437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 1687) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 14062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 2812) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 23437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 4687) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 39062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 7812) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 65104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 13020) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 108507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 21701) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 180845 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 180845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 180845)

lemma OMA.A087707.c9_2575 (n : ℕ) (h : n % 19683 = 2575) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 2575 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 2575 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 4292 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 858) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 7154 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 1430) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 11924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 2384) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 19874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 3974) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 33124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 6624) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 55207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 11041) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 92012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 18402) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 153354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 30670) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 255590 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 255590 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 255590)

lemma OMA.A087707.c9_2737 (n : ℕ) (h : n % 19683 = 2737) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 2737 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 2737 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 4562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 912) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 7604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 1520) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 12674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 2534) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 21124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 4224) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 35207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 7041) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 58679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 11735) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 97799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 19559) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 162999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 32599) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 271665 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 271665 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 271665)

lemma OMA.A087707.c9_2764 (n : ℕ) (h : n % 19683 = 2764) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 2764 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 2764 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 4607 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 921) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 7679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 1535) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 12799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 2559) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 21332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 4266) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 35554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 7110) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 59257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 11851) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 98762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 19752) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 164604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 32920) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 274340 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 274340 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 274340)

lemma OMA.A087707.c9_2776 (n : ℕ) (h : n % 19683 = 2776) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 2776 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 2776 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 4627 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 925) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 7712 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 1542) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 12854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 2570) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 21424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 4284) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 35707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 7141) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 59512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 11902) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 99187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 19837) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 165312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 33062) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 275520 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 275520 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 275520)

lemma OMA.A087707.c9_2890 (n : ℕ) (h : n % 19683 = 2890) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 2890 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 2890 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 4817 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 963) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 8029 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 1605) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 13382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 2676) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 22304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 4460) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 37174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 7434) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 61957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 12391) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 103262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 20652) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 172104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 34420) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 286840 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 286840 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 286840)

lemma OMA.A087707.c9_2926 (n : ℕ) (h : n % 19683 = 2926) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 2926 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 2926 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 4877 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 975) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 8129 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 1625) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 13549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 2709) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 22582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 4516) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 37637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 7527) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 62729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 12545) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 104549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 20909) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 174249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 34849) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 290415 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 290415 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 290415)

lemma OMA.A087707.c9_2965 (n : ℕ) (h : n % 19683 = 2965) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 2965 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 2965 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 4942 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 988) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 8237 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 1647) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 13729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 2745) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 22882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 4576) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 38137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 7627) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 63562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 12712) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 105937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 21187) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 176562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 35312) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 294270 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 294270 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 294270)

lemma OMA.A087707.c9_3052 (n : ℕ) (h : n % 19683 = 3052) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 3052 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 3052 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 5087 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1017) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 8479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 1695) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 14132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 2826) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 23554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 4710) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 39257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 7851) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 65429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 13085) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 109049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 21809) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 181749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 36349) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 302915 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 302915 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 302915)

lemma OMA.A087707.c9_3079 (n : ℕ) (h : n % 19683 = 3079) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 3079 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 3079 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 5132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1026) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 8554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 1710) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 14257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 2851) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 23762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 4752) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 39604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 7920) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 66007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 13201) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 110012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 22002) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 183354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 36670) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 305590 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 305590 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 305590)

lemma OMA.A087707.c9_3091 (n : ℕ) (h : n % 19683 = 3091) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 3091 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 3091 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 5152 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1030) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 8587 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 1717) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 14312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 2862) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 23854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 4770) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 39757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 7951) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 66262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 13252) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 110437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 22087) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 184062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 36812) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 306770 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 306770 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 306770)

lemma OMA.A087707.c9_3241 (n : ℕ) (h : n % 19683 = 3241) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 3241 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 3241 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 5402 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1080) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 9004 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 1800) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 15007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 3001) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 25012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 5002) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 41687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 8337) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 69479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 13895) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 115799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 23159) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 192999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 38599) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 321665 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 321665 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 321665)

lemma OMA.A087707.c9_3280 (n : ℕ) (h : n % 19683 = 3280) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 3280 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 3280 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 5467 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1093) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 9112 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 1822) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 15187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 3037) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 25312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 5062) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 42187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 8437) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 70312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 14062) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 117187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 23437) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 195312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 39062) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 325520 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 325520 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 325520)

lemma OMA.A087707.c9_4195 (n : ℕ) (h : n % 19683 = 4195) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 4195 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 4195 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 6992 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1398) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 11654 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 2330) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 19424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 3884) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 32374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 6474) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 53957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 10791) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 89929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 17985) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 149882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 29976) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 249804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 49960) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 416340 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 416340 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 416340)

lemma OMA.A087707.c9_4384 (n : ℕ) (h : n % 19683 = 4384) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 4384 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 4384 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 7307 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1461) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 12179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 2435) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 20299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 4059) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 33832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 6766) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 56387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 11277) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 93979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 18795) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 156632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 31326) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 261054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 52210) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 435090 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 435090 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 435090)

lemma OMA.A087707.c9_4510 (n : ℕ) (h : n % 19683 = 4510) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 4510 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 4510 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 7517 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1503) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 12529 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 2505) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 20882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 4176) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 34804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 6960) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 58007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 11601) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 96679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 19335) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 161132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 32226) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 268554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 53710) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 447590 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 447590 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 447590)

lemma OMA.A087707.c9_4699 (n : ℕ) (h : n % 19683 = 4699) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 4699 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 4699 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 7832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1566) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 13054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 2610) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 21757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 4351) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 36262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 7252) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 60437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 12087) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 100729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 20145) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 167882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 33576) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 279804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 55960) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 466340 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 466340 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 466340)

lemma OMA.A087707.c9_5167 (n : ℕ) (h : n % 19683 = 5167) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 5167 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 5167 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 8612 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1722) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 14354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 2870) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 23924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 4784) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 39874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 7974) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 66457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 13291) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 110762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 22152) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 184604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 36920) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 307674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 61534) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 512790 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 512790 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 512790)

lemma OMA.A087707.c9_5356 (n : ℕ) (h : n % 19683 = 5356) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 5356 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 5356 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 8927 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1785) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 14879 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 2975) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 24799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 4959) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 41332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 8266) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 68887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 13777) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 114812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 22962) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 191354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 38270) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 318924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 63784) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 531540 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 531540 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 531540)

lemma OMA.A087707.c9_5482 (n : ℕ) (h : n % 19683 = 5482) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 5482 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 5482 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 9137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1827) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 15229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 3045) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 25382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 5076) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 42304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 8460) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 70507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 14101) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 117512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 23502) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 195854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 39170) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 326424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 65284) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 544040 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 544040 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 544040)

lemma OMA.A087707.c9_5671 (n : ℕ) (h : n % 19683 = 5671) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 5671 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 5671 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 9452 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1890) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 15754 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 3150) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 26257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 5251) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 43762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 8752) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 72937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 14587) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 121562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 24312) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 202604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 40520) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 337674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 67534) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 562790 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 562790 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 562790)

lemma OMA.A087707.c9_5773 (n : ℕ) (h : n % 19683 = 5773) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 5773 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 5773 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 9622 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1924) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 16037 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 3207) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 26729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 5345) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 44549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 8909) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 74249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 14849) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 123749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 24749) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 206249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 41249) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 343749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 68749) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 572915 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 572915 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 572915)

lemma OMA.A087707.c9_5962 (n : ℕ) (h : n % 19683 = 5962) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 5962 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 5962 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 9937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 1987) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 16562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 3312) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 27604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 5520) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 46007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 9201) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 76679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 15335) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 127799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 25559) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 212999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 42599) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 354999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 70999) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 591665 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 591665 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 591665)

lemma OMA.A087707.c9_6088 (n : ℕ) (h : n % 19683 = 6088) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 6088 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 6088 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 10147 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2029) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 16912 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 3382) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 28187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 5637) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 46979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 9395) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 78299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 15659) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 130499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 26099) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 217499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 43499) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 362499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 72499) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 604165 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 604165 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 604165)

lemma OMA.A087707.c9_6277 (n : ℕ) (h : n % 19683 = 6277) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 6277 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 6277 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 10462 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2092) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 17437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 3487) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 29062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 5812) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 48437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 9687) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 80729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 16145) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 134549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 26909) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 224249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 44849) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 373749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 74749) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 622915 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 622915 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 622915)

lemma OMA.A087707.c9_6625 (n : ℕ) (h : n % 19683 = 6625) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 6625 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 6625 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 11042 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2208) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 18404 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 3680) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 30674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 6134) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 51124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 10224) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 85207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 17041) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 142012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 28402) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 236687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 47337) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 394479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 78895) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 657465 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 657465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 657465)

lemma OMA.A087707.c9_6814 (n : ℕ) (h : n % 19683 = 6814) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 6814 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 6814 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 11357 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2271) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 18929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 3785) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 31549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 6309) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 52582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 10516) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 87637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 17527) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 146062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 29212) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 243437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 48687) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 405729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 81145) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 676215 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 676215 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 676215)

lemma OMA.A087707.c9_6940 (n : ℕ) (h : n % 19683 = 6940) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 6940 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 6940 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 11567 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2313) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 19279 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 3855) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 32132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 6426) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 53554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 10710) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 89257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 17851) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 148762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 29752) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 247937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 49587) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 413229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 82645) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 688715 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 688715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 688715)

lemma OMA.A087707.c9_7129 (n : ℕ) (h : n % 19683 = 7129) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 7129 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 7129 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 11882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2376) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 19804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 3960) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 33007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 6601) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 55012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 11002) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 91687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 18337) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 152812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 30562) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 254687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 50937) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 424479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 84895) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 707465 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 707465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 707465)

lemma OMA.A087707.c9_7231 (n : ℕ) (h : n % 19683 = 7231) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 7231 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 7231 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 12052 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2410) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 20087 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 4017) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 33479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 6695) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 55799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 11159) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 92999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 18599) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 154999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 30999) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 258332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 51666) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 430554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 86110) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 717590 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 717590 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 717590)

lemma OMA.A087707.c9_7420 (n : ℕ) (h : n % 19683 = 7420) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 7420 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 7420 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 12367 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2473) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 20612 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 4122) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 34354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 6870) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 57257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 11451) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 95429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 19085) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 159049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 31809) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 265082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 53016) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 441804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 88360) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 736340 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 736340 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 736340)

lemma OMA.A087707.c9_7435 (n : ℕ) (h : n % 19683 = 7435) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 7435 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 7435 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 12392 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2478) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 20654 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 4130) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 34424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 6884) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 57374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 11474) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 95624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 19124) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 159374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 31874) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 265624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 53124) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 442707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 88541) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 737845 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 737845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 737845)

lemma OMA.A087707.c9_7546 (n : ℕ) (h : n % 19683 = 7546) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 7546 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 7546 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 12577 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2515) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 20962 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 4192) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 34937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 6987) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 58229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 11645) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 97049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 19409) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 161749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 32349) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 269582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 53916) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 449304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 89860) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 748840 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 748840 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 748840)

lemma OMA.A087707.c9_7624 (n : ℕ) (h : n % 19683 = 7624) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 7624 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 7624 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 12707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2541) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 21179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 4235) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 35299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 7059) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 58832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 11766) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 98054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 19610) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 163424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 32684) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 272374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 54474) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 453957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 90791) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 756595 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 756595 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 756595)

lemma OMA.A087707.c9_7735 (n : ℕ) (h : n % 19683 = 7735) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 7735 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 7735 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 12892 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2578) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 21487 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 4297) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 35812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 7162) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 59687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 11937) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 99479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 19895) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 165799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 33159) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 276332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 55266) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 460554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 92110) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 767590 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 767590 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 767590)

lemma OMA.A087707.c9_7750 (n : ℕ) (h : n % 19683 = 7750) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 7750 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 7750 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 12917 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2583) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 21529 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 4305) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 35882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 7176) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 59804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 11960) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 99674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 19934) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 166124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 33224) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 276874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 55374) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 461457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 92291) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 769095 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 769095 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 769095)

lemma OMA.A087707.c9_7939 (n : ℕ) (h : n % 19683 = 7939) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 7939 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 7939 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 13232 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2646) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 22054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 4410) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 36757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 7351) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 61262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 12252) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 102104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 20420) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 170174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 34034) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 283624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 56724) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 472707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 94541) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 787845 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 787845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 787845)

lemma OMA.A087707.c9_8203 (n : ℕ) (h : n % 19683 = 8203) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 8203 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 8203 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 13672 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2734) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 22787 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 4557) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 37979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 7595) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 63299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 12659) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 105499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 21099) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 175832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 35166) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 293054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 58610) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 488424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 97684) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 814040 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 814040 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 814040)

lemma OMA.A087707.c9_8392 (n : ℕ) (h : n % 19683 = 8392) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 8392 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 8392 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 13987 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2797) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 23312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 4662) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 38854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 7770) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 64757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 12951) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 107929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 21585) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 179882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 35976) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 299804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 59960) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 499674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 99934) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 832790 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 832790 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 832790)

lemma OMA.A087707.c9_8518 (n : ℕ) (h : n % 19683 = 8518) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 8518 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 8518 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 14197 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2839) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 23662 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 4732) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 39437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 7887) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 65729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 13145) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 109549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 21909) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 182582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 36516) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 304304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 60860) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 507174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 101434) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 845290 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 845290 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 845290)

lemma OMA.A087707.c9_8707 (n : ℕ) (h : n % 19683 = 8707) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 8707 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 8707 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 14512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2902) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 24187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 4837) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 40312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 8062) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 67187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 13437) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 111979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 22395) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 186632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 37326) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 311054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 62210) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 518424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 103684) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 864040 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 864040 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 864040)

lemma OMA.A087707.c9_8893 (n : ℕ) (h : n % 19683 = 8893) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 8893 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 8893 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 14822 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 2964) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 24704 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 4940) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 41174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 8234) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 68624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 13724) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 114374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 22874) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 190624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 38124) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 317707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 63541) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 529512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 105902) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 882520 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 882520 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 882520)

lemma OMA.A087707.c9_9082 (n : ℕ) (h : n % 19683 = 9082) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 9082 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 9082 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 15137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3027) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 25229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 5045) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 42049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 8409) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 70082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 14016) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 116804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 23360) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 194674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 38934) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 324457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 64891) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 540762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 108152) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 901270 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 901270 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 901270)

lemma OMA.A087707.c9_9208 (n : ℕ) (h : n % 19683 = 9208) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 9208 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 9208 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 15347 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3069) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 25579 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 5115) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 42632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 8526) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 71054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 14210) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 118424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 23684) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 197374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 39474) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 328957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 65791) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 548262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 109652) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 913770 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 913770 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 913770)

lemma OMA.A087707.c9_9397 (n : ℕ) (h : n % 19683 = 9397) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 9397 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 9397 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 15662 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3132) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 26104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 5220) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 43507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 8701) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 72512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 14502) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 120854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 24170) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 201424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 40284) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 335707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 67141) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 559512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 111902) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 932520 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 932520 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 932520)

lemma OMA.A087707.c9_9661 (n : ℕ) (h : n % 19683 = 9661) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 9661 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 9661 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 16102 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3220) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 26837 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 5367) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 44729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 8945) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 74549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 14909) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 124249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 24849) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 207082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 41416) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 345137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 69027) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 575229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 115045) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 958715 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 958715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 958715)

lemma OMA.A087707.c9_9823 (n : ℕ) (h : n % 19683 = 9823) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 9823 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 9823 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 16372 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3274) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 27287 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 5457) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 45479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 9095) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 75799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 15159) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 126332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 25266) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 210554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 42110) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 350924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 70184) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 584874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 116974) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 974790 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 974790 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 974790)

lemma OMA.A087707.c9_9850 (n : ℕ) (h : n % 19683 = 9850) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 9850 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 9850 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 16417 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3283) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 27362 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 5472) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 45604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 9120) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 76007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 15201) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 126679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 25335) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 211132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 42226) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 351887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 70377) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 586479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 117295) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 977465 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 977465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 977465)

lemma OMA.A087707.c9_9865 (n : ℕ) (h : n % 19683 = 9865) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 9865 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 9865 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 16442 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3288) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 27404 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 5480) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 45674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 9134) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 76124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 15224) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 126874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 25374) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 211457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 42291) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 352429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 70485) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 587382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 117476) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 978970 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 978970 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 978970)

lemma OMA.A087707.c9_9976 (n : ℕ) (h : n % 19683 = 9976) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 9976 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 9976 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 16627 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3325) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 27712 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 5542) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 46187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 9237) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 76979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 15395) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 128299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 25659) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 213832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 42766) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 356387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 71277) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 593979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 118795) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 989965 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 989965 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 989965)

lemma OMA.A087707.c9_10012 (n : ℕ) (h : n % 19683 = 10012) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 10012 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 10012 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 16687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3337) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 27812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 5562) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 46354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 9270) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 77257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 15451) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 128762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 25752) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 214604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 42920) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 357674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 71534) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 596124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 119224) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 993540 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 993540 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 993540)

lemma OMA.A087707.c9_10054 (n : ℕ) (h : n % 19683 = 10054) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 10054 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 10054 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 16757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3351) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 27929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 5585) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 46549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 9309) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 77582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 15516) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 129304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 25860) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 215507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 43101) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 359179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 71835) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 598632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 119726) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 997720 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 997720 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 997720)

lemma OMA.A087707.c9_10138 (n : ℕ) (h : n % 19683 = 10138) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 10138 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 10138 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 16897 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3379) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 28162 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 5632) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 46937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 9387) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 78229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 15645) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 130382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 26076) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 217304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 43460) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 362174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 72434) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 603624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 120724) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1006040 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1006040 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1006040)

lemma OMA.A087707.c9_10165 (n : ℕ) (h : n % 19683 = 10165) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 10165 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 10165 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 16942 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3388) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 28237 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 5647) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 47062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 9412) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 78437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 15687) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 130729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 26145) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 217882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 43576) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 363137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 72627) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 605229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 121045) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1008715 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1008715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1008715)

lemma OMA.A087707.c9_10180 (n : ℕ) (h : n % 19683 = 10180) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 10180 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 10180 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 16967 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3393) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 28279 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 5655) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 47132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 9426) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 78554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 15710) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 130924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 26184) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 218207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 43641) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 363679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 72735) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 606132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 121226) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1010220 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1010220 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1010220)

lemma OMA.A087707.c9_10327 (n : ℕ) (h : n % 19683 = 10327) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 10327 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 10327 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 17212 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3442) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 28687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 5737) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 47812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 9562) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 79687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 15937) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 132812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 26562) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 221354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 44270) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 368924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 73784) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 614874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 122974) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1024790 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1024790 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1024790)

lemma OMA.A087707.c9_10369 (n : ℕ) (h : n % 19683 = 10369) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 10369 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 10369 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 17282 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3456) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 28804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 5760) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 48007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 9601) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 80012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 16002) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 133354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 26670) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 222257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 44451) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 370429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 74085) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 617382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 123476) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1028970 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1028970 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1028970)

lemma OMA.A087707.c9_11281 (n : ℕ) (h : n % 19683 = 11281) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11281 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11281 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 18802 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3760) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 31337 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 6267) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 52229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 10445) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 87049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 17409) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 145082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 29016) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 241804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 48360) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 403007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 80601) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 671679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 134335) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1119465 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1119465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1119465)

lemma OMA.A087707.c9_11323 (n : ℕ) (h : n % 19683 = 11323) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11323 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11323 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 18872 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3774) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 31454 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 6290) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 52424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 10484) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 87374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 17474) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 145624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 29124) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 242707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 48541) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 404512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 80902) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 674187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 134837) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1123645 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1123645 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1123645)

lemma OMA.A087707.c9_11470 (n : ℕ) (h : n % 19683 = 11470) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11470 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11470 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 19117 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3823) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 31862 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 6372) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 53104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 10620) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 88507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 17701) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 147512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 29502) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 245854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 49170) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 409757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 81951) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 682929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 136585) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1138215 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1138215 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1138215)

lemma OMA.A087707.c9_11485 (n : ℕ) (h : n % 19683 = 11485) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11485 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11485 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 19142 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3828) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 31904 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 6380) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 53174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 10634) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 88624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 17724) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 147707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 29541) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 246179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 49235) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 410299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 82059) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 683832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 136766) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1139720 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1139720 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1139720)

lemma OMA.A087707.c9_11512 (n : ℕ) (h : n % 19683 = 11512) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11512 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11512 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 19187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3837) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 31979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 6395) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 53299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 10659) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 88832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 17766) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 148054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 29610) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 246757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 49351) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 411262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 82252) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 685437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 137087) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1142395 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1142395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1142395)

lemma OMA.A087707.c9_11596 (n : ℕ) (h : n % 19683 = 11596) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11596 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11596 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 19327 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3865) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 32212 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 6442) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 53687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 10737) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 89479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 17895) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 149132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 29826) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 248554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 49710) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 414257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 82851) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 690429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 138085) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1150715 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1150715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1150715)

lemma OMA.A087707.c9_11638 (n : ℕ) (h : n % 19683 = 11638) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11638 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11638 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 19397 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3879) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 32329 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 6465) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 53882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 10776) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 89804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 17960) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 149674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 29934) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 249457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 49891) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 415762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 83152) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 692937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 138587) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1154895 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1154895 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1154895)

lemma OMA.A087707.c9_11674 (n : ℕ) (h : n % 19683 = 11674) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11674 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11674 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 19457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3891) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 32429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 6485) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 54049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 10809) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 90082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 18016) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 150137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 30027) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 250229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 50045) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 417049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 83409) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 695082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 139016) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1158470 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1158470 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1158470)

lemma OMA.A087707.c9_11785 (n : ℕ) (h : n % 19683 = 11785) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11785 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11785 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 19642 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3928) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 32737 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 6547) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 54562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 10912) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 90937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 18187) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 151562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 30312) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 252604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 50520) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 421007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 84201) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 701679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 140335) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1169465 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1169465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1169465)

lemma OMA.A087707.c9_11800 (n : ℕ) (h : n % 19683 = 11800) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11800 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11800 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 19667 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3933) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 32779 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 6555) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 54632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 10926) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 91054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 18210) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 151757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 30351) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 252929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 50585) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 421549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 84309) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 702582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 140516) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1170970 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1170970 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1170970)

lemma OMA.A087707.c9_11827 (n : ℕ) (h : n % 19683 = 11827) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11827 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11827 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 19712 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3942) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 32854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 6570) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 54757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 10951) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 91262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 18252) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 152104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 30420) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 253507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 50701) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 422512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 84502) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 704187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 140837) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1173645 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1173645 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1173645)

lemma OMA.A087707.c9_11989 (n : ℕ) (h : n % 19683 = 11989) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 11989 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 11989 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 19982 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 3996) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 33304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 6660) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 55507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 11101) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 92512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 18502) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 154187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 30837) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 256979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 51395) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 428299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 85659) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 713832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 142766) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1189720 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1189720 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1189720)

lemma OMA.A087707.c9_12253 (n : ℕ) (h : n % 19683 = 12253) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 12253 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 12253 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 20422 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4084) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 34037 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 6807) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 56729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 11345) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 94549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 18909) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 157582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 31516) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 262637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 52527) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 437729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 87545) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 729549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 145909) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1215915 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1215915 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1215915)

lemma OMA.A087707.c9_12442 (n : ℕ) (h : n % 19683 = 12442) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 12442 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 12442 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 20737 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4147) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 34562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 6912) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 57604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 11520) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 96007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 19201) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 160012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 32002) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 266687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 53337) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 444479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 88895) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 740799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 148159) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1234665 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1234665 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1234665)

lemma OMA.A087707.c9_12568 (n : ℕ) (h : n % 19683 = 12568) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 12568 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 12568 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 20947 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4189) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 34912 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 6982) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 58187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 11637) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 96979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 19395) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 161632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 32326) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 269387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 53877) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 448979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 89795) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 748299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 149659) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1247165 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1247165 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1247165)

lemma OMA.A087707.c9_12757 (n : ℕ) (h : n % 19683 = 12757) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 12757 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 12757 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 21262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4252) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 35437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 7087) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 59062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 11812) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 98437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 19687) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 164062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 32812) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 273437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 54687) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 455729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 91145) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 759549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 151909) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1265915 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1265915 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1265915)

lemma OMA.A087707.c9_12943 (n : ℕ) (h : n % 19683 = 12943) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 12943 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 12943 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 21572 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4314) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 35954 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 7190) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 59924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 11984) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 99874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 19974) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 166457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 33291) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 277429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 55485) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 462382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 92476) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 770637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 154127) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1284395 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1284395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1284395)

lemma OMA.A087707.c9_13132 (n : ℕ) (h : n % 19683 = 13132) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 13132 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 13132 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 21887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4377) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 36479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 7295) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 60799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 12159) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 101332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 20266) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 168887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 33777) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 281479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 56295) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 469132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 93826) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 781887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 156377) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1303145 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1303145 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1303145)

lemma OMA.A087707.c9_13258 (n : ℕ) (h : n % 19683 = 13258) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 13258 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 13258 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 22097 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4419) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 36829 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 7365) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 61382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 12276) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 102304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 20460) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 170507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 34101) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 284179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 56835) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 473632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 94726) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 789387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 157877) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1315645 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1315645 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1315645)

lemma OMA.A087707.c9_13447 (n : ℕ) (h : n % 19683 = 13447) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 13447 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 13447 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 22412 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4482) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 37354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 7470) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 62257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 12451) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 103762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 20752) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 172937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 34587) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 288229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 57645) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 480382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 96076) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 800637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 160127) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1334395 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1334395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1334395)

lemma OMA.A087707.c9_13711 (n : ℕ) (h : n % 19683 = 13711) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 13711 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 13711 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 22852 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4570) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 38087 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 7617) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 63479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 12695) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 105799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 21159) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 176332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 35266) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 293887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 58777) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 489812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 97962) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 816354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 163270) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1360590 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1360590 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1360590)

lemma OMA.A087707.c9_13900 (n : ℕ) (h : n % 19683 = 13900) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 13900 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 13900 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 23167 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4633) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 38612 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 7722) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 64354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 12870) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 107257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 21451) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 178762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 35752) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 297937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 59587) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 496562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 99312) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 827604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 165520) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1379340 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1379340 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1379340)

lemma OMA.A087707.c9_13915 (n : ℕ) (h : n % 19683 = 13915) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 13915 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 13915 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 23192 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4638) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 38654 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 7730) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 64424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 12884) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 107374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 21474) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 178957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 35791) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 298262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 59652) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 497104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 99420) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 828507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 165701) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1380845 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1380845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1380845)

lemma OMA.A087707.c9_14026 (n : ℕ) (h : n % 19683 = 14026) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 14026 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 14026 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 23377 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4675) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 38962 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 7792) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 64937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 12987) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 108229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 21645) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 180382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 36076) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 300637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 60127) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 501062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 100212) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 835104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 167020) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1391840 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1391840 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1391840)

lemma OMA.A087707.c9_14104 (n : ℕ) (h : n % 19683 = 14104) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 14104 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 14104 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 23507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4701) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 39179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 7835) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 65299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 13059) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 108832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 21766) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 181387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 36277) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 302312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 60462) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 503854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 100770) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 839757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 167951) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1399595 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1399595 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1399595)

lemma OMA.A087707.c9_14215 (n : ℕ) (h : n % 19683 = 14215) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 14215 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 14215 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 23692 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4738) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 39487 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 7897) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 65812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 13162) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 109687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 21937) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 182812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 36562) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 304687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 60937) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 507812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 101562) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 846354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 169270) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1410590 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1410590 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1410590)

lemma OMA.A087707.c9_14230 (n : ℕ) (h : n % 19683 = 14230) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 14230 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 14230 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 23717 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4743) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 39529 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 7905) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 65882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 13176) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 109804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 21960) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 183007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 36601) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 305012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 61002) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 508354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 101670) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 847257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 169451) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1412095 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1412095 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1412095)

lemma OMA.A087707.c9_14419 (n : ℕ) (h : n % 19683 = 14419) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 14419 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 14419 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 24032 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4806) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 40054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 8010) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 66757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 13351) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 111262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 22252) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 185437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 37087) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 309062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 61812) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 515104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 103020) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 858507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 171701) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1430845 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1430845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1430845)

lemma OMA.A087707.c9_14521 (n : ℕ) (h : n % 19683 = 14521) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 14521 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 14521 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 24202 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4840) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 40337 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 8067) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 67229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 13445) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 112049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 22409) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 186749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 37349) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 311249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 62249) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 518749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 103749) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 864582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 172916) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1440970 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1440970 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1440970)

lemma OMA.A087707.c9_14710 (n : ℕ) (h : n % 19683 = 14710) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 14710 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 14710 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 24517 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4903) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 40862 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 8172) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 68104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 13620) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 113507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 22701) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 189179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 37835) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 315299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 63059) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 525499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 105099) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 875832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 175166) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1459720 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1459720 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1459720)

lemma OMA.A087707.c9_14836 (n : ℕ) (h : n % 19683 = 14836) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 14836 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 14836 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 24727 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 4945) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 41212 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 8242) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 68687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 13737) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 114479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 22895) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 190799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 38159) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 317999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 63599) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 529999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 105999) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 883332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 176666) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1472220 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1472220 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1472220)

lemma OMA.A087707.c9_15025 (n : ℕ) (h : n % 19683 = 15025) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 15025 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 15025 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 25042 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5008) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 41737 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 8347) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 69562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 13912) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 115937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 23187) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 193229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 38645) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 322049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 64409) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 536749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 107349) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 894582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 178916) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1490970 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1490970 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1490970)

lemma OMA.A087707.c9_15373 (n : ℕ) (h : n % 19683 = 15373) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 15373 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 15373 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 25622 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5124) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 42704 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 8540) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 71174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 14234) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 118624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 23724) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 197707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 39541) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 329512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 65902) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 549187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 109837) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 915312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 183062) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1525520 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1525520 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1525520)

lemma OMA.A087707.c9_15562 (n : ℕ) (h : n % 19683 = 15562) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 15562 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 15562 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 25937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5187) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 43229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 8645) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 72049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 14409) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 120082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 24016) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 200137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 40027) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 333562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 66712) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 555937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 111187) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 926562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 185312) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1544270 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1544270 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1544270)

lemma OMA.A087707.c9_15688 (n : ℕ) (h : n % 19683 = 15688) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 15688 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 15688 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 26147 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5229) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 43579 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 8715) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 72632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 14526) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 121054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 24210) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 201757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 40351) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 336262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 67252) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 560437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 112087) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 934062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 186812) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1556770 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1556770 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1556770)

lemma OMA.A087707.c9_15877 (n : ℕ) (h : n % 19683 = 15877) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 15877 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 15877 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 26462 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5292) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 44104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 8820) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 73507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 14701) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 122512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 24502) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 204187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 40837) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 340312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 68062) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 567187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 113437) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 945312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 189062) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1575520 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1575520 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1575520)

lemma OMA.A087707.c9_15979 (n : ℕ) (h : n % 19683 = 15979) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 15979 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 15979 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 26632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5326) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 44387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 8877) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 73979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 14795) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 123299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 24659) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 205499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 41099) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 342499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 68499) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 570832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 114166) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 951387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 190277) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1585645 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1585645 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1585645)

lemma OMA.A087707.c9_16168 (n : ℕ) (h : n % 19683 = 16168) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 16168 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 16168 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 26947 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5389) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 44912 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 8982) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 74854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 14970) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 124757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 24951) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 207929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 41585) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 346549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 69309) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 577582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 115516) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 962637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 192527) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1604395 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1604395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1604395)

lemma OMA.A087707.c9_16294 (n : ℕ) (h : n % 19683 = 16294) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 16294 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 16294 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 27157 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5431) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 45262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 9052) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 75437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 15087) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 125729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 25145) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 209549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 41909) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 349249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 69849) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 582082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 116416) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 970137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 194027) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1616895 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1616895 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1616895)

lemma OMA.A087707.c9_16483 (n : ℕ) (h : n % 19683 = 16483) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 16483 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 16483 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 27472 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5494) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 45787 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 9157) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 76312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 15262) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 127187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 25437) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 211979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 42395) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 353299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 70659) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 588832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 117766) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 981387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 196277) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1635645 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1635645 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1635645)

lemma OMA.A087707.c9_16951 (n : ℕ) (h : n % 19683 = 16951) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 16951 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 16951 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 28252 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5650) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 47087 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 9417) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 78479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 15695) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 130799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 26159) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 217999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 43599) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 363332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 72666) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 605554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 121110) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1009257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 201851) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1682095 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1682095 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1682095)

lemma OMA.A087707.c9_17140 (n : ℕ) (h : n % 19683 = 17140) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 17140 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 17140 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 28567 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5713) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 47612 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 9522) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 79354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 15870) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 132257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 26451) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 220429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 44085) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 367382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 73476) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 612304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 122460) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1020507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 204101) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1700845 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1700845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1700845)

lemma OMA.A087707.c9_17266 (n : ℕ) (h : n % 19683 = 17266) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 17266 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 17266 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 28777 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5755) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 47962 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 9592) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 79937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 15987) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 133229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 26645) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 222049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 44409) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 370082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 74016) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 616804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 123360) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1028007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 205601) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1713345 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1713345 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1713345)

lemma OMA.A087707.c9_17455 (n : ℕ) (h : n % 19683 = 17455) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 17455 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 17455 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 29092 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 5818) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 48487 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 9697) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 80812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 16162) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 134687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 26937) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 224479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 44895) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 374132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 74826) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 623554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 124710) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1039257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 207851) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1732095 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1732095 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1732095)

lemma OMA.A087707.c9_18370 (n : ℕ) (h : n % 19683 = 18370) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18370 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18370 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 30617 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6123) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 51029 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 10205) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 85049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 17009) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 141749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 28349) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 236249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 47249) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 393749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 78749) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 656249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 131249) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1093749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 218749) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1822915 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1822915 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1822915)

lemma OMA.A087707.c9_18409 (n : ℕ) (h : n % 19683 = 18409) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18409 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18409 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 30682 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6136) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 51137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 10227) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 85229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 17045) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 142049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 28409) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 236749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 47349) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 394582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 78916) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 657637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 131527) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1096062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 219212) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1826770 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1826770 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1826770)

lemma OMA.A087707.c9_18559 (n : ℕ) (h : n % 19683 = 18559) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18559 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18559 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 30932 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6186) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 51554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 10310) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 85924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 17184) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 143207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 28641) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 238679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 47735) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 397799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 79559) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 662999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 132599) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1104999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 220999) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1841665 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1841665 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1841665)

lemma OMA.A087707.c9_18571 (n : ℕ) (h : n % 19683 = 18571) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18571 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18571 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 30952 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6190) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 51587 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 10317) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 85979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 17195) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 143299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 28659) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 238832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 47766) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 398054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 79610) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 663424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 132684) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1105707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 221141) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1842845 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1842845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1842845)

lemma OMA.A087707.c9_18598 (n : ℕ) (h : n % 19683 = 18598) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18598 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18598 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 30997 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6199) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 51662 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 10332) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 86104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 17220) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 143507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 28701) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 239179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 47835) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 398632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 79726) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 664387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 132877) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1107312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 221462) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1845520 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1845520 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1845520)

lemma OMA.A087707.c9_18685 (n : ℕ) (h : n % 19683 = 18685) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18685 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18685 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 31142 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6228) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 51904 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 10380) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 86507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 17301) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 144179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 28835) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 240299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 48059) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 400499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 80099) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 667499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 133499) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1112499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 222499) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1854165 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1854165 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1854165)

lemma OMA.A087707.c9_18724 (n : ℕ) (h : n % 19683 = 18724) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18724 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18724 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 31207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6241) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 52012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 10402) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 86687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 17337) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 144479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 28895) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 240799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 48159) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 401332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 80266) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 668887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 133777) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1114812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 222962) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1858020 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1858020 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1858020)

lemma OMA.A087707.c9_18760 (n : ℕ) (h : n % 19683 = 18760) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18760 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18760 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 31267 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6253) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 52112 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 10422) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 86854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 18225 * q + 17370) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 144757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 28951) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 241262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 48252) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 402104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 80420) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 670174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 134034) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1116957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 223391) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1861595 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1861595 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1861595)

lemma OMA.A087707.c9_18874 (n : ℕ) (h : n % 19683 = 18874) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18874 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18874 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 31457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6291) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 52429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 10935 * q + 10485) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 87382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 17476) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 145637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 29127) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 242729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 48545) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 404549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 80909) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 674249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 134849) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1123749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st2 (w := 234375 * q + 224749) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1872915 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1872915 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1872915)

lemma OMA.A087707.c9_18886 (n : ℕ) (h : n % 19683 = 18886) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18886 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18886 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 31477 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6295) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 52462 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 10492) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 87437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 17487) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 145729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 30375 * q + 29145) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 242882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 48576) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 404804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 80960) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 674674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 134934) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1124457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 224891) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1874095 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1874095 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1874095)

lemma OMA.A087707.c9_18913 (n : ℕ) (h : n % 19683 = 18913) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 18913 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 18913 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 31522 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6304) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 52537 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 10507) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 87562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 17512) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 145937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 29187) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 243229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 50625 * q + 48645) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 405382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 84375 * q + 81076) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 675637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 140625 * q + 135127) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1126062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 225212) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1876770 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1876770 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1876770)

lemma OMA.A087707.c9_19075 (n : ℕ) (h : n % 19683 = 19075) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 19683 * q + 19075 := ⟨n / 19683, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((19683 * q + 19075 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((32805 * q + 31792 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 6561 * q + 6358) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((54675 * q + 52987 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 10935 * q + 10597) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((91125 * q + 88312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 18225 * q + 17662) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((151875 * q + 147187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 30375 * q + 29437) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((253125 * q + 245312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 50625 * q + 49062) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((421875 * q + 408854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 84375 * q + 81770) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((703125 * q + 681424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 140625 * q + 136284) (by push_cast; ring)]; push_cast; ring
  have e9 : OMA.S_oeis_a087707.f^[9] (n : ℚ) = 5 / 3 * ((1171875 * q + 1135707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e8, OMA.A087707.st1 (w := 234375 * q + 227141) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[9] (n : ℚ) = ((1953125 * q + 1892845 : ℕ) : ℚ) := by rw [e9]; push_cast; ring
  refine ⟨9, by rw [ef]; generalize (1953125 * q + 1892845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 1953125 * q + 1892845)

theorem OMA.solution : OMA.R_oeis_a087707_R1_H1_R2.H3 := by
  intro n _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.A087707.c9_145 n h
  · exact OMA.A087707.c9_334 n h
  · exact OMA.A087707.c9_346 n h
  · exact OMA.A087707.c9_460 n h
  · exact OMA.A087707.c9_535 n h
  · exact OMA.A087707.c9_649 n h
  · exact OMA.A087707.c9_661 n h
  · exact OMA.A087707.c9_850 n h
  · exact OMA.A087707.c9_1117 n h
  · exact OMA.A087707.c9_1306 n h
  · exact OMA.A087707.c9_1318 n h
  · exact OMA.A087707.c9_1432 n h
  · exact OMA.A087707.c9_1507 n h
  · exact OMA.A087707.c9_1621 n h
  · exact OMA.A087707.c9_1633 n h
  · exact OMA.A087707.c9_1822 n h
  · exact OMA.A087707.c9_2575 n h
  · exact OMA.A087707.c9_2737 n h
  · exact OMA.A087707.c9_2764 n h
  · exact OMA.A087707.c9_2776 n h
  · exact OMA.A087707.c9_2890 n h
  · exact OMA.A087707.c9_2926 n h
  · exact OMA.A087707.c9_2965 n h
  · exact OMA.A087707.c9_3052 n h
  · exact OMA.A087707.c9_3079 n h
  · exact OMA.A087707.c9_3091 n h
  · exact OMA.A087707.c9_3241 n h
  · exact OMA.A087707.c9_3280 n h
  · exact OMA.A087707.c9_4195 n h
  · exact OMA.A087707.c9_4384 n h
  · exact OMA.A087707.c9_4510 n h
  · exact OMA.A087707.c9_4699 n h
  · exact OMA.A087707.c9_5167 n h
  · exact OMA.A087707.c9_5356 n h
  · exact OMA.A087707.c9_5482 n h
  · exact OMA.A087707.c9_5671 n h
  · exact OMA.A087707.c9_5773 n h
  · exact OMA.A087707.c9_5962 n h
  · exact OMA.A087707.c9_6088 n h
  · exact OMA.A087707.c9_6277 n h
  · exact OMA.A087707.c9_6625 n h
  · exact OMA.A087707.c9_6814 n h
  · exact OMA.A087707.c9_6940 n h
  · exact OMA.A087707.c9_7129 n h
  · exact OMA.A087707.c9_7231 n h
  · exact OMA.A087707.c9_7420 n h
  · exact OMA.A087707.c9_7435 n h
  · exact OMA.A087707.c9_7546 n h
  · exact OMA.A087707.c9_7624 n h
  · exact OMA.A087707.c9_7735 n h
  · exact OMA.A087707.c9_7750 n h
  · exact OMA.A087707.c9_7939 n h
  · exact OMA.A087707.c9_8203 n h
  · exact OMA.A087707.c9_8392 n h
  · exact OMA.A087707.c9_8518 n h
  · exact OMA.A087707.c9_8707 n h
  · exact OMA.A087707.c9_8893 n h
  · exact OMA.A087707.c9_9082 n h
  · exact OMA.A087707.c9_9208 n h
  · exact OMA.A087707.c9_9397 n h
  · exact OMA.A087707.c9_9661 n h
  · exact OMA.A087707.c9_9823 n h
  · exact OMA.A087707.c9_9850 n h
  · exact OMA.A087707.c9_9865 n h
  · exact OMA.A087707.c9_9976 n h
  · exact OMA.A087707.c9_10012 n h
  · exact OMA.A087707.c9_10054 n h
  · exact OMA.A087707.c9_10138 n h
  · exact OMA.A087707.c9_10165 n h
  · exact OMA.A087707.c9_10180 n h
  · exact OMA.A087707.c9_10327 n h
  · exact OMA.A087707.c9_10369 n h
  · exact OMA.A087707.c9_11281 n h
  · exact OMA.A087707.c9_11323 n h
  · exact OMA.A087707.c9_11470 n h
  · exact OMA.A087707.c9_11485 n h
  · exact OMA.A087707.c9_11512 n h
  · exact OMA.A087707.c9_11596 n h
  · exact OMA.A087707.c9_11638 n h
  · exact OMA.A087707.c9_11674 n h
  · exact OMA.A087707.c9_11785 n h
  · exact OMA.A087707.c9_11800 n h
  · exact OMA.A087707.c9_11827 n h
  · exact OMA.A087707.c9_11989 n h
  · exact OMA.A087707.c9_12253 n h
  · exact OMA.A087707.c9_12442 n h
  · exact OMA.A087707.c9_12568 n h
  · exact OMA.A087707.c9_12757 n h
  · exact OMA.A087707.c9_12943 n h
  · exact OMA.A087707.c9_13132 n h
  · exact OMA.A087707.c9_13258 n h
  · exact OMA.A087707.c9_13447 n h
  · exact OMA.A087707.c9_13711 n h
  · exact OMA.A087707.c9_13900 n h
  · exact OMA.A087707.c9_13915 n h
  · exact OMA.A087707.c9_14026 n h
  · exact OMA.A087707.c9_14104 n h
  · exact OMA.A087707.c9_14215 n h
  · exact OMA.A087707.c9_14230 n h
  · exact OMA.A087707.c9_14419 n h
  · exact OMA.A087707.c9_14521 n h
  · exact OMA.A087707.c9_14710 n h
  · exact OMA.A087707.c9_14836 n h
  · exact OMA.A087707.c9_15025 n h
  · exact OMA.A087707.c9_15373 n h
  · exact OMA.A087707.c9_15562 n h
  · exact OMA.A087707.c9_15688 n h
  · exact OMA.A087707.c9_15877 n h
  · exact OMA.A087707.c9_15979 n h
  · exact OMA.A087707.c9_16168 n h
  · exact OMA.A087707.c9_16294 n h
  · exact OMA.A087707.c9_16483 n h
  · exact OMA.A087707.c9_16951 n h
  · exact OMA.A087707.c9_17140 n h
  · exact OMA.A087707.c9_17266 n h
  · exact OMA.A087707.c9_17455 n h
  · exact OMA.A087707.c9_18370 n h
  · exact OMA.A087707.c9_18409 n h
  · exact OMA.A087707.c9_18559 n h
  · exact OMA.A087707.c9_18571 n h
  · exact OMA.A087707.c9_18598 n h
  · exact OMA.A087707.c9_18685 n h
  · exact OMA.A087707.c9_18724 n h
  · exact OMA.A087707.c9_18760 n h
  · exact OMA.A087707.c9_18874 n h
  · exact OMA.A087707.c9_18886 n h
  · exact OMA.A087707.c9_18913 n h
  · exact OMA.A087707.c9_19075 n h
