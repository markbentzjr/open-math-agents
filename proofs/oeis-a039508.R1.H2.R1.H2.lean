import OMAReductions.R_oeis_a039508_R1_H2_R1
import Mathlib

/-! Stopping-time certificates for the `3x + 5` map on the classes `x = 2^j q + r`. -/

lemma OMA.A039508.sE {v w : ℕ} (h : v = 2 * w) : OMA.S_oeis_a039508.T v = w := by
  subst h; unfold OMA.S_oeis_a039508.T; rw [if_pos (by omega)]; omega

lemma OMA.A039508.sO {v w : ℕ} (h : v = 2 * w + 1) : OMA.S_oeis_a039508.T v = 3 * v + 5 := by
  subst h; unfold OMA.S_oeis_a039508.T; rw [if_neg (by omega)]


lemma OMA.A039508.c13_27 (x : ℕ) (h : x % 8192 = 27) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 27 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 27 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 86 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 27) (w := 4096 * q + 13) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 43 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 86) (w := 12288 * q + 43) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 134 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 43) (w := 6144 * q + 21) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 67 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 134) (w := 18432 * q + 67) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 206 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 67) (w := 9216 * q + 33) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 103 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 206) (w := 27648 * q + 103) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 314 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 103) (w := 13824 * q + 51) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 157 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 314) (w := 41472 * q + 157) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 476 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 157) (w := 20736 * q + 78) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 238 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 476) (w := 62208 * q + 238) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 119 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 238) (w := 31104 * q + 119) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 362 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 119) (w := 15552 * q + 59) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 181 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 362) (w := 46656 * q + 181) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 548 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 181) (w := 23328 * q + 90) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 274 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 548) (w := 69984 * q + 274) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 137 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 274) (w := 34992 * q + 137) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 416 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 137) (w := 17496 * q + 68) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 208 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 416) (w := 52488 * q + 208) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 104 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 208) (w := 26244 * q + 104) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 52 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 104) (w := 13122 * q + 52) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 26 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 52) (w := 6561 * q + 26) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_59 (x : ℕ) (h : x % 8192 = 59) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 59 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 59 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 182 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 59) (w := 4096 * q + 29) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 91 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 182) (w := 12288 * q + 91) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 278 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 91) (w := 6144 * q + 45) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 139 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 278) (w := 18432 * q + 139) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 422 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 139) (w := 9216 * q + 69) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 211 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 422) (w := 27648 * q + 211) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 638 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 211) (w := 13824 * q + 105) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 319 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 638) (w := 41472 * q + 319) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 962 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 319) (w := 20736 * q + 159) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 481 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 962) (w := 62208 * q + 481) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 1448 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 481) (w := 31104 * q + 240) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 724 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 1448) (w := 93312 * q + 724) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 362 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 724) (w := 46656 * q + 362) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 181 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 362) (w := 23328 * q + 181) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 548 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 181) (w := 11664 * q + 90) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 274 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 548) (w := 34992 * q + 274) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 137 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 274) (w := 17496 * q + 137) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 416 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 137) (w := 8748 * q + 68) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 208 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 416) (w := 26244 * q + 208) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 104 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 208) (w := 13122 * q + 104) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 52 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 104) (w := 6561 * q + 52) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_199 (x : ℕ) (h : x % 8192 = 199) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 199 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 199 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 602 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 199) (w := 4096 * q + 99) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 301 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 602) (w := 12288 * q + 301) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 908 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 301) (w := 6144 * q + 150) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 454 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 908) (w := 18432 * q + 454) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 227 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 454) (w := 9216 * q + 227) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 686 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 227) (w := 4608 * q + 113) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 343 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 686) (w := 13824 * q + 343) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 1034 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 343) (w := 6912 * q + 171) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 517 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 1034) (w := 20736 * q + 517) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 1556 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 517) (w := 10368 * q + 258) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 778 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 1556) (w := 31104 * q + 778) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 389 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 778) (w := 15552 * q + 389) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 1172 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 389) (w := 7776 * q + 194) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 586 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 1172) (w := 23328 * q + 586) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 293 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 586) (w := 11664 * q + 293) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 884 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 293) (w := 5832 * q + 146) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 442 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 884) (w := 17496 * q + 442) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 221 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 442) (w := 8748 * q + 221) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 668 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 221) (w := 4374 * q + 110) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 334 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 668) (w := 13122 * q + 334) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 167 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 334) (w := 6561 * q + 167) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_267 (x : ℕ) (h : x % 8192 = 267) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 267 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 267 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 806 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 267) (w := 4096 * q + 133) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 403 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 806) (w := 12288 * q + 403) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 1214 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 403) (w := 6144 * q + 201) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 607 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 1214) (w := 18432 * q + 607) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 1826 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 607) (w := 9216 * q + 303) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 913 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 1826) (w := 27648 * q + 913) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 2744 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 913) (w := 13824 * q + 456) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 1372 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 2744) (w := 41472 * q + 1372) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 686 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 1372) (w := 20736 * q + 686) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 343 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 686) (w := 10368 * q + 343) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 1034 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 343) (w := 5184 * q + 171) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 517 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 1034) (w := 15552 * q + 517) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 1556 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 517) (w := 7776 * q + 258) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 778 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 1556) (w := 23328 * q + 778) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 389 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 778) (w := 11664 * q + 389) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 1172 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 389) (w := 5832 * q + 194) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 586 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 1172) (w := 17496 * q + 586) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 293 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 586) (w := 8748 * q + 293) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 884 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 293) (w := 4374 * q + 146) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 442 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 884) (w := 13122 * q + 442) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 221 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 442) (w := 6561 * q + 221) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_387 (x : ℕ) (h : x % 8192 = 387) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 387 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 387 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 1166 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 387) (w := 4096 * q + 193) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 583 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 1166) (w := 12288 * q + 583) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 1754 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 583) (w := 6144 * q + 291) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 877 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 1754) (w := 18432 * q + 877) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 2636 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 877) (w := 9216 * q + 438) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 1318 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 2636) (w := 27648 * q + 1318) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 659 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 1318) (w := 13824 * q + 659) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 1982 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 659) (w := 6912 * q + 329) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 991 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 1982) (w := 20736 * q + 991) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 2978 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 991) (w := 10368 * q + 495) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 1489 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 2978) (w := 31104 * q + 1489) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 4472 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 1489) (w := 15552 * q + 744) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 2236 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 4472) (w := 46656 * q + 2236) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 1118 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 2236) (w := 23328 * q + 1118) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 559 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 1118) (w := 11664 * q + 559) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 1682 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 559) (w := 5832 * q + 279) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 841 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 1682) (w := 17496 * q + 841) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 2528 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 841) (w := 8748 * q + 420) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 1264 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 2528) (w := 26244 * q + 1264) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 632 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 1264) (w := 13122 * q + 632) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 316 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 632) (w := 6561 * q + 316) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_443 (x : ℕ) (h : x % 8192 = 443) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 443 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 443 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 1334 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 443) (w := 4096 * q + 221) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 667 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 1334) (w := 12288 * q + 667) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 2006 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 667) (w := 6144 * q + 333) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 1003 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 2006) (w := 18432 * q + 1003) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 3014 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 1003) (w := 9216 * q + 501) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 1507 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 3014) (w := 27648 * q + 1507) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 4526 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 1507) (w := 13824 * q + 753) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 2263 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 4526) (w := 41472 * q + 2263) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 6794 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 2263) (w := 20736 * q + 1131) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 3397 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 6794) (w := 62208 * q + 3397) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 10196 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 3397) (w := 31104 * q + 1698) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 5098 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 10196) (w := 93312 * q + 5098) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 2549 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 5098) (w := 46656 * q + 2549) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 7652 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 2549) (w := 23328 * q + 1274) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 3826 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 7652) (w := 69984 * q + 3826) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 1913 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 3826) (w := 34992 * q + 1913) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 5744 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 1913) (w := 17496 * q + 956) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 2872 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 5744) (w := 52488 * q + 2872) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 1436 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 2872) (w := 26244 * q + 1436) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 718 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 1436) (w := 13122 * q + 718) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 359 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 718) (w := 6561 * q + 359) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_539 (x : ℕ) (h : x % 8192 = 539) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 539 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 539 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 1622 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 539) (w := 4096 * q + 269) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 811 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 1622) (w := 12288 * q + 811) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 2438 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 811) (w := 6144 * q + 405) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 1219 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 2438) (w := 18432 * q + 1219) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 3662 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 1219) (w := 9216 * q + 609) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 1831 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 3662) (w := 27648 * q + 1831) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 5498 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 1831) (w := 13824 * q + 915) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 2749 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 5498) (w := 41472 * q + 2749) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 8252 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 2749) (w := 20736 * q + 1374) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 4126 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 8252) (w := 62208 * q + 4126) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 2063 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 4126) (w := 31104 * q + 2063) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 6194 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 2063) (w := 15552 * q + 1031) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 3097 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 6194) (w := 46656 * q + 3097) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 9296 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 3097) (w := 23328 * q + 1548) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 4648 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 9296) (w := 69984 * q + 4648) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 2324 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 4648) (w := 34992 * q + 2324) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 1162 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 2324) (w := 17496 * q + 1162) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 581 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 1162) (w := 8748 * q + 581) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 1748 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 581) (w := 4374 * q + 290) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 874 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 1748) (w := 13122 * q + 874) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 437 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 874) (w := 6561 * q + 437) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_891 (x : ℕ) (h : x % 8192 = 891) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 891 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 891 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 2678 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 891) (w := 4096 * q + 445) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 1339 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 2678) (w := 12288 * q + 1339) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 4022 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 1339) (w := 6144 * q + 669) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 2011 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 4022) (w := 18432 * q + 2011) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 6038 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 2011) (w := 9216 * q + 1005) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 3019 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 6038) (w := 27648 * q + 3019) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 9062 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 3019) (w := 13824 * q + 1509) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 4531 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 9062) (w := 41472 * q + 4531) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 13598 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 4531) (w := 20736 * q + 2265) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 6799 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 13598) (w := 62208 * q + 6799) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 20402 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 6799) (w := 31104 * q + 3399) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 10201 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 20402) (w := 93312 * q + 10201) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 279936 * q + 30608 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 93312 * q + 10201) (w := 46656 * q + 5100) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 15304 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 279936 * q + 30608) (w := 139968 * q + 15304) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 7652 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 15304) (w := 69984 * q + 7652) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 3826 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 7652) (w := 34992 * q + 3826) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 1913 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 3826) (w := 17496 * q + 1913) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 5744 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 1913) (w := 8748 * q + 956) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 2872 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 5744) (w := 26244 * q + 2872) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 1436 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 2872) (w := 13122 * q + 1436) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 718 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 1436) (w := 6561 * q + 718) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_939 (x : ℕ) (h : x % 8192 = 939) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 939 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 939 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 2822 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 939) (w := 4096 * q + 469) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 1411 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 2822) (w := 12288 * q + 1411) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 4238 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 1411) (w := 6144 * q + 705) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 2119 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 4238) (w := 18432 * q + 2119) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 6362 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 2119) (w := 9216 * q + 1059) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 3181 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 6362) (w := 27648 * q + 3181) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 9548 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 3181) (w := 13824 * q + 1590) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 4774 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 9548) (w := 41472 * q + 4774) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 2387 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 4774) (w := 20736 * q + 2387) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 7166 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 2387) (w := 10368 * q + 1193) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 3583 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 7166) (w := 31104 * q + 3583) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 10754 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 3583) (w := 15552 * q + 1791) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 5377 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 10754) (w := 46656 * q + 5377) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 16136 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 5377) (w := 23328 * q + 2688) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 8068 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 16136) (w := 69984 * q + 8068) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 4034 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 8068) (w := 34992 * q + 4034) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 2017 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 4034) (w := 17496 * q + 2017) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 6056 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 2017) (w := 8748 * q + 1008) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 3028 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 6056) (w := 26244 * q + 3028) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 1514 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 3028) (w := 13122 * q + 1514) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 757 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 1514) (w := 6561 * q + 757) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_955 (x : ℕ) (h : x % 8192 = 955) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 955 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 955 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 2870 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 955) (w := 4096 * q + 477) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 1435 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 2870) (w := 12288 * q + 1435) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 4310 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 1435) (w := 6144 * q + 717) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 2155 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 4310) (w := 18432 * q + 2155) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 6470 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 2155) (w := 9216 * q + 1077) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 3235 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 6470) (w := 27648 * q + 3235) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 9710 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 3235) (w := 13824 * q + 1617) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 4855 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 9710) (w := 41472 * q + 4855) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 14570 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 4855) (w := 20736 * q + 2427) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 7285 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 14570) (w := 62208 * q + 7285) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 21860 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 7285) (w := 31104 * q + 3642) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 10930 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 21860) (w := 93312 * q + 10930) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 5465 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 10930) (w := 46656 * q + 5465) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 16400 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 5465) (w := 23328 * q + 2732) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 8200 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 16400) (w := 69984 * q + 8200) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 4100 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 8200) (w := 34992 * q + 4100) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 2050 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 4100) (w := 17496 * q + 2050) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 1025 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 2050) (w := 8748 * q + 1025) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 3080 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 1025) (w := 4374 * q + 512) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 1540 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 3080) (w := 13122 * q + 1540) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 770 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 1540) (w := 6561 * q + 770) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_967 (x : ℕ) (h : x % 8192 = 967) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 967 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 967 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 2906 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 967) (w := 4096 * q + 483) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 1453 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 2906) (w := 12288 * q + 1453) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 4364 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 1453) (w := 6144 * q + 726) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 2182 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 4364) (w := 18432 * q + 2182) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 1091 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 2182) (w := 9216 * q + 1091) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 3278 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 1091) (w := 4608 * q + 545) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 1639 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 3278) (w := 13824 * q + 1639) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 4922 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 1639) (w := 6912 * q + 819) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 2461 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 4922) (w := 20736 * q + 2461) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 7388 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 2461) (w := 10368 * q + 1230) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 3694 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 7388) (w := 31104 * q + 3694) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 1847 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 3694) (w := 15552 * q + 1847) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 5546 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 1847) (w := 7776 * q + 923) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 2773 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 5546) (w := 23328 * q + 2773) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 8324 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 2773) (w := 11664 * q + 1386) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 4162 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 8324) (w := 34992 * q + 4162) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 2081 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 4162) (w := 17496 * q + 2081) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 6248 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 2081) (w := 8748 * q + 1040) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 3124 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 6248) (w := 26244 * q + 3124) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 1562 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 3124) (w := 13122 * q + 1562) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 781 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 1562) (w := 6561 * q + 781) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_1031 (x : ℕ) (h : x % 8192 = 1031) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 1031 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 1031 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 3098 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 1031) (w := 4096 * q + 515) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 1549 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 3098) (w := 12288 * q + 1549) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 4652 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 1549) (w := 6144 * q + 774) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 2326 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 4652) (w := 18432 * q + 2326) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 1163 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 2326) (w := 9216 * q + 1163) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 3494 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 1163) (w := 4608 * q + 581) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 1747 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 3494) (w := 13824 * q + 1747) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 5246 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 1747) (w := 6912 * q + 873) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 2623 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 5246) (w := 20736 * q + 2623) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 7874 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 2623) (w := 10368 * q + 1311) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 3937 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 7874) (w := 31104 * q + 3937) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 11816 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 3937) (w := 15552 * q + 1968) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 5908 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 11816) (w := 46656 * q + 5908) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 2954 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 5908) (w := 23328 * q + 2954) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 1477 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 2954) (w := 11664 * q + 1477) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 4436 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 1477) (w := 5832 * q + 738) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 2218 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 4436) (w := 17496 * q + 2218) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 1109 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 2218) (w := 8748 * q + 1109) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 3332 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 1109) (w := 4374 * q + 554) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 1666 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 3332) (w := 13122 * q + 1666) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 833 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 1666) (w := 6561 * q + 833) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_1035 (x : ℕ) (h : x % 8192 = 1035) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 1035 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 1035 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 3110 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 1035) (w := 4096 * q + 517) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 1555 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 3110) (w := 12288 * q + 1555) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 4670 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 1555) (w := 6144 * q + 777) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 2335 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 4670) (w := 18432 * q + 2335) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 7010 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 2335) (w := 9216 * q + 1167) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 3505 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 7010) (w := 27648 * q + 3505) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 10520 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 3505) (w := 13824 * q + 1752) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 5260 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 10520) (w := 41472 * q + 5260) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 2630 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 5260) (w := 20736 * q + 2630) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 1315 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 2630) (w := 10368 * q + 1315) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 3950 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 1315) (w := 5184 * q + 657) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 1975 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 3950) (w := 15552 * q + 1975) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 5930 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 1975) (w := 7776 * q + 987) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 2965 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 5930) (w := 23328 * q + 2965) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 8900 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 2965) (w := 11664 * q + 1482) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 4450 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 8900) (w := 34992 * q + 4450) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 2225 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 4450) (w := 17496 * q + 2225) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 6680 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 2225) (w := 8748 * q + 1112) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 3340 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 6680) (w := 26244 * q + 3340) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 1670 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 3340) (w := 13122 * q + 1670) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 835 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 1670) (w := 6561 * q + 835) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_1275 (x : ℕ) (h : x % 8192 = 1275) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 1275 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 1275 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 3830 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 1275) (w := 4096 * q + 637) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 1915 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 3830) (w := 12288 * q + 1915) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 5750 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 1915) (w := 6144 * q + 957) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 2875 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 5750) (w := 18432 * q + 2875) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 8630 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 2875) (w := 9216 * q + 1437) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 4315 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 8630) (w := 27648 * q + 4315) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 12950 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 4315) (w := 13824 * q + 2157) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 6475 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 12950) (w := 41472 * q + 6475) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 19430 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 6475) (w := 20736 * q + 3237) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 9715 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 19430) (w := 62208 * q + 9715) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 29150 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 9715) (w := 31104 * q + 4857) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 14575 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 29150) (w := 93312 * q + 14575) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 279936 * q + 43730 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 93312 * q + 14575) (w := 46656 * q + 7287) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 21865 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 279936 * q + 43730) (w := 139968 * q + 21865) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 419904 * q + 65600 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 139968 * q + 21865) (w := 69984 * q + 10932) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 209952 * q + 32800 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 419904 * q + 65600) (w := 209952 * q + 32800) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 16400 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 209952 * q + 32800) (w := 104976 * q + 16400) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 8200 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 16400) (w := 52488 * q + 8200) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 4100 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 8200) (w := 26244 * q + 4100) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 2050 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 4100) (w := 13122 * q + 2050) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1025 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 2050) (w := 6561 * q + 1025) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_1307 (x : ℕ) (h : x % 8192 = 1307) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 1307 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 1307 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 3926 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 1307) (w := 4096 * q + 653) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 1963 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 3926) (w := 12288 * q + 1963) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 5894 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 1963) (w := 6144 * q + 981) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 2947 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 5894) (w := 18432 * q + 2947) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 8846 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 2947) (w := 9216 * q + 1473) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 4423 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 8846) (w := 27648 * q + 4423) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 13274 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 4423) (w := 13824 * q + 2211) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 6637 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 13274) (w := 41472 * q + 6637) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 19916 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 6637) (w := 20736 * q + 3318) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 9958 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 19916) (w := 62208 * q + 9958) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 4979 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 9958) (w := 31104 * q + 4979) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 14942 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 4979) (w := 15552 * q + 2489) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 7471 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 14942) (w := 46656 * q + 7471) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 22418 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 7471) (w := 23328 * q + 3735) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 11209 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 22418) (w := 69984 * q + 11209) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 209952 * q + 33632 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 69984 * q + 11209) (w := 34992 * q + 5604) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 16816 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 209952 * q + 33632) (w := 104976 * q + 16816) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 8408 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 16816) (w := 52488 * q + 8408) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 4204 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 8408) (w := 26244 * q + 4204) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 2102 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 4204) (w := 13122 * q + 2102) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1051 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 2102) (w := 6561 * q + 1051) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_1371 (x : ℕ) (h : x % 8192 = 1371) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 1371 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 1371 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 4118 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 1371) (w := 4096 * q + 685) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 2059 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 4118) (w := 12288 * q + 2059) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 6182 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 2059) (w := 6144 * q + 1029) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 3091 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 6182) (w := 18432 * q + 3091) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 9278 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 3091) (w := 9216 * q + 1545) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 4639 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 9278) (w := 27648 * q + 4639) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 13922 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 4639) (w := 13824 * q + 2319) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 6961 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 13922) (w := 41472 * q + 6961) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 20888 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 6961) (w := 20736 * q + 3480) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 10444 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 20888) (w := 62208 * q + 10444) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 5222 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 10444) (w := 31104 * q + 5222) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 2611 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 5222) (w := 15552 * q + 2611) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 7838 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 2611) (w := 7776 * q + 1305) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 3919 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 7838) (w := 23328 * q + 3919) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 11762 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 3919) (w := 11664 * q + 1959) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 5881 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 11762) (w := 34992 * q + 5881) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 17648 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 5881) (w := 17496 * q + 2940) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 8824 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 17648) (w := 52488 * q + 8824) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 4412 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 8824) (w := 26244 * q + 4412) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 2206 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 4412) (w := 13122 * q + 2206) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1103 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 2206) (w := 6561 * q + 1103) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_1379 (x : ℕ) (h : x % 8192 = 1379) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 1379 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 1379 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 4142 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 1379) (w := 4096 * q + 689) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 2071 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 4142) (w := 12288 * q + 2071) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 6218 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 2071) (w := 6144 * q + 1035) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 3109 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 6218) (w := 18432 * q + 3109) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 9332 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 3109) (w := 9216 * q + 1554) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 4666 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 9332) (w := 27648 * q + 4666) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 2333 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 4666) (w := 13824 * q + 2333) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 7004 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 2333) (w := 6912 * q + 1166) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 3502 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 7004) (w := 20736 * q + 3502) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 1751 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 3502) (w := 10368 * q + 1751) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 5258 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 1751) (w := 5184 * q + 875) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 2629 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 5258) (w := 15552 * q + 2629) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 7892 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 2629) (w := 7776 * q + 1314) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 3946 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 7892) (w := 23328 * q + 3946) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 1973 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 3946) (w := 11664 * q + 1973) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 5924 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 1973) (w := 5832 * q + 986) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 2962 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 5924) (w := 17496 * q + 2962) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 1481 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 2962) (w := 8748 * q + 1481) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 4448 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 1481) (w := 4374 * q + 740) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 2224 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 4448) (w := 13122 * q + 2224) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1112 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 2224) (w := 6561 * q + 1112) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_1515 (x : ℕ) (h : x % 8192 = 1515) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 1515 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 1515 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 4550 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 1515) (w := 4096 * q + 757) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 2275 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 4550) (w := 12288 * q + 2275) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 6830 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 2275) (w := 6144 * q + 1137) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 3415 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 6830) (w := 18432 * q + 3415) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 10250 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 3415) (w := 9216 * q + 1707) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 5125 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 10250) (w := 27648 * q + 5125) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 15380 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 5125) (w := 13824 * q + 2562) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 7690 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 15380) (w := 41472 * q + 7690) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 3845 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 7690) (w := 20736 * q + 3845) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 11540 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 3845) (w := 10368 * q + 1922) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 5770 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 11540) (w := 31104 * q + 5770) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 2885 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 5770) (w := 15552 * q + 2885) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 8660 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 2885) (w := 7776 * q + 1442) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 4330 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 8660) (w := 23328 * q + 4330) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 2165 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 4330) (w := 11664 * q + 2165) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 6500 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 2165) (w := 5832 * q + 1082) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 3250 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 6500) (w := 17496 * q + 3250) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 1625 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 3250) (w := 8748 * q + 1625) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 4880 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 1625) (w := 4374 * q + 812) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 2440 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 4880) (w := 13122 * q + 2440) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1220 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 2440) (w := 6561 * q + 1220) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_1723 (x : ℕ) (h : x % 8192 = 1723) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 1723 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 1723 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 5174 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 1723) (w := 4096 * q + 861) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 2587 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 5174) (w := 12288 * q + 2587) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 7766 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 2587) (w := 6144 * q + 1293) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 3883 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 7766) (w := 18432 * q + 3883) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 11654 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 3883) (w := 9216 * q + 1941) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 5827 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 11654) (w := 27648 * q + 5827) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 17486 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 5827) (w := 13824 * q + 2913) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 8743 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 17486) (w := 41472 * q + 8743) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 26234 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 8743) (w := 20736 * q + 4371) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 13117 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 26234) (w := 62208 * q + 13117) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 39356 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 13117) (w := 31104 * q + 6558) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 19678 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 39356) (w := 93312 * q + 19678) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 9839 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 19678) (w := 46656 * q + 9839) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 29522 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 9839) (w := 23328 * q + 4919) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 14761 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 29522) (w := 69984 * q + 14761) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 209952 * q + 44288 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 69984 * q + 14761) (w := 34992 * q + 7380) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 22144 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 209952 * q + 44288) (w := 104976 * q + 22144) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 11072 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 22144) (w := 52488 * q + 11072) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 5536 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 11072) (w := 26244 * q + 5536) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 2768 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 5536) (w := 13122 * q + 2768) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1384 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 2768) (w := 6561 * q + 1384) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_1799 (x : ℕ) (h : x % 8192 = 1799) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 1799 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 1799 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 5402 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 1799) (w := 4096 * q + 899) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 2701 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 5402) (w := 12288 * q + 2701) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 8108 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 2701) (w := 6144 * q + 1350) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 4054 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 8108) (w := 18432 * q + 4054) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 2027 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 4054) (w := 9216 * q + 2027) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 6086 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 2027) (w := 4608 * q + 1013) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 3043 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 6086) (w := 13824 * q + 3043) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 9134 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 3043) (w := 6912 * q + 1521) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 4567 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 9134) (w := 20736 * q + 4567) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 13706 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 4567) (w := 10368 * q + 2283) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 6853 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 13706) (w := 31104 * q + 6853) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 20564 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 6853) (w := 15552 * q + 3426) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 10282 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 20564) (w := 46656 * q + 10282) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 5141 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 10282) (w := 23328 * q + 5141) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 15428 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 5141) (w := 11664 * q + 2570) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 7714 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 15428) (w := 34992 * q + 7714) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 3857 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 7714) (w := 17496 * q + 3857) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 11576 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 3857) (w := 8748 * q + 1928) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 5788 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 11576) (w := 26244 * q + 5788) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 2894 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 5788) (w := 13122 * q + 2894) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1447 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 2894) (w := 6561 * q + 1447) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_1883 (x : ℕ) (h : x % 8192 = 1883) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 1883 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 1883 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 5654 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 1883) (w := 4096 * q + 941) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 2827 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 5654) (w := 12288 * q + 2827) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 8486 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 2827) (w := 6144 * q + 1413) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 4243 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 8486) (w := 18432 * q + 4243) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 12734 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 4243) (w := 9216 * q + 2121) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 6367 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 12734) (w := 27648 * q + 6367) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 19106 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 6367) (w := 13824 * q + 3183) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 9553 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 19106) (w := 41472 * q + 9553) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 28664 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 9553) (w := 20736 * q + 4776) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 14332 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 28664) (w := 62208 * q + 14332) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 7166 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 14332) (w := 31104 * q + 7166) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 3583 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 7166) (w := 15552 * q + 3583) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 10754 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 3583) (w := 7776 * q + 1791) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 5377 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 10754) (w := 23328 * q + 5377) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 16136 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 5377) (w := 11664 * q + 2688) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 8068 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 16136) (w := 34992 * q + 8068) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 4034 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 8068) (w := 17496 * q + 4034) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 2017 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 4034) (w := 8748 * q + 2017) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 6056 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 2017) (w := 4374 * q + 1008) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 3028 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 6056) (w := 13122 * q + 3028) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1514 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 3028) (w := 6561 * q + 1514) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2051 (x : ℕ) (h : x % 8192 = 2051) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2051 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2051 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 6158 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2051) (w := 4096 * q + 1025) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 3079 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 6158) (w := 12288 * q + 3079) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 9242 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 3079) (w := 6144 * q + 1539) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 4621 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 9242) (w := 18432 * q + 4621) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 13868 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 4621) (w := 9216 * q + 2310) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 6934 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 13868) (w := 27648 * q + 6934) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 3467 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 6934) (w := 13824 * q + 3467) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 10406 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 3467) (w := 6912 * q + 1733) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 5203 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 10406) (w := 20736 * q + 5203) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 15614 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 5203) (w := 10368 * q + 2601) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 7807 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 15614) (w := 31104 * q + 7807) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 23426 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 7807) (w := 15552 * q + 3903) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 11713 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 23426) (w := 46656 * q + 11713) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 35144 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 11713) (w := 23328 * q + 5856) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 17572 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 35144) (w := 69984 * q + 17572) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 8786 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 17572) (w := 34992 * q + 8786) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 4393 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 8786) (w := 17496 * q + 4393) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 13184 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 4393) (w := 8748 * q + 2196) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 6592 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 13184) (w := 26244 * q + 6592) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 3296 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 6592) (w := 13122 * q + 3296) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1648 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 3296) (w := 6561 * q + 1648) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2147 (x : ℕ) (h : x % 8192 = 2147) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2147 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2147 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 6446 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2147) (w := 4096 * q + 1073) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 3223 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 6446) (w := 12288 * q + 3223) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 9674 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 3223) (w := 6144 * q + 1611) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 4837 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 9674) (w := 18432 * q + 4837) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 14516 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 4837) (w := 9216 * q + 2418) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 7258 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 14516) (w := 27648 * q + 7258) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 3629 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 7258) (w := 13824 * q + 3629) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 10892 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 3629) (w := 6912 * q + 1814) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 5446 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 10892) (w := 20736 * q + 5446) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 2723 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 5446) (w := 10368 * q + 2723) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 8174 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 2723) (w := 5184 * q + 1361) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 4087 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 8174) (w := 15552 * q + 4087) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 12266 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 4087) (w := 7776 * q + 2043) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 6133 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 12266) (w := 23328 * q + 6133) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 18404 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 6133) (w := 11664 * q + 3066) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 9202 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 18404) (w := 34992 * q + 9202) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 4601 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 9202) (w := 17496 * q + 4601) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 13808 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 4601) (w := 8748 * q + 2300) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 6904 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 13808) (w := 26244 * q + 6904) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 3452 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 6904) (w := 13122 * q + 3452) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1726 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 3452) (w := 6561 * q + 1726) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2183 (x : ℕ) (h : x % 8192 = 2183) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2183 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2183 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 6554 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2183) (w := 4096 * q + 1091) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 3277 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 6554) (w := 12288 * q + 3277) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 9836 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 3277) (w := 6144 * q + 1638) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 4918 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 9836) (w := 18432 * q + 4918) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 2459 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 4918) (w := 9216 * q + 2459) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 7382 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 2459) (w := 4608 * q + 1229) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 3691 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 7382) (w := 13824 * q + 3691) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 11078 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 3691) (w := 6912 * q + 1845) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 5539 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 11078) (w := 20736 * q + 5539) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 16622 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 5539) (w := 10368 * q + 2769) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 8311 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 16622) (w := 31104 * q + 8311) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 24938 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 8311) (w := 15552 * q + 4155) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 12469 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 24938) (w := 46656 * q + 12469) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 37412 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 12469) (w := 23328 * q + 6234) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 18706 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 37412) (w := 69984 * q + 18706) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 9353 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 18706) (w := 34992 * q + 9353) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 28064 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 9353) (w := 17496 * q + 4676) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 14032 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 28064) (w := 52488 * q + 14032) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 7016 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 14032) (w := 26244 * q + 7016) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 3508 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 7016) (w := 13122 * q + 3508) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1754 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 3508) (w := 6561 * q + 1754) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2203 (x : ℕ) (h : x % 8192 = 2203) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2203 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2203 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 6614 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2203) (w := 4096 * q + 1101) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 3307 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 6614) (w := 12288 * q + 3307) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 9926 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 3307) (w := 6144 * q + 1653) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 4963 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 9926) (w := 18432 * q + 4963) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 14894 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 4963) (w := 9216 * q + 2481) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 7447 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 14894) (w := 27648 * q + 7447) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 22346 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 7447) (w := 13824 * q + 3723) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 11173 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 22346) (w := 41472 * q + 11173) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 33524 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 11173) (w := 20736 * q + 5586) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 16762 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 33524) (w := 62208 * q + 16762) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 8381 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 16762) (w := 31104 * q + 8381) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 25148 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 8381) (w := 15552 * q + 4190) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 12574 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 25148) (w := 46656 * q + 12574) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 6287 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 12574) (w := 23328 * q + 6287) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 18866 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 6287) (w := 11664 * q + 3143) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 9433 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 18866) (w := 34992 * q + 9433) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 28304 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 9433) (w := 17496 * q + 4716) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 14152 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 28304) (w := 52488 * q + 14152) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 7076 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 14152) (w := 26244 * q + 7076) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 3538 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 7076) (w := 13122 * q + 3538) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1769 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 3538) (w := 6561 * q + 1769) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2279 (x : ℕ) (h : x % 8192 = 2279) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2279 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2279 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 6842 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2279) (w := 4096 * q + 1139) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 3421 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 6842) (w := 12288 * q + 3421) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 10268 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 3421) (w := 6144 * q + 1710) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 5134 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 10268) (w := 18432 * q + 5134) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 2567 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 5134) (w := 9216 * q + 2567) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 7706 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 2567) (w := 4608 * q + 1283) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 3853 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 7706) (w := 13824 * q + 3853) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 11564 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 3853) (w := 6912 * q + 1926) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 5782 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 11564) (w := 20736 * q + 5782) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 2891 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 5782) (w := 10368 * q + 2891) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 8678 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 2891) (w := 5184 * q + 1445) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 4339 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 8678) (w := 15552 * q + 4339) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 13022 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 4339) (w := 7776 * q + 2169) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 6511 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 13022) (w := 23328 * q + 6511) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 19538 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 6511) (w := 11664 * q + 3255) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 9769 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 19538) (w := 34992 * q + 9769) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 29312 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 9769) (w := 17496 * q + 4884) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 14656 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 29312) (w := 52488 * q + 14656) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 7328 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 14656) (w := 26244 * q + 7328) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 3664 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 7328) (w := 13122 * q + 3664) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1832 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 3664) (w := 6561 * q + 1832) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2283 (x : ℕ) (h : x % 8192 = 2283) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2283 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2283 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 6854 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2283) (w := 4096 * q + 1141) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 3427 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 6854) (w := 12288 * q + 3427) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 10286 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 3427) (w := 6144 * q + 1713) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 5143 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 10286) (w := 18432 * q + 5143) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 15434 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 5143) (w := 9216 * q + 2571) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 7717 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 15434) (w := 27648 * q + 7717) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 23156 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 7717) (w := 13824 * q + 3858) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 11578 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 23156) (w := 41472 * q + 11578) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 5789 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 11578) (w := 20736 * q + 5789) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 17372 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 5789) (w := 10368 * q + 2894) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 8686 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 17372) (w := 31104 * q + 8686) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 4343 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 8686) (w := 15552 * q + 4343) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 13034 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 4343) (w := 7776 * q + 2171) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 6517 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 13034) (w := 23328 * q + 6517) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 19556 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 6517) (w := 11664 * q + 3258) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 9778 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 19556) (w := 34992 * q + 9778) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 4889 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 9778) (w := 17496 * q + 4889) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 14672 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 4889) (w := 8748 * q + 2444) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 7336 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 14672) (w := 26244 * q + 7336) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 3668 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 7336) (w := 13122 * q + 3668) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1834 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 3668) (w := 6561 * q + 1834) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2347 (x : ℕ) (h : x % 8192 = 2347) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2347 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2347 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 7046 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2347) (w := 4096 * q + 1173) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 3523 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 7046) (w := 12288 * q + 3523) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 10574 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 3523) (w := 6144 * q + 1761) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 5287 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 10574) (w := 18432 * q + 5287) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 15866 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 5287) (w := 9216 * q + 2643) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 7933 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 15866) (w := 27648 * q + 7933) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 23804 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 7933) (w := 13824 * q + 3966) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 11902 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 23804) (w := 41472 * q + 11902) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 5951 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 11902) (w := 20736 * q + 5951) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 17858 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 5951) (w := 10368 * q + 2975) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 8929 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 17858) (w := 31104 * q + 8929) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 26792 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 8929) (w := 15552 * q + 4464) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 13396 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 26792) (w := 46656 * q + 13396) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 6698 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 13396) (w := 23328 * q + 6698) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 3349 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 6698) (w := 11664 * q + 3349) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 10052 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 3349) (w := 5832 * q + 1674) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 5026 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 10052) (w := 17496 * q + 5026) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 2513 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 5026) (w := 8748 * q + 2513) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 7544 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 2513) (w := 4374 * q + 1256) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 3772 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 7544) (w := 13122 * q + 3772) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 1886 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 3772) (w := 6561 * q + 1886) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2619 (x : ℕ) (h : x % 8192 = 2619) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2619 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2619 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 7862 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2619) (w := 4096 * q + 1309) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 3931 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 7862) (w := 12288 * q + 3931) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 11798 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 3931) (w := 6144 * q + 1965) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 5899 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 11798) (w := 18432 * q + 5899) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 17702 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 5899) (w := 9216 * q + 2949) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 8851 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 17702) (w := 27648 * q + 8851) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 26558 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 8851) (w := 13824 * q + 4425) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 13279 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 26558) (w := 41472 * q + 13279) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 39842 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 13279) (w := 20736 * q + 6639) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 19921 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 39842) (w := 62208 * q + 19921) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 59768 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 19921) (w := 31104 * q + 9960) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 29884 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 59768) (w := 93312 * q + 29884) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 14942 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 29884) (w := 46656 * q + 14942) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 7471 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 14942) (w := 23328 * q + 7471) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 22418 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 7471) (w := 11664 * q + 3735) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 11209 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 22418) (w := 34992 * q + 11209) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 33632 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 11209) (w := 17496 * q + 5604) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 16816 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 33632) (w := 52488 * q + 16816) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 8408 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 16816) (w := 26244 * q + 8408) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 4204 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 8408) (w := 13122 * q + 4204) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2102 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 4204) (w := 6561 * q + 2102) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2627 (x : ℕ) (h : x % 8192 = 2627) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2627 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2627 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 7886 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2627) (w := 4096 * q + 1313) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 3943 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 7886) (w := 12288 * q + 3943) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 11834 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 3943) (w := 6144 * q + 1971) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 5917 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 11834) (w := 18432 * q + 5917) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 17756 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 5917) (w := 9216 * q + 2958) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 8878 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 17756) (w := 27648 * q + 8878) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 4439 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 8878) (w := 13824 * q + 4439) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 13322 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 4439) (w := 6912 * q + 2219) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 6661 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 13322) (w := 20736 * q + 6661) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 19988 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 6661) (w := 10368 * q + 3330) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 9994 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 19988) (w := 31104 * q + 9994) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 4997 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 9994) (w := 15552 * q + 4997) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 14996 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 4997) (w := 7776 * q + 2498) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 7498 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 14996) (w := 23328 * q + 7498) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 3749 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 7498) (w := 11664 * q + 3749) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 11252 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 3749) (w := 5832 * q + 1874) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 5626 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 11252) (w := 17496 * q + 5626) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 2813 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 5626) (w := 8748 * q + 2813) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 8444 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 2813) (w := 4374 * q + 1406) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 4222 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 8444) (w := 13122 * q + 4222) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2111 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 4222) (w := 6561 * q + 2111) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2695 (x : ℕ) (h : x % 8192 = 2695) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2695 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2695 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 8090 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2695) (w := 4096 * q + 1347) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 4045 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 8090) (w := 12288 * q + 4045) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 12140 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 4045) (w := 6144 * q + 2022) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 6070 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 12140) (w := 18432 * q + 6070) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 3035 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 6070) (w := 9216 * q + 3035) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 9110 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 3035) (w := 4608 * q + 1517) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 4555 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 9110) (w := 13824 * q + 4555) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 13670 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 4555) (w := 6912 * q + 2277) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 6835 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 13670) (w := 20736 * q + 6835) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 20510 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 6835) (w := 10368 * q + 3417) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 10255 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 20510) (w := 31104 * q + 10255) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 30770 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 10255) (w := 15552 * q + 5127) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 15385 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 30770) (w := 46656 * q + 15385) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 46160 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 15385) (w := 23328 * q + 7692) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 23080 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 46160) (w := 69984 * q + 23080) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 11540 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 23080) (w := 34992 * q + 11540) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 5770 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 11540) (w := 17496 * q + 5770) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 2885 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 5770) (w := 8748 * q + 2885) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 8660 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 2885) (w := 4374 * q + 1442) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 4330 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 8660) (w := 13122 * q + 4330) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2165 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 4330) (w := 6561 * q + 2165) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2715 (x : ℕ) (h : x % 8192 = 2715) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2715 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2715 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 8150 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2715) (w := 4096 * q + 1357) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 4075 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 8150) (w := 12288 * q + 4075) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 12230 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 4075) (w := 6144 * q + 2037) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 6115 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 12230) (w := 18432 * q + 6115) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 18350 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 6115) (w := 9216 * q + 3057) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 9175 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 18350) (w := 27648 * q + 9175) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 27530 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 9175) (w := 13824 * q + 4587) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 13765 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 27530) (w := 41472 * q + 13765) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 41300 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 13765) (w := 20736 * q + 6882) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 20650 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 41300) (w := 62208 * q + 20650) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 10325 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 20650) (w := 31104 * q + 10325) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 30980 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 10325) (w := 15552 * q + 5162) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 15490 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 30980) (w := 46656 * q + 15490) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 7745 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 15490) (w := 23328 * q + 7745) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 23240 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 7745) (w := 11664 * q + 3872) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 11620 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 23240) (w := 34992 * q + 11620) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 5810 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 11620) (w := 17496 * q + 5810) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 2905 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 5810) (w := 8748 * q + 2905) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 8720 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 2905) (w := 4374 * q + 1452) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 4360 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 8720) (w := 13122 * q + 4360) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2180 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 4360) (w := 6561 * q + 2180) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_2791 (x : ℕ) (h : x % 8192 = 2791) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 2791 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 2791 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 8378 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 2791) (w := 4096 * q + 1395) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 4189 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 8378) (w := 12288 * q + 4189) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 12572 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 4189) (w := 6144 * q + 2094) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 6286 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 12572) (w := 18432 * q + 6286) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 3143 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 6286) (w := 9216 * q + 3143) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 9434 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 3143) (w := 4608 * q + 1571) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 4717 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 9434) (w := 13824 * q + 4717) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 14156 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 4717) (w := 6912 * q + 2358) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 7078 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 14156) (w := 20736 * q + 7078) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 3539 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 7078) (w := 10368 * q + 3539) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 10622 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 3539) (w := 5184 * q + 1769) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 5311 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 10622) (w := 15552 * q + 5311) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 15938 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 5311) (w := 7776 * q + 2655) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 7969 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 15938) (w := 23328 * q + 7969) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 23912 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 7969) (w := 11664 * q + 3984) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 11956 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 23912) (w := 34992 * q + 11956) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 5978 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 11956) (w := 17496 * q + 5978) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 2989 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 5978) (w := 8748 * q + 2989) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 8972 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 2989) (w := 4374 * q + 1494) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 4486 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 8972) (w := 13122 * q + 4486) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2243 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 4486) (w := 6561 * q + 2243) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3115 (x : ℕ) (h : x % 8192 = 3115) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3115 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3115 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 9350 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3115) (w := 4096 * q + 1557) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 4675 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 9350) (w := 12288 * q + 4675) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 14030 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 4675) (w := 6144 * q + 2337) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 7015 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 14030) (w := 18432 * q + 7015) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 21050 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 7015) (w := 9216 * q + 3507) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 10525 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 21050) (w := 27648 * q + 10525) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 31580 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 10525) (w := 13824 * q + 5262) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 15790 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 31580) (w := 41472 * q + 15790) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 7895 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 15790) (w := 20736 * q + 7895) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 23690 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 7895) (w := 10368 * q + 3947) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 11845 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 23690) (w := 31104 * q + 11845) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 35540 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 11845) (w := 15552 * q + 5922) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 17770 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 35540) (w := 46656 * q + 17770) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 8885 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 17770) (w := 23328 * q + 8885) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 26660 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 8885) (w := 11664 * q + 4442) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 13330 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 26660) (w := 34992 * q + 13330) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 6665 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 13330) (w := 17496 * q + 6665) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 20000 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 6665) (w := 8748 * q + 3332) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 10000 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 20000) (w := 26244 * q + 10000) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 5000 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 10000) (w := 13122 * q + 5000) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2500 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 5000) (w := 6561 * q + 2500) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3131 (x : ℕ) (h : x % 8192 = 3131) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3131 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3131 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 9398 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3131) (w := 4096 * q + 1565) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 4699 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 9398) (w := 12288 * q + 4699) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 14102 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 4699) (w := 6144 * q + 2349) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 7051 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 14102) (w := 18432 * q + 7051) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 21158 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 7051) (w := 9216 * q + 3525) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 10579 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 21158) (w := 27648 * q + 10579) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 31742 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 10579) (w := 13824 * q + 5289) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 15871 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 31742) (w := 41472 * q + 15871) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 47618 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 15871) (w := 20736 * q + 7935) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 23809 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 47618) (w := 62208 * q + 23809) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 71432 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 23809) (w := 31104 * q + 11904) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 35716 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 71432) (w := 93312 * q + 35716) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 17858 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 35716) (w := 46656 * q + 17858) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 8929 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 17858) (w := 23328 * q + 8929) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 26792 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 8929) (w := 11664 * q + 4464) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 13396 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 26792) (w := 34992 * q + 13396) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 6698 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 13396) (w := 17496 * q + 6698) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 3349 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 6698) (w := 8748 * q + 3349) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 10052 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 3349) (w := 4374 * q + 1674) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 5026 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 10052) (w := 13122 * q + 5026) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2513 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 5026) (w := 6561 * q + 2513) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3163 (x : ℕ) (h : x % 8192 = 3163) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3163 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3163 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 9494 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3163) (w := 4096 * q + 1581) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 4747 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 9494) (w := 12288 * q + 4747) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 14246 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 4747) (w := 6144 * q + 2373) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 7123 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 14246) (w := 18432 * q + 7123) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 21374 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 7123) (w := 9216 * q + 3561) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 10687 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 21374) (w := 27648 * q + 10687) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 32066 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 10687) (w := 13824 * q + 5343) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 16033 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 32066) (w := 41472 * q + 16033) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 48104 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 16033) (w := 20736 * q + 8016) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 24052 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 48104) (w := 62208 * q + 24052) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 12026 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 24052) (w := 31104 * q + 12026) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 6013 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 12026) (w := 15552 * q + 6013) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 18044 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 6013) (w := 7776 * q + 3006) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 9022 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 18044) (w := 23328 * q + 9022) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 4511 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 9022) (w := 11664 * q + 4511) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 13538 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 4511) (w := 5832 * q + 2255) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 6769 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 13538) (w := 17496 * q + 6769) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 20312 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 6769) (w := 8748 * q + 3384) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 10156 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 20312) (w := 26244 * q + 10156) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 5078 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 10156) (w := 13122 * q + 5078) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2539 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 5078) (w := 6561 * q + 2539) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3395 (x : ℕ) (h : x % 8192 = 3395) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3395 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3395 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 10190 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3395) (w := 4096 * q + 1697) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 5095 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 10190) (w := 12288 * q + 5095) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 15290 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 5095) (w := 6144 * q + 2547) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 7645 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 15290) (w := 18432 * q + 7645) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 22940 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 7645) (w := 9216 * q + 3822) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 11470 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 22940) (w := 27648 * q + 11470) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 5735 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 11470) (w := 13824 * q + 5735) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 17210 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 5735) (w := 6912 * q + 2867) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 8605 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 17210) (w := 20736 * q + 8605) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 25820 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 8605) (w := 10368 * q + 4302) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 12910 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 25820) (w := 31104 * q + 12910) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 6455 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 12910) (w := 15552 * q + 6455) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 19370 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 6455) (w := 7776 * q + 3227) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 9685 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 19370) (w := 23328 * q + 9685) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 29060 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 9685) (w := 11664 * q + 4842) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 14530 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 29060) (w := 34992 * q + 14530) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 7265 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 14530) (w := 17496 * q + 7265) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 21800 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 7265) (w := 8748 * q + 3632) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 10900 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 21800) (w := 26244 * q + 10900) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 5450 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 10900) (w := 13122 * q + 5450) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2725 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 5450) (w := 6561 * q + 2725) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3451 (x : ℕ) (h : x % 8192 = 3451) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3451 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3451 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 10358 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3451) (w := 4096 * q + 1725) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 5179 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 10358) (w := 12288 * q + 5179) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 15542 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 5179) (w := 6144 * q + 2589) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 7771 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 15542) (w := 18432 * q + 7771) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 23318 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 7771) (w := 9216 * q + 3885) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 11659 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 23318) (w := 27648 * q + 11659) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 34982 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 11659) (w := 13824 * q + 5829) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 17491 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 34982) (w := 41472 * q + 17491) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 52478 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 17491) (w := 20736 * q + 8745) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 26239 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 52478) (w := 62208 * q + 26239) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 78722 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 26239) (w := 31104 * q + 13119) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 39361 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 78722) (w := 93312 * q + 39361) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 279936 * q + 118088 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 93312 * q + 39361) (w := 46656 * q + 19680) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 59044 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 279936 * q + 118088) (w := 139968 * q + 59044) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 29522 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 59044) (w := 69984 * q + 29522) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 14761 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 29522) (w := 34992 * q + 14761) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 44288 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 14761) (w := 17496 * q + 7380) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 22144 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 44288) (w := 52488 * q + 22144) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 11072 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 22144) (w := 26244 * q + 11072) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 5536 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 11072) (w := 13122 * q + 5536) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2768 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 5536) (w := 6561 * q + 2768) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3459 (x : ℕ) (h : x % 8192 = 3459) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3459 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3459 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 10382 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3459) (w := 4096 * q + 1729) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 5191 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 10382) (w := 12288 * q + 5191) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 15578 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 5191) (w := 6144 * q + 2595) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 7789 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 15578) (w := 18432 * q + 7789) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 23372 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 7789) (w := 9216 * q + 3894) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 11686 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 23372) (w := 27648 * q + 11686) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 5843 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 11686) (w := 13824 * q + 5843) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 17534 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 5843) (w := 6912 * q + 2921) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 8767 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 17534) (w := 20736 * q + 8767) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 26306 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 8767) (w := 10368 * q + 4383) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 13153 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 26306) (w := 31104 * q + 13153) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 39464 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 13153) (w := 15552 * q + 6576) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 19732 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 39464) (w := 46656 * q + 19732) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 9866 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 19732) (w := 23328 * q + 9866) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 4933 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 9866) (w := 11664 * q + 4933) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 14804 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 4933) (w := 5832 * q + 2466) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 7402 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 14804) (w := 17496 * q + 7402) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 3701 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 7402) (w := 8748 * q + 3701) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 11108 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 3701) (w := 4374 * q + 1850) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 5554 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 11108) (w := 13122 * q + 5554) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2777 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 5554) (w := 6561 * q + 2777) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3463 (x : ℕ) (h : x % 8192 = 3463) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3463 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3463 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 10394 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3463) (w := 4096 * q + 1731) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 5197 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 10394) (w := 12288 * q + 5197) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 15596 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 5197) (w := 6144 * q + 2598) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 7798 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 15596) (w := 18432 * q + 7798) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 3899 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 7798) (w := 9216 * q + 3899) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 11702 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 3899) (w := 4608 * q + 1949) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 5851 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 11702) (w := 13824 * q + 5851) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 17558 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 5851) (w := 6912 * q + 2925) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 8779 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 17558) (w := 20736 * q + 8779) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 26342 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 8779) (w := 10368 * q + 4389) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 13171 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 26342) (w := 31104 * q + 13171) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 39518 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 13171) (w := 15552 * q + 6585) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 19759 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 39518) (w := 46656 * q + 19759) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 59282 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 19759) (w := 23328 * q + 9879) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 29641 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 59282) (w := 69984 * q + 29641) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 209952 * q + 88928 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 69984 * q + 29641) (w := 34992 * q + 14820) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 44464 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 209952 * q + 88928) (w := 104976 * q + 44464) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 22232 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 44464) (w := 52488 * q + 22232) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 11116 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 22232) (w := 26244 * q + 11116) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 5558 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 11116) (w := 13122 * q + 5558) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2779 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 5558) (w := 6561 * q + 2779) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3499 (x : ℕ) (h : x % 8192 = 3499) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3499 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3499 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 10502 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3499) (w := 4096 * q + 1749) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 5251 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 10502) (w := 12288 * q + 5251) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 15758 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 5251) (w := 6144 * q + 2625) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 7879 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 15758) (w := 18432 * q + 7879) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 23642 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 7879) (w := 9216 * q + 3939) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 11821 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 23642) (w := 27648 * q + 11821) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 35468 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 11821) (w := 13824 * q + 5910) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 17734 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 35468) (w := 41472 * q + 17734) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 8867 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 17734) (w := 20736 * q + 8867) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 26606 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 8867) (w := 10368 * q + 4433) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 13303 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 26606) (w := 31104 * q + 13303) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 39914 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 13303) (w := 15552 * q + 6651) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 19957 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 39914) (w := 46656 * q + 19957) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 59876 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 19957) (w := 23328 * q + 9978) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 29938 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 59876) (w := 69984 * q + 29938) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 14969 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 29938) (w := 34992 * q + 14969) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 44912 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 14969) (w := 17496 * q + 7484) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 22456 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 44912) (w := 52488 * q + 22456) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 11228 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 22456) (w := 26244 * q + 11228) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 5614 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 11228) (w := 13122 * q + 5614) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2807 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 5614) (w := 6561 * q + 2807) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3527 (x : ℕ) (h : x % 8192 = 3527) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3527 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3527 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 10586 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3527) (w := 4096 * q + 1763) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 5293 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 10586) (w := 12288 * q + 5293) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 15884 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 5293) (w := 6144 * q + 2646) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 7942 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 15884) (w := 18432 * q + 7942) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 3971 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 7942) (w := 9216 * q + 3971) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 11918 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 3971) (w := 4608 * q + 1985) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 5959 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 11918) (w := 13824 * q + 5959) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 17882 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 5959) (w := 6912 * q + 2979) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 8941 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 17882) (w := 20736 * q + 8941) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 26828 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 8941) (w := 10368 * q + 4470) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 13414 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 26828) (w := 31104 * q + 13414) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 6707 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 13414) (w := 15552 * q + 6707) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 20126 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 6707) (w := 7776 * q + 3353) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 10063 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 20126) (w := 23328 * q + 10063) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 30194 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 10063) (w := 11664 * q + 5031) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 15097 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 30194) (w := 34992 * q + 15097) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 45296 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 15097) (w := 17496 * q + 7548) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 22648 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 45296) (w := 52488 * q + 22648) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 11324 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 22648) (w := 26244 * q + 11324) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 5662 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 11324) (w := 13122 * q + 5662) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2831 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 5662) (w := 6561 * q + 2831) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3595 (x : ℕ) (h : x % 8192 = 3595) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3595 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3595 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 10790 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3595) (w := 4096 * q + 1797) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 5395 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 10790) (w := 12288 * q + 5395) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 16190 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 5395) (w := 6144 * q + 2697) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 8095 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 16190) (w := 18432 * q + 8095) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 24290 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 8095) (w := 9216 * q + 4047) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 12145 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 24290) (w := 27648 * q + 12145) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 36440 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 12145) (w := 13824 * q + 6072) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 18220 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 36440) (w := 41472 * q + 18220) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 9110 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 18220) (w := 20736 * q + 9110) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 4555 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 9110) (w := 10368 * q + 4555) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 13670 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 4555) (w := 5184 * q + 2277) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 6835 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 13670) (w := 15552 * q + 6835) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 20510 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 6835) (w := 7776 * q + 3417) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 10255 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 20510) (w := 23328 * q + 10255) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 30770 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 10255) (w := 11664 * q + 5127) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 15385 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 30770) (w := 34992 * q + 15385) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 46160 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 15385) (w := 17496 * q + 7692) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 23080 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 46160) (w := 52488 * q + 23080) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 11540 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 23080) (w := 26244 * q + 11540) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 5770 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 11540) (w := 13122 * q + 5770) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 2885 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 5770) (w := 6561 * q + 2885) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3963 (x : ℕ) (h : x % 8192 = 3963) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3963 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3963 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 11894 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3963) (w := 4096 * q + 1981) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 5947 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 11894) (w := 12288 * q + 5947) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 17846 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 5947) (w := 6144 * q + 2973) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 8923 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 17846) (w := 18432 * q + 8923) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 26774 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 8923) (w := 9216 * q + 4461) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 13387 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 26774) (w := 27648 * q + 13387) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 40166 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 13387) (w := 13824 * q + 6693) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 20083 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 40166) (w := 41472 * q + 20083) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 60254 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 20083) (w := 20736 * q + 10041) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 30127 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 60254) (w := 62208 * q + 30127) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 90386 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 30127) (w := 31104 * q + 15063) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 45193 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 90386) (w := 93312 * q + 45193) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 279936 * q + 135584 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 93312 * q + 45193) (w := 46656 * q + 22596) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 67792 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 279936 * q + 135584) (w := 139968 * q + 67792) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 33896 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 67792) (w := 69984 * q + 33896) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 16948 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 33896) (w := 34992 * q + 16948) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 8474 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 16948) (w := 17496 * q + 8474) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 4237 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 8474) (w := 8748 * q + 4237) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 12716 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 4237) (w := 4374 * q + 2118) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 6358 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 12716) (w := 13122 * q + 6358) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3179 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 6358) (w := 6561 * q + 3179) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_3995 (x : ℕ) (h : x % 8192 = 3995) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 3995 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 3995 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 11990 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 3995) (w := 4096 * q + 1997) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 5995 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 11990) (w := 12288 * q + 5995) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 17990 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 5995) (w := 6144 * q + 2997) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 8995 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 17990) (w := 18432 * q + 8995) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 26990 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 8995) (w := 9216 * q + 4497) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 13495 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 26990) (w := 27648 * q + 13495) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 40490 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 13495) (w := 13824 * q + 6747) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 20245 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 40490) (w := 41472 * q + 20245) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 60740 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 20245) (w := 20736 * q + 10122) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 30370 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 60740) (w := 62208 * q + 30370) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 15185 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 30370) (w := 31104 * q + 15185) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 45560 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 15185) (w := 15552 * q + 7592) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 22780 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 45560) (w := 46656 * q + 22780) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 11390 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 22780) (w := 23328 * q + 11390) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 5695 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 11390) (w := 11664 * q + 5695) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 17090 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 5695) (w := 5832 * q + 2847) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 8545 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 17090) (w := 17496 * q + 8545) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 25640 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 8545) (w := 8748 * q + 4272) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 12820 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 25640) (w := 26244 * q + 12820) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 6410 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 12820) (w := 13122 * q + 6410) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3205 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 6410) (w := 6561 * q + 3205) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4011 (x : ℕ) (h : x % 8192 = 4011) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4011 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4011 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 12038 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4011) (w := 4096 * q + 2005) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 6019 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 12038) (w := 12288 * q + 6019) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 18062 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 6019) (w := 6144 * q + 3009) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 9031 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 18062) (w := 18432 * q + 9031) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 27098 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 9031) (w := 9216 * q + 4515) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 13549 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 27098) (w := 27648 * q + 13549) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 40652 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 13549) (w := 13824 * q + 6774) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 20326 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 40652) (w := 41472 * q + 20326) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 10163 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 20326) (w := 20736 * q + 10163) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 30494 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 10163) (w := 10368 * q + 5081) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 15247 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 30494) (w := 31104 * q + 15247) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 45746 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 15247) (w := 15552 * q + 7623) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 22873 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 45746) (w := 46656 * q + 22873) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 68624 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 22873) (w := 23328 * q + 11436) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 34312 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 68624) (w := 69984 * q + 34312) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 17156 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 34312) (w := 34992 * q + 17156) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 8578 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 17156) (w := 17496 * q + 8578) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 4289 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 8578) (w := 8748 * q + 4289) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 12872 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 4289) (w := 4374 * q + 2144) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 6436 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 12872) (w := 13122 * q + 6436) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3218 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 6436) (w := 6561 * q + 3218) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4039 (x : ℕ) (h : x % 8192 = 4039) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4039 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4039 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 12122 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4039) (w := 4096 * q + 2019) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 6061 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 12122) (w := 12288 * q + 6061) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 18188 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 6061) (w := 6144 * q + 3030) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 9094 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 18188) (w := 18432 * q + 9094) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 4547 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 9094) (w := 9216 * q + 4547) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 13646 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 4547) (w := 4608 * q + 2273) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 6823 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 13646) (w := 13824 * q + 6823) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 20474 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 6823) (w := 6912 * q + 3411) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 10237 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 20474) (w := 20736 * q + 10237) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 30716 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 10237) (w := 10368 * q + 5118) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 15358 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 30716) (w := 31104 * q + 15358) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 7679 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 15358) (w := 15552 * q + 7679) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 23042 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 7679) (w := 7776 * q + 3839) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 11521 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 23042) (w := 23328 * q + 11521) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 34568 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 11521) (w := 11664 * q + 5760) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 17284 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 34568) (w := 34992 * q + 17284) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 8642 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 17284) (w := 17496 * q + 8642) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 4321 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 8642) (w := 8748 * q + 4321) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 12968 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 4321) (w := 4374 * q + 2160) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 6484 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 12968) (w := 13122 * q + 6484) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3242 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 6484) (w := 6561 * q + 3242) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4071 (x : ℕ) (h : x % 8192 = 4071) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4071 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4071 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 12218 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4071) (w := 4096 * q + 2035) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 6109 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 12218) (w := 12288 * q + 6109) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 18332 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 6109) (w := 6144 * q + 3054) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 9166 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 18332) (w := 18432 * q + 9166) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 4583 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 9166) (w := 9216 * q + 4583) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 13754 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 4583) (w := 4608 * q + 2291) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 6877 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 13754) (w := 13824 * q + 6877) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 20636 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 6877) (w := 6912 * q + 3438) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 10318 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 20636) (w := 20736 * q + 10318) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 5159 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 10318) (w := 10368 * q + 5159) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 15482 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 5159) (w := 5184 * q + 2579) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 7741 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 15482) (w := 15552 * q + 7741) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 23228 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 7741) (w := 7776 * q + 3870) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 11614 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 23228) (w := 23328 * q + 11614) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 5807 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 11614) (w := 11664 * q + 5807) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 17426 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 5807) (w := 5832 * q + 2903) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 8713 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 17426) (w := 17496 * q + 8713) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 26144 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 8713) (w := 8748 * q + 4356) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 13072 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 26144) (w := 26244 * q + 13072) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 6536 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 13072) (w := 13122 * q + 6536) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3268 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 6536) (w := 6561 * q + 3268) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4107 (x : ℕ) (h : x % 8192 = 4107) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4107 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4107 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 12326 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4107) (w := 4096 * q + 2053) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 6163 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 12326) (w := 12288 * q + 6163) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 18494 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 6163) (w := 6144 * q + 3081) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 9247 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 18494) (w := 18432 * q + 9247) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 27746 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 9247) (w := 9216 * q + 4623) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 13873 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 27746) (w := 27648 * q + 13873) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 41624 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 13873) (w := 13824 * q + 6936) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 20812 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 41624) (w := 41472 * q + 20812) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 10406 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 20812) (w := 20736 * q + 10406) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 5203 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 10406) (w := 10368 * q + 5203) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 15614 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 5203) (w := 5184 * q + 2601) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 7807 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 15614) (w := 15552 * q + 7807) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 23426 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 7807) (w := 7776 * q + 3903) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 11713 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 23426) (w := 23328 * q + 11713) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 35144 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 11713) (w := 11664 * q + 5856) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 17572 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 35144) (w := 34992 * q + 17572) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 8786 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 17572) (w := 17496 * q + 8786) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 4393 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 8786) (w := 8748 * q + 4393) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 13184 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 4393) (w := 4374 * q + 2196) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 6592 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 13184) (w := 13122 * q + 6592) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3296 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 6592) (w := 6561 * q + 3296) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4227 (x : ℕ) (h : x % 8192 = 4227) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4227 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4227 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 12686 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4227) (w := 4096 * q + 2113) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 6343 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 12686) (w := 12288 * q + 6343) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 19034 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 6343) (w := 6144 * q + 3171) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 9517 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 19034) (w := 18432 * q + 9517) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 28556 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 9517) (w := 9216 * q + 4758) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 14278 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 28556) (w := 27648 * q + 14278) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 7139 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 14278) (w := 13824 * q + 7139) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 21422 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 7139) (w := 6912 * q + 3569) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 10711 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 21422) (w := 20736 * q + 10711) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 32138 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 10711) (w := 10368 * q + 5355) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 16069 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 32138) (w := 31104 * q + 16069) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 48212 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 16069) (w := 15552 * q + 8034) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 24106 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 48212) (w := 46656 * q + 24106) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 12053 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 24106) (w := 23328 * q + 12053) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 36164 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 12053) (w := 11664 * q + 6026) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 18082 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 36164) (w := 34992 * q + 18082) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 9041 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 18082) (w := 17496 * q + 9041) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 27128 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 9041) (w := 8748 * q + 4520) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 13564 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 27128) (w := 26244 * q + 13564) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 6782 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 13564) (w := 13122 * q + 6782) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3391 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 6782) (w := 6561 * q + 3391) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4359 (x : ℕ) (h : x % 8192 = 4359) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4359 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4359 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 13082 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4359) (w := 4096 * q + 2179) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 6541 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 13082) (w := 12288 * q + 6541) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 19628 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 6541) (w := 6144 * q + 3270) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 9814 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 19628) (w := 18432 * q + 9814) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 4907 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 9814) (w := 9216 * q + 4907) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 14726 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 4907) (w := 4608 * q + 2453) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 7363 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 14726) (w := 13824 * q + 7363) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 22094 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 7363) (w := 6912 * q + 3681) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 11047 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 22094) (w := 20736 * q + 11047) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 33146 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 11047) (w := 10368 * q + 5523) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 16573 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 33146) (w := 31104 * q + 16573) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 49724 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 16573) (w := 15552 * q + 8286) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 24862 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 49724) (w := 46656 * q + 24862) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 12431 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 24862) (w := 23328 * q + 12431) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 37298 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 12431) (w := 11664 * q + 6215) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 18649 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 37298) (w := 34992 * q + 18649) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 55952 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 18649) (w := 17496 * q + 9324) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 27976 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 55952) (w := 52488 * q + 27976) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 13988 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 27976) (w := 26244 * q + 13988) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 6994 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 13988) (w := 13122 * q + 6994) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3497 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 6994) (w := 6561 * q + 3497) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4411 (x : ℕ) (h : x % 8192 = 4411) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4411 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4411 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 13238 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4411) (w := 4096 * q + 2205) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 6619 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 13238) (w := 12288 * q + 6619) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 19862 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 6619) (w := 6144 * q + 3309) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 9931 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 19862) (w := 18432 * q + 9931) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 29798 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 9931) (w := 9216 * q + 4965) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 14899 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 29798) (w := 27648 * q + 14899) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 44702 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 14899) (w := 13824 * q + 7449) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 22351 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 44702) (w := 41472 * q + 22351) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 67058 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 22351) (w := 20736 * q + 11175) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 33529 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 67058) (w := 62208 * q + 33529) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 100592 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 33529) (w := 31104 * q + 16764) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 50296 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 100592) (w := 93312 * q + 50296) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 25148 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 50296) (w := 46656 * q + 25148) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 12574 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 25148) (w := 23328 * q + 12574) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 6287 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 12574) (w := 11664 * q + 6287) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 18866 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 6287) (w := 5832 * q + 3143) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 9433 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 18866) (w := 17496 * q + 9433) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 28304 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 9433) (w := 8748 * q + 4716) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 14152 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 28304) (w := 26244 * q + 14152) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 7076 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 14152) (w := 13122 * q + 7076) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3538 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 7076) (w := 6561 * q + 3538) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4611 (x : ℕ) (h : x % 8192 = 4611) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4611 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4611 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 13838 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4611) (w := 4096 * q + 2305) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 6919 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 13838) (w := 12288 * q + 6919) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 20762 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 6919) (w := 6144 * q + 3459) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 10381 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 20762) (w := 18432 * q + 10381) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 31148 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 10381) (w := 9216 * q + 5190) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 15574 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 31148) (w := 27648 * q + 15574) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 7787 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 15574) (w := 13824 * q + 7787) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 23366 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 7787) (w := 6912 * q + 3893) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 11683 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 23366) (w := 20736 * q + 11683) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 35054 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 11683) (w := 10368 * q + 5841) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 17527 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 35054) (w := 31104 * q + 17527) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 52586 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 17527) (w := 15552 * q + 8763) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 26293 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 52586) (w := 46656 * q + 26293) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 78884 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 26293) (w := 23328 * q + 13146) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 39442 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 78884) (w := 69984 * q + 39442) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 19721 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 39442) (w := 34992 * q + 19721) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 59168 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 19721) (w := 17496 * q + 9860) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 29584 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 59168) (w := 52488 * q + 29584) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 14792 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 29584) (w := 26244 * q + 14792) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 7396 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 14792) (w := 13122 * q + 7396) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3698 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 7396) (w := 6561 * q + 3698) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4707 (x : ℕ) (h : x % 8192 = 4707) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4707 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4707 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 14126 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4707) (w := 4096 * q + 2353) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 7063 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 14126) (w := 12288 * q + 7063) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 21194 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 7063) (w := 6144 * q + 3531) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 10597 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 21194) (w := 18432 * q + 10597) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 31796 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 10597) (w := 9216 * q + 5298) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 15898 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 31796) (w := 27648 * q + 15898) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 7949 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 15898) (w := 13824 * q + 7949) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 23852 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 7949) (w := 6912 * q + 3974) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 11926 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 23852) (w := 20736 * q + 11926) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 5963 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 11926) (w := 10368 * q + 5963) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 17894 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 5963) (w := 5184 * q + 2981) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 8947 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 17894) (w := 15552 * q + 8947) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 26846 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 8947) (w := 7776 * q + 4473) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 13423 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 26846) (w := 23328 * q + 13423) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 40274 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 13423) (w := 11664 * q + 6711) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 20137 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 40274) (w := 34992 * q + 20137) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 60416 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 20137) (w := 17496 * q + 10068) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 30208 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 60416) (w := 52488 * q + 30208) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 15104 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 30208) (w := 26244 * q + 15104) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 7552 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 15104) (w := 13122 * q + 7552) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3776 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 7552) (w := 6561 * q + 3776) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4731 (x : ℕ) (h : x % 8192 = 4731) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4731 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4731 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 14198 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4731) (w := 4096 * q + 2365) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 7099 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 14198) (w := 12288 * q + 7099) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 21302 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 7099) (w := 6144 * q + 3549) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 10651 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 21302) (w := 18432 * q + 10651) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 31958 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 10651) (w := 9216 * q + 5325) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 15979 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 31958) (w := 27648 * q + 15979) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 47942 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 15979) (w := 13824 * q + 7989) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 23971 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 47942) (w := 41472 * q + 23971) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 71918 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 23971) (w := 20736 * q + 11985) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 35959 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 71918) (w := 62208 * q + 35959) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 107882 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 35959) (w := 31104 * q + 17979) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 53941 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 107882) (w := 93312 * q + 53941) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 279936 * q + 161828 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 93312 * q + 53941) (w := 46656 * q + 26970) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 80914 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 279936 * q + 161828) (w := 139968 * q + 80914) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 40457 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 80914) (w := 69984 * q + 40457) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 209952 * q + 121376 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 69984 * q + 40457) (w := 34992 * q + 20228) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 60688 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 209952 * q + 121376) (w := 104976 * q + 60688) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 30344 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 60688) (w := 52488 * q + 30344) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 15172 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 30344) (w := 26244 * q + 15172) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 7586 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 15172) (w := 13122 * q + 7586) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3793 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 7586) (w := 6561 * q + 3793) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4779 (x : ℕ) (h : x % 8192 = 4779) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4779 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4779 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 14342 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4779) (w := 4096 * q + 2389) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 7171 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 14342) (w := 12288 * q + 7171) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 21518 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 7171) (w := 6144 * q + 3585) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 10759 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 21518) (w := 18432 * q + 10759) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 32282 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 10759) (w := 9216 * q + 5379) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 16141 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 32282) (w := 27648 * q + 16141) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 48428 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 16141) (w := 13824 * q + 8070) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 24214 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 48428) (w := 41472 * q + 24214) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 12107 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 24214) (w := 20736 * q + 12107) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 36326 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 12107) (w := 10368 * q + 6053) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 18163 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 36326) (w := 31104 * q + 18163) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 54494 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 18163) (w := 15552 * q + 9081) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 27247 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 54494) (w := 46656 * q + 27247) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 81746 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 27247) (w := 23328 * q + 13623) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 40873 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 81746) (w := 69984 * q + 40873) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 209952 * q + 122624 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 69984 * q + 40873) (w := 34992 * q + 20436) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 61312 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 209952 * q + 122624) (w := 104976 * q + 61312) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 30656 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 61312) (w := 52488 * q + 30656) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 15328 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 30656) (w := 26244 * q + 15328) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 7664 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 15328) (w := 13122 * q + 7664) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3832 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 7664) (w := 6561 * q + 3832) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4843 (x : ℕ) (h : x % 8192 = 4843) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4843 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4843 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 14534 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4843) (w := 4096 * q + 2421) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 7267 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 14534) (w := 12288 * q + 7267) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 21806 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 7267) (w := 6144 * q + 3633) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 10903 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 21806) (w := 18432 * q + 10903) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 32714 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 10903) (w := 9216 * q + 5451) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 16357 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 32714) (w := 27648 * q + 16357) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 49076 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 16357) (w := 13824 * q + 8178) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 24538 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 49076) (w := 41472 * q + 24538) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 12269 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 24538) (w := 20736 * q + 12269) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 36812 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 12269) (w := 10368 * q + 6134) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 18406 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 36812) (w := 31104 * q + 18406) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 9203 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 18406) (w := 15552 * q + 9203) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 27614 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 9203) (w := 7776 * q + 4601) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 13807 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 27614) (w := 23328 * q + 13807) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 41426 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 13807) (w := 11664 * q + 6903) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 20713 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 41426) (w := 34992 * q + 20713) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 62144 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 20713) (w := 17496 * q + 10356) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 31072 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 62144) (w := 52488 * q + 31072) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 15536 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 31072) (w := 26244 * q + 15536) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 7768 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 15536) (w := 13122 * q + 7768) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3884 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 7768) (w := 6561 * q + 3884) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_4871 (x : ℕ) (h : x % 8192 = 4871) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 4871 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 4871 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 14618 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 4871) (w := 4096 * q + 2435) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 7309 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 14618) (w := 12288 * q + 7309) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 21932 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 7309) (w := 6144 * q + 3654) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 10966 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 21932) (w := 18432 * q + 10966) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 5483 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 10966) (w := 9216 * q + 5483) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 16454 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 5483) (w := 4608 * q + 2741) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 8227 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 16454) (w := 13824 * q + 8227) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 24686 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 8227) (w := 6912 * q + 4113) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 12343 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 24686) (w := 20736 * q + 12343) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 37034 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 12343) (w := 10368 * q + 6171) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 18517 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 37034) (w := 31104 * q + 18517) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 55556 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 18517) (w := 15552 * q + 9258) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 27778 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 55556) (w := 46656 * q + 27778) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 13889 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 27778) (w := 23328 * q + 13889) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 41672 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 13889) (w := 11664 * q + 6944) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 20836 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 41672) (w := 34992 * q + 20836) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 10418 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 20836) (w := 17496 * q + 10418) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 5209 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 10418) (w := 8748 * q + 5209) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 15632 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 5209) (w := 4374 * q + 2604) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 7816 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 15632) (w := 13122 * q + 7816) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 3908 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 7816) (w := 6561 * q + 3908) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_5123 (x : ℕ) (h : x % 8192 = 5123) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 5123 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 5123 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 15374 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 5123) (w := 4096 * q + 2561) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 7687 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 15374) (w := 12288 * q + 7687) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 23066 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 7687) (w := 6144 * q + 3843) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 11533 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 23066) (w := 18432 * q + 11533) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 34604 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 11533) (w := 9216 * q + 5766) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 17302 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 34604) (w := 27648 * q + 17302) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 8651 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 17302) (w := 13824 * q + 8651) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 25958 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 8651) (w := 6912 * q + 4325) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 12979 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 25958) (w := 20736 * q + 12979) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 38942 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 12979) (w := 10368 * q + 6489) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 19471 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 38942) (w := 31104 * q + 19471) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 58418 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 19471) (w := 15552 * q + 9735) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 29209 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 58418) (w := 46656 * q + 29209) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 87632 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 29209) (w := 23328 * q + 14604) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 43816 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 87632) (w := 69984 * q + 43816) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 21908 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 43816) (w := 34992 * q + 21908) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 10954 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 21908) (w := 17496 * q + 10954) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 5477 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 10954) (w := 8748 * q + 5477) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 16436 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 5477) (w := 4374 * q + 2738) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 8218 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 16436) (w := 13122 * q + 8218) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4109 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 8218) (w := 6561 * q + 4109) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_5219 (x : ℕ) (h : x % 8192 = 5219) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 5219 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 5219 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 15662 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 5219) (w := 4096 * q + 2609) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 7831 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 15662) (w := 12288 * q + 7831) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 23498 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 7831) (w := 6144 * q + 3915) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 11749 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 23498) (w := 18432 * q + 11749) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 35252 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 11749) (w := 9216 * q + 5874) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 17626 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 35252) (w := 27648 * q + 17626) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 8813 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 17626) (w := 13824 * q + 8813) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 26444 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 8813) (w := 6912 * q + 4406) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 13222 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 26444) (w := 20736 * q + 13222) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 6611 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 13222) (w := 10368 * q + 6611) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 19838 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 6611) (w := 5184 * q + 3305) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 9919 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 19838) (w := 15552 * q + 9919) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 29762 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 9919) (w := 7776 * q + 4959) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 14881 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 29762) (w := 23328 * q + 14881) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 44648 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 14881) (w := 11664 * q + 7440) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 22324 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 44648) (w := 34992 * q + 22324) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 11162 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 22324) (w := 17496 * q + 11162) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 5581 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 11162) (w := 8748 * q + 5581) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 16748 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 5581) (w := 4374 * q + 2790) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 8374 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 16748) (w := 13122 * q + 8374) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4187 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 8374) (w := 6561 * q + 4187) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_5319 (x : ℕ) (h : x % 8192 = 5319) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 5319 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 5319 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 15962 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 5319) (w := 4096 * q + 2659) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 7981 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 15962) (w := 12288 * q + 7981) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 23948 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 7981) (w := 6144 * q + 3990) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 11974 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 23948) (w := 18432 * q + 11974) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 5987 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 11974) (w := 9216 * q + 5987) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 17966 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 5987) (w := 4608 * q + 2993) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 8983 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 17966) (w := 13824 * q + 8983) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 26954 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 8983) (w := 6912 * q + 4491) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 13477 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 26954) (w := 20736 * q + 13477) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 40436 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 13477) (w := 10368 * q + 6738) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 20218 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 40436) (w := 31104 * q + 20218) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 10109 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 20218) (w := 15552 * q + 10109) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 30332 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 10109) (w := 7776 * q + 5054) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 15166 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 30332) (w := 23328 * q + 15166) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 7583 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 15166) (w := 11664 * q + 7583) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 22754 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 7583) (w := 5832 * q + 3791) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 11377 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 22754) (w := 17496 * q + 11377) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 34136 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 11377) (w := 8748 * q + 5688) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 17068 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 34136) (w := 26244 * q + 17068) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 8534 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 17068) (w := 13122 * q + 8534) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4267 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 8534) (w := 6561 * q + 4267) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_5355 (x : ℕ) (h : x % 8192 = 5355) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 5355 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 5355 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 16070 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 5355) (w := 4096 * q + 2677) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 8035 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 16070) (w := 12288 * q + 8035) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 24110 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 8035) (w := 6144 * q + 4017) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 12055 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 24110) (w := 18432 * q + 12055) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 36170 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 12055) (w := 9216 * q + 6027) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 18085 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 36170) (w := 27648 * q + 18085) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 54260 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 18085) (w := 13824 * q + 9042) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 27130 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 54260) (w := 41472 * q + 27130) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 13565 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 27130) (w := 20736 * q + 13565) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 40700 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 13565) (w := 10368 * q + 6782) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 20350 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 40700) (w := 31104 * q + 20350) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 10175 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 20350) (w := 15552 * q + 10175) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 30530 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 10175) (w := 7776 * q + 5087) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 15265 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 30530) (w := 23328 * q + 15265) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 45800 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 15265) (w := 11664 * q + 7632) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 22900 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 45800) (w := 34992 * q + 22900) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 11450 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 22900) (w := 17496 * q + 11450) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 5725 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 11450) (w := 8748 * q + 5725) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 17180 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 5725) (w := 4374 * q + 2862) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 8590 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 17180) (w := 13122 * q + 8590) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4295 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 8590) (w := 6561 * q + 4295) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_5387 (x : ℕ) (h : x % 8192 = 5387) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 5387 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 5387 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 16166 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 5387) (w := 4096 * q + 2693) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 8083 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 16166) (w := 12288 * q + 8083) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 24254 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 8083) (w := 6144 * q + 4041) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 12127 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 24254) (w := 18432 * q + 12127) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 36386 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 12127) (w := 9216 * q + 6063) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 18193 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 36386) (w := 27648 * q + 18193) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 54584 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 18193) (w := 13824 * q + 9096) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 27292 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 54584) (w := 41472 * q + 27292) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 13646 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 27292) (w := 20736 * q + 13646) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 6823 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 13646) (w := 10368 * q + 6823) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 20474 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 6823) (w := 5184 * q + 3411) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 10237 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 20474) (w := 15552 * q + 10237) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 30716 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 10237) (w := 7776 * q + 5118) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 15358 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 30716) (w := 23328 * q + 15358) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 7679 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 15358) (w := 11664 * q + 7679) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 23042 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 7679) (w := 5832 * q + 3839) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 11521 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 23042) (w := 17496 * q + 11521) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 34568 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 11521) (w := 8748 * q + 5760) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 17284 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 34568) (w := 26244 * q + 17284) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 8642 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 17284) (w := 13122 * q + 8642) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4321 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 8642) (w := 6561 * q + 4321) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_5659 (x : ℕ) (h : x % 8192 = 5659) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 5659 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 5659 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 16982 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 5659) (w := 4096 * q + 2829) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 8491 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 16982) (w := 12288 * q + 8491) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 25478 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 8491) (w := 6144 * q + 4245) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 12739 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 25478) (w := 18432 * q + 12739) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 38222 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 12739) (w := 9216 * q + 6369) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 19111 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 38222) (w := 27648 * q + 19111) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 57338 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 19111) (w := 13824 * q + 9555) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 28669 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 57338) (w := 41472 * q + 28669) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 86012 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 28669) (w := 20736 * q + 14334) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 43006 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 86012) (w := 62208 * q + 43006) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 21503 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 43006) (w := 31104 * q + 21503) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 64514 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 21503) (w := 15552 * q + 10751) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 32257 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 64514) (w := 46656 * q + 32257) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 96776 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 32257) (w := 23328 * q + 16128) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 48388 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 96776) (w := 69984 * q + 48388) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 24194 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 48388) (w := 34992 * q + 24194) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 12097 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 24194) (w := 17496 * q + 12097) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 36296 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 12097) (w := 8748 * q + 6048) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 18148 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 36296) (w := 26244 * q + 18148) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 9074 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 18148) (w := 13122 * q + 9074) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4537 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 9074) (w := 6561 * q + 4537) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_5675 (x : ℕ) (h : x % 8192 = 5675) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 5675 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 5675 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 17030 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 5675) (w := 4096 * q + 2837) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 8515 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 17030) (w := 12288 * q + 8515) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 25550 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 8515) (w := 6144 * q + 4257) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 12775 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 25550) (w := 18432 * q + 12775) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 38330 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 12775) (w := 9216 * q + 6387) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 19165 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 38330) (w := 27648 * q + 19165) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 57500 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 19165) (w := 13824 * q + 9582) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 28750 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 57500) (w := 41472 * q + 28750) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 14375 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 28750) (w := 20736 * q + 14375) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 43130 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 14375) (w := 10368 * q + 7187) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 21565 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 43130) (w := 31104 * q + 21565) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 64700 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 21565) (w := 15552 * q + 10782) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 32350 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 64700) (w := 46656 * q + 32350) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 16175 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 32350) (w := 23328 * q + 16175) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 48530 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 16175) (w := 11664 * q + 8087) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 24265 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 48530) (w := 34992 * q + 24265) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 72800 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 24265) (w := 17496 * q + 12132) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 36400 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 72800) (w := 52488 * q + 36400) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 18200 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 36400) (w := 26244 * q + 18200) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 9100 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 18200) (w := 13122 * q + 9100) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4550 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 9100) (w := 6561 * q + 4550) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_5891 (x : ℕ) (h : x % 8192 = 5891) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 5891 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 5891 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 17678 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 5891) (w := 4096 * q + 2945) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 8839 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 17678) (w := 12288 * q + 8839) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 26522 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 8839) (w := 6144 * q + 4419) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 13261 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 26522) (w := 18432 * q + 13261) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 39788 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 13261) (w := 9216 * q + 6630) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 19894 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 39788) (w := 27648 * q + 19894) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 9947 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 19894) (w := 13824 * q + 9947) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 29846 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 9947) (w := 6912 * q + 4973) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 14923 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 29846) (w := 20736 * q + 14923) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 44774 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 14923) (w := 10368 * q + 7461) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 22387 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 44774) (w := 31104 * q + 22387) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 67166 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 22387) (w := 15552 * q + 11193) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 33583 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 67166) (w := 46656 * q + 33583) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 100754 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 33583) (w := 23328 * q + 16791) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 50377 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 100754) (w := 69984 * q + 50377) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 209952 * q + 151136 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 69984 * q + 50377) (w := 34992 * q + 25188) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 75568 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 209952 * q + 151136) (w := 104976 * q + 75568) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 37784 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 75568) (w := 52488 * q + 37784) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 18892 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 37784) (w := 26244 * q + 18892) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 9446 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 18892) (w := 13122 * q + 9446) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4723 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 9446) (w := 6561 * q + 4723) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_5955 (x : ℕ) (h : x % 8192 = 5955) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 5955 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 5955 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 17870 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 5955) (w := 4096 * q + 2977) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 8935 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 17870) (w := 12288 * q + 8935) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 26810 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 8935) (w := 6144 * q + 4467) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 13405 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 26810) (w := 18432 * q + 13405) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 40220 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 13405) (w := 9216 * q + 6702) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 20110 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 40220) (w := 27648 * q + 20110) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 10055 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 20110) (w := 13824 * q + 10055) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 30170 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 10055) (w := 6912 * q + 5027) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 15085 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 30170) (w := 20736 * q + 15085) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 45260 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 15085) (w := 10368 * q + 7542) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 22630 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 45260) (w := 31104 * q + 22630) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 11315 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 22630) (w := 15552 * q + 11315) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 33950 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 11315) (w := 7776 * q + 5657) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 16975 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 33950) (w := 23328 * q + 16975) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 50930 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 16975) (w := 11664 * q + 8487) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 25465 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 50930) (w := 34992 * q + 25465) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 76400 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 25465) (w := 17496 * q + 12732) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 38200 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 76400) (w := 52488 * q + 38200) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 19100 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 38200) (w := 26244 * q + 19100) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 9550 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 19100) (w := 13122 * q + 9550) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4775 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 9550) (w := 6561 * q + 4775) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_6075 (x : ℕ) (h : x % 8192 = 6075) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 6075 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 6075 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 18230 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 6075) (w := 4096 * q + 3037) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 9115 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 18230) (w := 12288 * q + 9115) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 27350 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 9115) (w := 6144 * q + 4557) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 13675 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 27350) (w := 18432 * q + 13675) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 41030 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 13675) (w := 9216 * q + 6837) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 20515 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 41030) (w := 27648 * q + 20515) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 61550 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 20515) (w := 13824 * q + 10257) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 30775 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 61550) (w := 41472 * q + 30775) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 92330 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 30775) (w := 20736 * q + 15387) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 46165 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 92330) (w := 62208 * q + 46165) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 138500 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 46165) (w := 31104 * q + 23082) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 69250 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 138500) (w := 93312 * q + 69250) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 34625 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 69250) (w := 46656 * q + 34625) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 103880 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 34625) (w := 23328 * q + 17312) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 51940 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 103880) (w := 69984 * q + 51940) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 25970 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 51940) (w := 34992 * q + 25970) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 12985 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 25970) (w := 17496 * q + 12985) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 38960 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 12985) (w := 8748 * q + 6492) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 19480 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 38960) (w := 26244 * q + 19480) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 9740 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 19480) (w := 13122 * q + 9740) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4870 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 9740) (w := 6561 * q + 4870) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_6151 (x : ℕ) (h : x % 8192 = 6151) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 6151 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 6151 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 18458 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 6151) (w := 4096 * q + 3075) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 9229 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 18458) (w := 12288 * q + 9229) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 27692 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 9229) (w := 6144 * q + 4614) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 13846 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 27692) (w := 18432 * q + 13846) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 6923 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 13846) (w := 9216 * q + 6923) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 20774 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 6923) (w := 4608 * q + 3461) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 10387 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 20774) (w := 13824 * q + 10387) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 31166 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 10387) (w := 6912 * q + 5193) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 15583 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 31166) (w := 20736 * q + 15583) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 46754 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 15583) (w := 10368 * q + 7791) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 23377 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 46754) (w := 31104 * q + 23377) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 70136 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 23377) (w := 15552 * q + 11688) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 35068 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 70136) (w := 46656 * q + 35068) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 17534 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 35068) (w := 23328 * q + 17534) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 8767 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 17534) (w := 11664 * q + 8767) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 26306 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 8767) (w := 5832 * q + 4383) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 13153 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 26306) (w := 17496 * q + 13153) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 39464 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 13153) (w := 8748 * q + 6576) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 19732 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 39464) (w := 26244 * q + 19732) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 9866 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 19732) (w := 13122 * q + 9866) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4933 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 9866) (w := 6561 * q + 4933) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_6187 (x : ℕ) (h : x % 8192 = 6187) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 6187 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 6187 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 18566 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 6187) (w := 4096 * q + 3093) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 9283 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 18566) (w := 12288 * q + 9283) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 27854 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 9283) (w := 6144 * q + 4641) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 13927 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 27854) (w := 18432 * q + 13927) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 41786 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 13927) (w := 9216 * q + 6963) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 20893 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 41786) (w := 27648 * q + 20893) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 62684 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 20893) (w := 13824 * q + 10446) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 31342 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 62684) (w := 41472 * q + 31342) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 15671 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 31342) (w := 20736 * q + 15671) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 47018 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 15671) (w := 10368 * q + 7835) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 23509 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 47018) (w := 31104 * q + 23509) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 70532 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 23509) (w := 15552 * q + 11754) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 35266 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 70532) (w := 46656 * q + 35266) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 17633 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 35266) (w := 23328 * q + 17633) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 52904 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 17633) (w := 11664 * q + 8816) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 26452 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 52904) (w := 34992 * q + 26452) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 13226 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 26452) (w := 17496 * q + 13226) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 6613 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 13226) (w := 8748 * q + 6613) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 19844 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 6613) (w := 4374 * q + 3306) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 9922 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 19844) (w := 13122 * q + 9922) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 4961 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 9922) (w := 6561 * q + 4961) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_6235 (x : ℕ) (h : x % 8192 = 6235) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 6235 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 6235 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 18710 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 6235) (w := 4096 * q + 3117) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 9355 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 18710) (w := 12288 * q + 9355) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 28070 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 9355) (w := 6144 * q + 4677) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 14035 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 28070) (w := 18432 * q + 14035) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 42110 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 14035) (w := 9216 * q + 7017) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 21055 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 42110) (w := 27648 * q + 21055) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 63170 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 21055) (w := 13824 * q + 10527) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 31585 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 63170) (w := 41472 * q + 31585) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 94760 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 31585) (w := 20736 * q + 15792) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 47380 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 94760) (w := 62208 * q + 47380) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 23690 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 47380) (w := 31104 * q + 23690) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 11845 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 23690) (w := 15552 * q + 11845) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 35540 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 11845) (w := 7776 * q + 5922) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 17770 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 35540) (w := 23328 * q + 17770) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 8885 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 17770) (w := 11664 * q + 8885) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 26660 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 8885) (w := 5832 * q + 4442) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 13330 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 26660) (w := 17496 * q + 13330) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 6665 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 13330) (w := 8748 * q + 6665) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 20000 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 6665) (w := 4374 * q + 3332) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 10000 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 20000) (w := 13122 * q + 10000) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5000 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 10000) (w := 6561 * q + 5000) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_6467 (x : ℕ) (h : x % 8192 = 6467) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 6467 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 6467 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 19406 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 6467) (w := 4096 * q + 3233) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 9703 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 19406) (w := 12288 * q + 9703) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 29114 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 9703) (w := 6144 * q + 4851) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 14557 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 29114) (w := 18432 * q + 14557) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 43676 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 14557) (w := 9216 * q + 7278) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 21838 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 43676) (w := 27648 * q + 21838) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 10919 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 21838) (w := 13824 * q + 10919) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 32762 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 10919) (w := 6912 * q + 5459) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 16381 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 32762) (w := 20736 * q + 16381) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 49148 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 16381) (w := 10368 * q + 8190) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 24574 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 49148) (w := 31104 * q + 24574) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 12287 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 24574) (w := 15552 * q + 12287) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 36866 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 12287) (w := 7776 * q + 6143) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 18433 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 36866) (w := 23328 * q + 18433) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 55304 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 18433) (w := 11664 * q + 9216) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 27652 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 55304) (w := 34992 * q + 27652) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 13826 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 27652) (w := 17496 * q + 13826) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 6913 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 13826) (w := 8748 * q + 6913) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 20744 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 6913) (w := 4374 * q + 3456) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 10372 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 20744) (w := 13122 * q + 10372) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5186 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 10372) (w := 6561 * q + 5186) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_6499 (x : ℕ) (h : x % 8192 = 6499) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 6499 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 6499 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 19502 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 6499) (w := 4096 * q + 3249) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 9751 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 19502) (w := 12288 * q + 9751) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 29258 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 9751) (w := 6144 * q + 4875) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 14629 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 29258) (w := 18432 * q + 14629) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 43892 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 14629) (w := 9216 * q + 7314) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 21946 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 43892) (w := 27648 * q + 21946) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 10973 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 21946) (w := 13824 * q + 10973) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 32924 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 10973) (w := 6912 * q + 5486) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 16462 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 32924) (w := 20736 * q + 16462) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 8231 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 16462) (w := 10368 * q + 8231) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 24698 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 8231) (w := 5184 * q + 4115) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 12349 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 24698) (w := 15552 * q + 12349) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 37052 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 12349) (w := 7776 * q + 6174) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 18526 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 37052) (w := 23328 * q + 18526) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 9263 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 18526) (w := 11664 * q + 9263) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 27794 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 9263) (w := 5832 * q + 4631) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 13897 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 27794) (w := 17496 * q + 13897) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 41696 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 13897) (w := 8748 * q + 6948) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 20848 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 41696) (w := 26244 * q + 20848) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 10424 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 20848) (w := 13122 * q + 10424) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5212 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 10424) (w := 6561 * q + 5212) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_6635 (x : ℕ) (h : x % 8192 = 6635) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 6635 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 6635 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 19910 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 6635) (w := 4096 * q + 3317) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 9955 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 19910) (w := 12288 * q + 9955) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 29870 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 9955) (w := 6144 * q + 4977) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 14935 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 29870) (w := 18432 * q + 14935) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 44810 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 14935) (w := 9216 * q + 7467) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 22405 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 44810) (w := 27648 * q + 22405) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 67220 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 22405) (w := 13824 * q + 11202) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 33610 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 67220) (w := 41472 * q + 33610) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 16805 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 33610) (w := 20736 * q + 16805) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 50420 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 16805) (w := 10368 * q + 8402) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 25210 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 50420) (w := 31104 * q + 25210) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 12605 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 25210) (w := 15552 * q + 12605) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 37820 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 12605) (w := 7776 * q + 6302) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 18910 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 37820) (w := 23328 * q + 18910) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 9455 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 18910) (w := 11664 * q + 9455) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 28370 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 9455) (w := 5832 * q + 4727) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 14185 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 28370) (w := 17496 * q + 14185) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 42560 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 14185) (w := 8748 * q + 7092) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 21280 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 42560) (w := 26244 * q + 21280) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 10640 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 21280) (w := 13122 * q + 10640) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5320 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 10640) (w := 6561 * q + 5320) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_6787 (x : ℕ) (h : x % 8192 = 6787) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 6787 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 6787 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 20366 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 6787) (w := 4096 * q + 3393) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 10183 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 20366) (w := 12288 * q + 10183) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 30554 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 10183) (w := 6144 * q + 5091) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 15277 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 30554) (w := 18432 * q + 15277) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 45836 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 15277) (w := 9216 * q + 7638) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 22918 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 45836) (w := 27648 * q + 22918) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 11459 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 22918) (w := 13824 * q + 11459) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 34382 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 11459) (w := 6912 * q + 5729) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 17191 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 34382) (w := 20736 * q + 17191) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 51578 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 17191) (w := 10368 * q + 8595) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 25789 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 51578) (w := 31104 * q + 25789) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 77372 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 25789) (w := 15552 * q + 12894) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 38686 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 77372) (w := 46656 * q + 38686) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 19343 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 38686) (w := 23328 * q + 19343) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 58034 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 19343) (w := 11664 * q + 9671) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 29017 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 58034) (w := 34992 * q + 29017) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 104976 * q + 87056 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sO (v := 34992 * q + 29017) (w := 17496 * q + 14508) (by ring)]; ring
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 43528 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 104976 * q + 87056) (w := 52488 * q + 43528) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 21764 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 43528) (w := 26244 * q + 21764) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 10882 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 21764) (w := 13122 * q + 10882) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5441 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 10882) (w := 6561 * q + 5441) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_7003 (x : ℕ) (h : x % 8192 = 7003) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 7003 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 7003 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 21014 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 7003) (w := 4096 * q + 3501) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 10507 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 21014) (w := 12288 * q + 10507) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 31526 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 10507) (w := 6144 * q + 5253) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 15763 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 31526) (w := 18432 * q + 15763) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 47294 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 15763) (w := 9216 * q + 7881) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 23647 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 47294) (w := 27648 * q + 23647) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 70946 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 23647) (w := 13824 * q + 11823) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 35473 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 70946) (w := 41472 * q + 35473) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 106424 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 35473) (w := 20736 * q + 17736) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 53212 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 106424) (w := 62208 * q + 53212) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 26606 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 53212) (w := 31104 * q + 26606) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 13303 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 26606) (w := 15552 * q + 13303) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 39914 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 13303) (w := 7776 * q + 6651) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 19957 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 39914) (w := 23328 * q + 19957) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 59876 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 19957) (w := 11664 * q + 9978) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 29938 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 59876) (w := 34992 * q + 29938) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 14969 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 29938) (w := 17496 * q + 14969) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 44912 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 14969) (w := 8748 * q + 7484) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 22456 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 44912) (w := 26244 * q + 22456) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 11228 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 22456) (w := 13122 * q + 11228) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5614 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 11228) (w := 6561 * q + 5614) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_7067 (x : ℕ) (h : x % 8192 = 7067) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 7067 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 7067 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 21206 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 7067) (w := 4096 * q + 3533) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 10603 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 21206) (w := 12288 * q + 10603) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 31814 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 10603) (w := 6144 * q + 5301) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 15907 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 31814) (w := 18432 * q + 15907) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 47726 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 15907) (w := 9216 * q + 7953) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 23863 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 47726) (w := 27648 * q + 23863) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 71594 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 23863) (w := 13824 * q + 11931) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 35797 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 71594) (w := 41472 * q + 35797) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 107396 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 35797) (w := 20736 * q + 17898) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 53698 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 107396) (w := 62208 * q + 53698) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 26849 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 53698) (w := 31104 * q + 26849) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 80552 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 26849) (w := 15552 * q + 13424) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 40276 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 80552) (w := 46656 * q + 40276) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 20138 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 40276) (w := 23328 * q + 20138) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 10069 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 20138) (w := 11664 * q + 10069) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 30212 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 10069) (w := 5832 * q + 5034) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 15106 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 30212) (w := 17496 * q + 15106) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 7553 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 15106) (w := 8748 * q + 7553) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 22664 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 7553) (w := 4374 * q + 3776) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 11332 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 22664) (w := 13122 * q + 11332) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5666 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 11332) (w := 6561 * q + 5666) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_7143 (x : ℕ) (h : x % 8192 = 7143) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 7143 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 7143 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 21434 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 7143) (w := 4096 * q + 3571) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 10717 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 21434) (w := 12288 * q + 10717) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 32156 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 10717) (w := 6144 * q + 5358) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 16078 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 32156) (w := 18432 * q + 16078) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 8039 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 16078) (w := 9216 * q + 8039) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 24122 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 8039) (w := 4608 * q + 4019) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 12061 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 24122) (w := 13824 * q + 12061) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 36188 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 12061) (w := 6912 * q + 6030) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 18094 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 36188) (w := 20736 * q + 18094) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 9047 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 18094) (w := 10368 * q + 9047) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 27146 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 9047) (w := 5184 * q + 4523) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 13573 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 27146) (w := 15552 * q + 13573) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 40724 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 13573) (w := 7776 * q + 6786) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 20362 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 40724) (w := 23328 * q + 20362) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 10181 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 20362) (w := 11664 * q + 10181) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 30548 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 10181) (w := 5832 * q + 5090) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 15274 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 30548) (w := 17496 * q + 15274) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 7637 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 15274) (w := 8748 * q + 7637) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 22916 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 7637) (w := 4374 * q + 3818) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 11458 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 22916) (w := 13122 * q + 11458) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5729 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 11458) (w := 6561 * q + 5729) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_7299 (x : ℕ) (h : x % 8192 = 7299) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 7299 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 7299 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 21902 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 7299) (w := 4096 * q + 3649) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 10951 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 21902) (w := 12288 * q + 10951) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 32858 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 10951) (w := 6144 * q + 5475) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 16429 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 32858) (w := 18432 * q + 16429) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 49292 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 16429) (w := 9216 * q + 8214) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 24646 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 49292) (w := 27648 * q + 24646) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 12323 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 24646) (w := 13824 * q + 12323) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 36974 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 12323) (w := 6912 * q + 6161) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 18487 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 36974) (w := 20736 * q + 18487) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 55466 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 18487) (w := 10368 * q + 9243) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 27733 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 55466) (w := 31104 * q + 27733) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 83204 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 27733) (w := 15552 * q + 13866) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 41602 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 83204) (w := 46656 * q + 41602) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 20801 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 41602) (w := 23328 * q + 20801) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 62408 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 20801) (w := 11664 * q + 10400) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 31204 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 62408) (w := 34992 * q + 31204) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 15602 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 31204) (w := 17496 * q + 15602) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 7801 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 15602) (w := 8748 * q + 7801) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 23408 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 7801) (w := 4374 * q + 3900) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 11704 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 23408) (w := 13122 * q + 11704) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5852 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 11704) (w := 6561 * q + 5852) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_7467 (x : ℕ) (h : x % 8192 = 7467) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 7467 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 7467 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 22406 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 7467) (w := 4096 * q + 3733) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 11203 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 22406) (w := 12288 * q + 11203) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 33614 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 11203) (w := 6144 * q + 5601) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 16807 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 33614) (w := 18432 * q + 16807) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 50426 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 16807) (w := 9216 * q + 8403) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 25213 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 50426) (w := 27648 * q + 25213) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 75644 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 25213) (w := 13824 * q + 12606) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 37822 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 75644) (w := 41472 * q + 37822) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 18911 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 37822) (w := 20736 * q + 18911) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 56738 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 18911) (w := 10368 * q + 9455) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 28369 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 56738) (w := 31104 * q + 28369) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 85112 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 28369) (w := 15552 * q + 14184) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 42556 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 85112) (w := 46656 * q + 42556) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 21278 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 42556) (w := 23328 * q + 21278) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 10639 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 21278) (w := 11664 * q + 10639) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 31922 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 10639) (w := 5832 * q + 5319) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 15961 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 31922) (w := 17496 * q + 15961) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 47888 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 15961) (w := 8748 * q + 7980) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 23944 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 47888) (w := 26244 * q + 23944) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 11972 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 23944) (w := 13122 * q + 11972) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5986 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 11972) (w := 6561 * q + 5986) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_7483 (x : ℕ) (h : x % 8192 = 7483) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 7483 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 7483 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 22454 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 7483) (w := 4096 * q + 3741) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 11227 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 22454) (w := 12288 * q + 11227) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 33686 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 11227) (w := 6144 * q + 5613) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 16843 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 33686) (w := 18432 * q + 16843) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 50534 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 16843) (w := 9216 * q + 8421) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 25267 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 50534) (w := 27648 * q + 25267) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 75806 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 25267) (w := 13824 * q + 12633) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 37903 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 75806) (w := 41472 * q + 37903) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 113714 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 37903) (w := 20736 * q + 18951) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 56857 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 113714) (w := 62208 * q + 56857) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 186624 * q + 170576 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 62208 * q + 56857) (w := 31104 * q + 28428) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 85288 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 186624 * q + 170576) (w := 93312 * q + 85288) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 42644 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 85288) (w := 46656 * q + 42644) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 21322 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 42644) (w := 23328 * q + 21322) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 10661 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 21322) (w := 11664 * q + 10661) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 31988 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 10661) (w := 5832 * q + 5330) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 15994 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 31988) (w := 17496 * q + 15994) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 8748 * q + 7997 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 17496 * q + 15994) (w := 8748 * q + 7997) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 23996 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sO (v := 8748 * q + 7997) (w := 4374 * q + 3998) (by ring)]; ring
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 11998 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 23996) (w := 13122 * q + 11998) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 5999 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 11998) (w := 6561 * q + 5999) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_7747 (x : ℕ) (h : x % 8192 = 7747) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 7747 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 7747 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 23246 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 7747) (w := 4096 * q + 3873) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 11623 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 23246) (w := 12288 * q + 11623) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 34874 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 11623) (w := 6144 * q + 5811) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 17437 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 34874) (w := 18432 * q + 17437) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 52316 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 17437) (w := 9216 * q + 8718) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 26158 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 52316) (w := 27648 * q + 26158) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 13079 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 26158) (w := 13824 * q + 13079) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 39242 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 13079) (w := 6912 * q + 6539) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 19621 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 39242) (w := 20736 * q + 19621) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 58868 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 19621) (w := 10368 * q + 9810) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 29434 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 58868) (w := 31104 * q + 29434) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 14717 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 29434) (w := 15552 * q + 14717) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 44156 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 14717) (w := 7776 * q + 7358) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 22078 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 44156) (w := 23328 * q + 22078) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 11664 * q + 11039 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 23328 * q + 22078) (w := 11664 * q + 11039) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 33122 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 11664 * q + 11039) (w := 5832 * q + 5519) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 16561 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 33122) (w := 17496 * q + 16561) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 49688 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 16561) (w := 8748 * q + 8280) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 24844 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 49688) (w := 26244 * q + 24844) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 12422 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 24844) (w := 13122 * q + 12422) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 6211 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 12422) (w := 6561 * q + 6211) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_7815 (x : ℕ) (h : x % 8192 = 7815) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 7815 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 7815 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 23450 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 7815) (w := 4096 * q + 3907) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 11725 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 23450) (w := 12288 * q + 11725) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 35180 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 11725) (w := 6144 * q + 5862) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 17590 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 35180) (w := 18432 * q + 17590) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 8795 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 17590) (w := 9216 * q + 8795) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 26390 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 8795) (w := 4608 * q + 4397) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 13195 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 26390) (w := 13824 * q + 13195) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 39590 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 13195) (w := 6912 * q + 6597) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 19795 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 39590) (w := 20736 * q + 19795) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 59390 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 20736 * q + 19795) (w := 10368 * q + 9897) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 29695 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 59390) (w := 31104 * q + 29695) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 89090 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 29695) (w := 15552 * q + 14847) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 44545 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 89090) (w := 46656 * q + 44545) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 139968 * q + 133640 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 46656 * q + 44545) (w := 23328 * q + 22272) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 66820 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 139968 * q + 133640) (w := 69984 * q + 66820) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 33410 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 66820) (w := 34992 * q + 33410) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 16705 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 33410) (w := 17496 * q + 16705) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 50120 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 16705) (w := 8748 * q + 8352) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 25060 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 50120) (w := 26244 * q + 25060) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 12530 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 25060) (w := 13122 * q + 12530) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 6265 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 12530) (w := 6561 * q + 6265) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_7835 (x : ℕ) (h : x % 8192 = 7835) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 7835 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 7835 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 23510 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 7835) (w := 4096 * q + 3917) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 11755 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 23510) (w := 12288 * q + 11755) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 35270 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 11755) (w := 6144 * q + 5877) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 17635 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 35270) (w := 18432 * q + 17635) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 55296 * q + 52910 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 18432 * q + 17635) (w := 9216 * q + 8817) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 26455 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 55296 * q + 52910) (w := 27648 * q + 26455) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 82944 * q + 79370 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 27648 * q + 26455) (w := 13824 * q + 13227) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 39685 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 82944 * q + 79370) (w := 41472 * q + 39685) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 124416 * q + 119060 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 41472 * q + 39685) (w := 20736 * q + 19842) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 62208 * q + 59530 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 124416 * q + 119060) (w := 62208 * q + 59530) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 29765 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 62208 * q + 59530) (w := 31104 * q + 29765) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 93312 * q + 89300 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 31104 * q + 29765) (w := 15552 * q + 14882) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 44650 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 93312 * q + 89300) (w := 46656 * q + 44650) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 22325 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 44650) (w := 23328 * q + 22325) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 66980 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 22325) (w := 11664 * q + 11162) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 33490 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 66980) (w := 34992 * q + 33490) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 16745 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 33490) (w := 17496 * q + 16745) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 50240 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 16745) (w := 8748 * q + 8372) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 25120 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 50240) (w := 26244 * q + 25120) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 12560 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 25120) (w := 13122 * q + 12560) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 6280 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 12560) (w := 6561 * q + 6280) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

lemma OMA.A039508.c13_7911 (x : ℕ) (h : x % 8192 = 7911) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 8192 * q + 7911 := ⟨x / 8192, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 8192 * q + 7911 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 24576 * q + 23738 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 8192 * q + 7911) (w := 4096 * q + 3955) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 12288 * q + 11869 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 24576 * q + 23738) (w := 12288 * q + 11869) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 36864 * q + 35612 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 12288 * q + 11869) (w := 6144 * q + 5934) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 18432 * q + 17806 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 36864 * q + 35612) (w := 18432 * q + 17806) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 9216 * q + 8903 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 18432 * q + 17806) (w := 9216 * q + 8903) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 27648 * q + 26714 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 9216 * q + 8903) (w := 4608 * q + 4451) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 13824 * q + 13357 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 27648 * q + 26714) (w := 13824 * q + 13357) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 41472 * q + 40076 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 13824 * q + 13357) (w := 6912 * q + 6678) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 20736 * q + 20038 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 41472 * q + 40076) (w := 20736 * q + 20038) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 10368 * q + 10019 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 20736 * q + 20038) (w := 10368 * q + 10019) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 31104 * q + 30062 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 10368 * q + 10019) (w := 5184 * q + 5009) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 15552 * q + 15031 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 31104 * q + 30062) (w := 15552 * q + 15031) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 46656 * q + 45098 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 15552 * q + 15031) (w := 7776 * q + 7515) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 23328 * q + 22549 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 46656 * q + 45098) (w := 23328 * q + 22549) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 69984 * q + 67652 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 23328 * q + 22549) (w := 11664 * q + 11274) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 34992 * q + 33826 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 69984 * q + 67652) (w := 34992 * q + 33826) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 17496 * q + 16913 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 34992 * q + 33826) (w := 17496 * q + 16913) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 52488 * q + 50744 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sO (v := 17496 * q + 16913) (w := 8748 * q + 8456) (by ring)]; ring
  have e19 : OMA.S_oeis_a039508.T^[19] x = 26244 * q + 25372 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 52488 * q + 50744) (w := 26244 * q + 25372) (by ring)]
  have e20 : OMA.S_oeis_a039508.T^[20] x = 13122 * q + 12686 := by
    rw [Function.iterate_succ_apply', e19, OMA.A039508.sE (v := 26244 * q + 25372) (w := 13122 * q + 12686) (by ring)]
  have e21 : OMA.S_oeis_a039508.T^[21] x = 6561 * q + 6343 := by
    rw [Function.iterate_succ_apply', e20, OMA.A039508.sE (v := 13122 * q + 12686) (w := 6561 * q + 6343) (by ring)]
  exact ⟨21, Or.inl (by rw [e21]; omega)⟩

theorem OMA.solution : OMA.R_oeis_a039508_R1_H2_R1.H2 := by
  intro x _ _ hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.A039508.c13_27 x h
  · exact OMA.A039508.c13_59 x h
  · exact OMA.A039508.c13_199 x h
  · exact OMA.A039508.c13_267 x h
  · exact OMA.A039508.c13_387 x h
  · exact OMA.A039508.c13_443 x h
  · exact OMA.A039508.c13_539 x h
  · exact OMA.A039508.c13_891 x h
  · exact OMA.A039508.c13_939 x h
  · exact OMA.A039508.c13_955 x h
  · exact OMA.A039508.c13_967 x h
  · exact OMA.A039508.c13_1031 x h
  · exact OMA.A039508.c13_1035 x h
  · exact OMA.A039508.c13_1275 x h
  · exact OMA.A039508.c13_1307 x h
  · exact OMA.A039508.c13_1371 x h
  · exact OMA.A039508.c13_1379 x h
  · exact OMA.A039508.c13_1515 x h
  · exact OMA.A039508.c13_1723 x h
  · exact OMA.A039508.c13_1799 x h
  · exact OMA.A039508.c13_1883 x h
  · exact OMA.A039508.c13_2051 x h
  · exact OMA.A039508.c13_2147 x h
  · exact OMA.A039508.c13_2183 x h
  · exact OMA.A039508.c13_2203 x h
  · exact OMA.A039508.c13_2279 x h
  · exact OMA.A039508.c13_2283 x h
  · exact OMA.A039508.c13_2347 x h
  · exact OMA.A039508.c13_2619 x h
  · exact OMA.A039508.c13_2627 x h
  · exact OMA.A039508.c13_2695 x h
  · exact OMA.A039508.c13_2715 x h
  · exact OMA.A039508.c13_2791 x h
  · exact OMA.A039508.c13_3115 x h
  · exact OMA.A039508.c13_3131 x h
  · exact OMA.A039508.c13_3163 x h
  · exact OMA.A039508.c13_3395 x h
  · exact OMA.A039508.c13_3451 x h
  · exact OMA.A039508.c13_3459 x h
  · exact OMA.A039508.c13_3463 x h
  · exact OMA.A039508.c13_3499 x h
  · exact OMA.A039508.c13_3527 x h
  · exact OMA.A039508.c13_3595 x h
  · exact OMA.A039508.c13_3963 x h
  · exact OMA.A039508.c13_3995 x h
  · exact OMA.A039508.c13_4011 x h
  · exact OMA.A039508.c13_4039 x h
  · exact OMA.A039508.c13_4071 x h
  · exact OMA.A039508.c13_4107 x h
  · exact OMA.A039508.c13_4227 x h
  · exact OMA.A039508.c13_4359 x h
  · exact OMA.A039508.c13_4411 x h
  · exact OMA.A039508.c13_4611 x h
  · exact OMA.A039508.c13_4707 x h
  · exact OMA.A039508.c13_4731 x h
  · exact OMA.A039508.c13_4779 x h
  · exact OMA.A039508.c13_4843 x h
  · exact OMA.A039508.c13_4871 x h
  · exact OMA.A039508.c13_5123 x h
  · exact OMA.A039508.c13_5219 x h
  · exact OMA.A039508.c13_5319 x h
  · exact OMA.A039508.c13_5355 x h
  · exact OMA.A039508.c13_5387 x h
  · exact OMA.A039508.c13_5659 x h
  · exact OMA.A039508.c13_5675 x h
  · exact OMA.A039508.c13_5891 x h
  · exact OMA.A039508.c13_5955 x h
  · exact OMA.A039508.c13_6075 x h
  · exact OMA.A039508.c13_6151 x h
  · exact OMA.A039508.c13_6187 x h
  · exact OMA.A039508.c13_6235 x h
  · exact OMA.A039508.c13_6467 x h
  · exact OMA.A039508.c13_6499 x h
  · exact OMA.A039508.c13_6635 x h
  · exact OMA.A039508.c13_6787 x h
  · exact OMA.A039508.c13_7003 x h
  · exact OMA.A039508.c13_7067 x h
  · exact OMA.A039508.c13_7143 x h
  · exact OMA.A039508.c13_7299 x h
  · exact OMA.A039508.c13_7467 x h
  · exact OMA.A039508.c13_7483 x h
  · exact OMA.A039508.c13_7747 x h
  · exact OMA.A039508.c13_7815 x h
  · exact OMA.A039508.c13_7835 x h
  · exact OMA.A039508.c13_7911 x h
