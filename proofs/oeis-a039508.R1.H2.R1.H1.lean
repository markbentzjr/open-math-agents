import OMAReductions.R_oeis_a039508_R1_H2_R1
import Mathlib

/-! Stopping-time certificates for the `3x + 5` map on the classes `x = 2^j q + r`. -/

lemma OMA.A039508.sE {v w : ℕ} (h : v = 2 * w) : OMA.S_oeis_a039508.T v = w := by
  subst h; unfold OMA.S_oeis_a039508.T; rw [if_pos (by omega)]; omega

lemma OMA.A039508.sO {v w : ℕ} (h : v = 2 * w + 1) : OMA.S_oeis_a039508.T v = 3 * v + 5 := by
  subst h; unfold OMA.S_oeis_a039508.T; rw [if_neg (by omega)]


lemma OMA.A039508.c12_43 (x : ℕ) (h : x % 4096 = 43) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 43 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 43 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 134 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 43) (w := 2048 * q + 21) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 67 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 134) (w := 6144 * q + 67) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 206 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 67) (w := 3072 * q + 33) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 103 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 206) (w := 9216 * q + 103) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 314 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 103) (w := 4608 * q + 51) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 157 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 314) (w := 13824 * q + 157) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 476 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 157) (w := 6912 * q + 78) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 238 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 476) (w := 20736 * q + 238) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 119 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 238) (w := 10368 * q + 119) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 362 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 119) (w := 5184 * q + 59) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 181 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 362) (w := 15552 * q + 181) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 548 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 181) (w := 7776 * q + 90) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 274 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 548) (w := 23328 * q + 274) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 137 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 274) (w := 11664 * q + 137) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 416 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 137) (w := 5832 * q + 68) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 208 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 416) (w := 17496 * q + 208) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 104 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 208) (w := 8748 * q + 104) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 52 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 104) (w := 4374 * q + 52) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 26 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 52) (w := 2187 * q + 26) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_91 (x : ℕ) (h : x % 4096 = 91) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 91 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 91 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 278 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 91) (w := 2048 * q + 45) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 139 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 278) (w := 6144 * q + 139) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 422 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 139) (w := 3072 * q + 69) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 211 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 422) (w := 9216 * q + 211) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 638 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 211) (w := 4608 * q + 105) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 319 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 638) (w := 13824 * q + 319) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 962 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 319) (w := 6912 * q + 159) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 481 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 962) (w := 20736 * q + 481) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 62208 * q + 1448 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 20736 * q + 481) (w := 10368 * q + 240) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 724 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 62208 * q + 1448) (w := 31104 * q + 724) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 362 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 724) (w := 15552 * q + 362) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 181 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 362) (w := 7776 * q + 181) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 548 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 181) (w := 3888 * q + 90) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 274 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 548) (w := 11664 * q + 274) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 137 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 274) (w := 5832 * q + 137) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 416 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 137) (w := 2916 * q + 68) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 208 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 416) (w := 8748 * q + 208) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 104 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 208) (w := 4374 * q + 104) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 52 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 104) (w := 2187 * q + 52) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_299 (x : ℕ) (h : x % 4096 = 299) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 299 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 299 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 902 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 299) (w := 2048 * q + 149) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 451 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 902) (w := 6144 * q + 451) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 1358 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 451) (w := 3072 * q + 225) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 679 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 1358) (w := 9216 * q + 679) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 2042 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 679) (w := 4608 * q + 339) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 1021 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 2042) (w := 13824 * q + 1021) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 3068 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 1021) (w := 6912 * q + 510) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 1534 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 3068) (w := 20736 * q + 1534) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 767 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 1534) (w := 10368 * q + 767) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 2306 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 767) (w := 5184 * q + 383) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 1153 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 2306) (w := 15552 * q + 1153) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 3464 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 1153) (w := 7776 * q + 576) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 1732 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 3464) (w := 23328 * q + 1732) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 866 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 1732) (w := 11664 * q + 866) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 433 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 866) (w := 5832 * q + 433) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 1304 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 433) (w := 2916 * q + 216) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 652 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 1304) (w := 8748 * q + 652) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 326 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 652) (w := 4374 * q + 326) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 163 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 326) (w := 2187 * q + 163) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_323 (x : ℕ) (h : x % 4096 = 323) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 323 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 323 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 974 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 323) (w := 2048 * q + 161) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 487 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 974) (w := 6144 * q + 487) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 1466 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 487) (w := 3072 * q + 243) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 733 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 1466) (w := 9216 * q + 733) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 2204 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 733) (w := 4608 * q + 366) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 1102 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 2204) (w := 13824 * q + 1102) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 551 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 1102) (w := 6912 * q + 551) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 1658 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 551) (w := 3456 * q + 275) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 829 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 1658) (w := 10368 * q + 829) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 2492 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 829) (w := 5184 * q + 414) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 1246 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 2492) (w := 15552 * q + 1246) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 623 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 1246) (w := 7776 * q + 623) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 1874 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 623) (w := 3888 * q + 311) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 937 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 1874) (w := 11664 * q + 937) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 2816 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 937) (w := 5832 * q + 468) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 1408 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 2816) (w := 17496 * q + 1408) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 704 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 1408) (w := 8748 * q + 704) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 352 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 704) (w := 4374 * q + 352) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 176 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 352) (w := 2187 * q + 176) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_579 (x : ℕ) (h : x % 4096 = 579) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 579 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 579 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 1742 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 579) (w := 2048 * q + 289) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 871 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 1742) (w := 6144 * q + 871) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 2618 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 871) (w := 3072 * q + 435) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 1309 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 2618) (w := 9216 * q + 1309) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 3932 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 1309) (w := 4608 * q + 654) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 1966 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 3932) (w := 13824 * q + 1966) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 983 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 1966) (w := 6912 * q + 983) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 2954 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 983) (w := 3456 * q + 491) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 1477 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 2954) (w := 10368 * q + 1477) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 4436 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 1477) (w := 5184 * q + 738) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 2218 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 4436) (w := 15552 * q + 2218) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 1109 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 2218) (w := 7776 * q + 1109) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 3332 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 1109) (w := 3888 * q + 554) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 1666 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 3332) (w := 11664 * q + 1666) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 833 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 1666) (w := 5832 * q + 833) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 2504 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 833) (w := 2916 * q + 416) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 1252 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 2504) (w := 8748 * q + 1252) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 626 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 1252) (w := 4374 * q + 626) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 313 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 626) (w := 2187 * q + 313) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_647 (x : ℕ) (h : x % 4096 = 647) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 647 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 647 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 1946 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 647) (w := 2048 * q + 323) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 973 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 1946) (w := 6144 * q + 973) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 2924 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 973) (w := 3072 * q + 486) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 1462 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 2924) (w := 9216 * q + 1462) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 4608 * q + 731 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 9216 * q + 1462) (w := 4608 * q + 731) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 2198 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 4608 * q + 731) (w := 2304 * q + 365) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 1099 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 2198) (w := 6912 * q + 1099) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 3302 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 1099) (w := 3456 * q + 549) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 1651 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 3302) (w := 10368 * q + 1651) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 4958 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 1651) (w := 5184 * q + 825) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 2479 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 4958) (w := 15552 * q + 2479) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 7442 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 2479) (w := 7776 * q + 1239) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 3721 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 7442) (w := 23328 * q + 3721) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 69984 * q + 11168 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 23328 * q + 3721) (w := 11664 * q + 1860) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 5584 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 69984 * q + 11168) (w := 34992 * q + 5584) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 2792 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 5584) (w := 17496 * q + 2792) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 1396 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 2792) (w := 8748 * q + 1396) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 698 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 1396) (w := 4374 * q + 698) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 349 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 698) (w := 2187 * q + 349) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_667 (x : ℕ) (h : x % 4096 = 667) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 667 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 667 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 2006 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 667) (w := 2048 * q + 333) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 1003 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 2006) (w := 6144 * q + 1003) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 3014 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 1003) (w := 3072 * q + 501) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 1507 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 3014) (w := 9216 * q + 1507) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 4526 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 1507) (w := 4608 * q + 753) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 2263 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 4526) (w := 13824 * q + 2263) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 6794 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 2263) (w := 6912 * q + 1131) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 3397 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 6794) (w := 20736 * q + 3397) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 62208 * q + 10196 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 20736 * q + 3397) (w := 10368 * q + 1698) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 5098 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 62208 * q + 10196) (w := 31104 * q + 5098) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 2549 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 5098) (w := 15552 * q + 2549) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 7652 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 2549) (w := 7776 * q + 1274) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 3826 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 7652) (w := 23328 * q + 3826) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 1913 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 3826) (w := 11664 * q + 1913) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 5744 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 1913) (w := 5832 * q + 956) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 2872 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 5744) (w := 17496 * q + 2872) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 1436 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 2872) (w := 8748 * q + 1436) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 718 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 1436) (w := 4374 * q + 718) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 359 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 718) (w := 2187 * q + 359) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_743 (x : ℕ) (h : x % 4096 = 743) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 743 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 743 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 2234 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 743) (w := 2048 * q + 371) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 1117 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 2234) (w := 6144 * q + 1117) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 3356 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 1117) (w := 3072 * q + 558) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 1678 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 3356) (w := 9216 * q + 1678) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 4608 * q + 839 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 9216 * q + 1678) (w := 4608 * q + 839) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 2522 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 4608 * q + 839) (w := 2304 * q + 419) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 1261 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 2522) (w := 6912 * q + 1261) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 3788 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 1261) (w := 3456 * q + 630) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 1894 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 3788) (w := 10368 * q + 1894) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 5184 * q + 947 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 10368 * q + 1894) (w := 5184 * q + 947) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 2846 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 5184 * q + 947) (w := 2592 * q + 473) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 1423 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 2846) (w := 7776 * q + 1423) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 4274 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 1423) (w := 3888 * q + 711) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 2137 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 4274) (w := 11664 * q + 2137) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 6416 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 2137) (w := 5832 * q + 1068) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 3208 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 6416) (w := 17496 * q + 3208) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 1604 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 3208) (w := 8748 * q + 1604) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 802 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 1604) (w := 4374 * q + 802) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 401 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 802) (w := 2187 * q + 401) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_923 (x : ℕ) (h : x % 4096 = 923) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 923 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 923 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 2774 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 923) (w := 2048 * q + 461) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 1387 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 2774) (w := 6144 * q + 1387) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 4166 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 1387) (w := 3072 * q + 693) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 2083 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 4166) (w := 9216 * q + 2083) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 6254 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 2083) (w := 4608 * q + 1041) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 3127 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 6254) (w := 13824 * q + 3127) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 9386 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 3127) (w := 6912 * q + 1563) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 4693 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 9386) (w := 20736 * q + 4693) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 62208 * q + 14084 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 20736 * q + 4693) (w := 10368 * q + 2346) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 7042 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 62208 * q + 14084) (w := 31104 * q + 7042) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 3521 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 7042) (w := 15552 * q + 3521) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 10568 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 3521) (w := 7776 * q + 1760) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 5284 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 10568) (w := 23328 * q + 5284) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 2642 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 5284) (w := 11664 * q + 2642) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 1321 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 2642) (w := 5832 * q + 1321) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 3968 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 1321) (w := 2916 * q + 660) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 1984 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 3968) (w := 8748 * q + 1984) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 992 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 1984) (w := 4374 * q + 992) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 496 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 992) (w := 2187 * q + 496) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_999 (x : ℕ) (h : x % 4096 = 999) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 999 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 999 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 3002 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 999) (w := 2048 * q + 499) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 1501 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 3002) (w := 6144 * q + 1501) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 4508 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 1501) (w := 3072 * q + 750) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 2254 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 4508) (w := 9216 * q + 2254) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 4608 * q + 1127 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 9216 * q + 2254) (w := 4608 * q + 1127) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 3386 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 4608 * q + 1127) (w := 2304 * q + 563) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 1693 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 3386) (w := 6912 * q + 1693) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 5084 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 1693) (w := 3456 * q + 846) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 2542 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 5084) (w := 10368 * q + 2542) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 5184 * q + 1271 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 10368 * q + 2542) (w := 5184 * q + 1271) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 3818 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 5184 * q + 1271) (w := 2592 * q + 635) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 1909 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 3818) (w := 7776 * q + 1909) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 5732 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 1909) (w := 3888 * q + 954) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 2866 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 5732) (w := 11664 * q + 2866) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 1433 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 2866) (w := 5832 * q + 1433) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 4304 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 1433) (w := 2916 * q + 716) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 2152 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 4304) (w := 8748 * q + 2152) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 1076 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 2152) (w := 4374 * q + 1076) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 538 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 1076) (w := 2187 * q + 538) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_1083 (x : ℕ) (h : x % 4096 = 1083) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1083 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 1083 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 3254 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 1083) (w := 2048 * q + 541) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 1627 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 3254) (w := 6144 * q + 1627) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 4886 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 1627) (w := 3072 * q + 813) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 2443 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 4886) (w := 9216 * q + 2443) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 7334 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 2443) (w := 4608 * q + 1221) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 3667 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 7334) (w := 13824 * q + 3667) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 11006 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 3667) (w := 6912 * q + 1833) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 5503 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 11006) (w := 20736 * q + 5503) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 62208 * q + 16514 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 20736 * q + 5503) (w := 10368 * q + 2751) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 8257 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 62208 * q + 16514) (w := 31104 * q + 8257) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 93312 * q + 24776 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 31104 * q + 8257) (w := 15552 * q + 4128) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 12388 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 93312 * q + 24776) (w := 46656 * q + 12388) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 6194 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 12388) (w := 23328 * q + 6194) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 3097 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 6194) (w := 11664 * q + 3097) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 9296 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 3097) (w := 5832 * q + 1548) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 4648 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 9296) (w := 17496 * q + 4648) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 2324 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 4648) (w := 8748 * q + 2324) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 1162 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 2324) (w := 4374 * q + 1162) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 581 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 1162) (w := 2187 * q + 581) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_1155 (x : ℕ) (h : x % 4096 = 1155) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1155 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 1155 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 3470 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 1155) (w := 2048 * q + 577) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 1735 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 3470) (w := 6144 * q + 1735) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 5210 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 1735) (w := 3072 * q + 867) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 2605 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 5210) (w := 9216 * q + 2605) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 7820 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 2605) (w := 4608 * q + 1302) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 3910 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 7820) (w := 13824 * q + 3910) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 1955 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 3910) (w := 6912 * q + 1955) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 5870 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 1955) (w := 3456 * q + 977) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 2935 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 5870) (w := 10368 * q + 2935) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 8810 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 2935) (w := 5184 * q + 1467) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 4405 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 8810) (w := 15552 * q + 4405) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 13220 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 4405) (w := 7776 * q + 2202) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 6610 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 13220) (w := 23328 * q + 6610) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 3305 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 6610) (w := 11664 * q + 3305) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 9920 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 3305) (w := 5832 * q + 1652) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 4960 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 9920) (w := 17496 * q + 4960) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 2480 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 4960) (w := 8748 * q + 2480) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 1240 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 2480) (w := 4374 * q + 1240) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 620 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 1240) (w := 2187 * q + 620) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_1339 (x : ℕ) (h : x % 4096 = 1339) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1339 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 1339 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 4022 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 1339) (w := 2048 * q + 669) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 2011 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 4022) (w := 6144 * q + 2011) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 6038 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 2011) (w := 3072 * q + 1005) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 3019 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 6038) (w := 9216 * q + 3019) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 9062 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 3019) (w := 4608 * q + 1509) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 4531 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 9062) (w := 13824 * q + 4531) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 13598 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 4531) (w := 6912 * q + 2265) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 6799 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 13598) (w := 20736 * q + 6799) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 62208 * q + 20402 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 20736 * q + 6799) (w := 10368 * q + 3399) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 10201 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 62208 * q + 20402) (w := 31104 * q + 10201) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 93312 * q + 30608 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 31104 * q + 10201) (w := 15552 * q + 5100) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 15304 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 93312 * q + 30608) (w := 46656 * q + 15304) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 7652 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 15304) (w := 23328 * q + 7652) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 3826 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 7652) (w := 11664 * q + 3826) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 1913 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 3826) (w := 5832 * q + 1913) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 5744 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 1913) (w := 2916 * q + 956) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 2872 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 5744) (w := 8748 * q + 2872) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 1436 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 2872) (w := 4374 * q + 1436) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 718 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 1436) (w := 2187 * q + 718) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_1411 (x : ℕ) (h : x % 4096 = 1411) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1411 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 1411 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 4238 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 1411) (w := 2048 * q + 705) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 2119 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 4238) (w := 6144 * q + 2119) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 6362 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 2119) (w := 3072 * q + 1059) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 3181 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 6362) (w := 9216 * q + 3181) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 9548 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 3181) (w := 4608 * q + 1590) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 4774 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 9548) (w := 13824 * q + 4774) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 2387 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 4774) (w := 6912 * q + 2387) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 7166 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 2387) (w := 3456 * q + 1193) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 3583 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 7166) (w := 10368 * q + 3583) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 10754 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 3583) (w := 5184 * q + 1791) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 5377 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 10754) (w := 15552 * q + 5377) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 16136 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 5377) (w := 7776 * q + 2688) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 8068 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 16136) (w := 23328 * q + 8068) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 4034 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 8068) (w := 11664 * q + 4034) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 2017 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 4034) (w := 5832 * q + 2017) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 6056 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 2017) (w := 2916 * q + 1008) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 3028 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 6056) (w := 8748 * q + 3028) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 1514 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 3028) (w := 4374 * q + 1514) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 757 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 1514) (w := 2187 * q + 757) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_1915 (x : ℕ) (h : x % 4096 = 1915) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1915 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 1915 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 5750 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 1915) (w := 2048 * q + 957) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 2875 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 5750) (w := 6144 * q + 2875) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 8630 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 2875) (w := 3072 * q + 1437) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 4315 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 8630) (w := 9216 * q + 4315) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 12950 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 4315) (w := 4608 * q + 2157) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 6475 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 12950) (w := 13824 * q + 6475) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 19430 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 6475) (w := 6912 * q + 3237) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 9715 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 19430) (w := 20736 * q + 9715) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 62208 * q + 29150 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 20736 * q + 9715) (w := 10368 * q + 4857) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 14575 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 62208 * q + 29150) (w := 31104 * q + 14575) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 93312 * q + 43730 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 31104 * q + 14575) (w := 15552 * q + 7287) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 21865 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 93312 * q + 43730) (w := 46656 * q + 21865) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 139968 * q + 65600 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 46656 * q + 21865) (w := 23328 * q + 10932) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 69984 * q + 32800 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 139968 * q + 65600) (w := 69984 * q + 32800) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 16400 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 69984 * q + 32800) (w := 34992 * q + 16400) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 8200 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 16400) (w := 17496 * q + 8200) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 4100 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 8200) (w := 8748 * q + 4100) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 2050 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 4100) (w := 4374 * q + 2050) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1025 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 2050) (w := 2187 * q + 1025) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_1963 (x : ℕ) (h : x % 4096 = 1963) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1963 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 1963 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 5894 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 1963) (w := 2048 * q + 981) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 2947 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 5894) (w := 6144 * q + 2947) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 8846 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 2947) (w := 3072 * q + 1473) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 4423 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 8846) (w := 9216 * q + 4423) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 13274 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 4423) (w := 4608 * q + 2211) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 6637 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 13274) (w := 13824 * q + 6637) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 19916 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 6637) (w := 6912 * q + 3318) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 9958 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 19916) (w := 20736 * q + 9958) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 4979 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 9958) (w := 10368 * q + 4979) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 14942 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 4979) (w := 5184 * q + 2489) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 7471 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 14942) (w := 15552 * q + 7471) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 22418 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 7471) (w := 7776 * q + 3735) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 11209 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 22418) (w := 23328 * q + 11209) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 69984 * q + 33632 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 23328 * q + 11209) (w := 11664 * q + 5604) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 16816 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 69984 * q + 33632) (w := 34992 * q + 16816) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 8408 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 16816) (w := 17496 * q + 8408) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 4204 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 8408) (w := 8748 * q + 4204) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 2102 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 4204) (w := 4374 * q + 2102) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1051 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 2102) (w := 2187 * q + 1051) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_1991 (x : ℕ) (h : x % 4096 = 1991) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 1991 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 1991 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 5978 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 1991) (w := 2048 * q + 995) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 2989 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 5978) (w := 6144 * q + 2989) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 8972 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 2989) (w := 3072 * q + 1494) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 4486 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 8972) (w := 9216 * q + 4486) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 4608 * q + 2243 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 9216 * q + 4486) (w := 4608 * q + 2243) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 6734 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 4608 * q + 2243) (w := 2304 * q + 1121) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 3367 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 6734) (w := 6912 * q + 3367) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 10106 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 3367) (w := 3456 * q + 1683) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 5053 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 10106) (w := 10368 * q + 5053) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 15164 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 5053) (w := 5184 * q + 2526) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 7582 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 15164) (w := 15552 * q + 7582) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 3791 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 7582) (w := 7776 * q + 3791) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 11378 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 3791) (w := 3888 * q + 1895) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 5689 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 11378) (w := 11664 * q + 5689) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 17072 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 5689) (w := 5832 * q + 2844) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 8536 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 17072) (w := 17496 * q + 8536) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 4268 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 8536) (w := 8748 * q + 4268) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 2134 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 4268) (w := 4374 * q + 2134) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1067 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 2134) (w := 2187 * q + 1067) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_2059 (x : ℕ) (h : x % 4096 = 2059) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 2059 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 2059 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 6182 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 2059) (w := 2048 * q + 1029) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 3091 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 6182) (w := 6144 * q + 3091) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 9278 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 3091) (w := 3072 * q + 1545) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 4639 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 9278) (w := 9216 * q + 4639) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 13922 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 4639) (w := 4608 * q + 2319) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 6961 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 13922) (w := 13824 * q + 6961) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 20888 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 6961) (w := 6912 * q + 3480) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 10444 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 20888) (w := 20736 * q + 10444) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 5222 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 10444) (w := 10368 * q + 5222) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 5184 * q + 2611 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 10368 * q + 5222) (w := 5184 * q + 2611) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 7838 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 5184 * q + 2611) (w := 2592 * q + 1305) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 3919 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 7838) (w := 7776 * q + 3919) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 11762 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 3919) (w := 3888 * q + 1959) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 5881 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 11762) (w := 11664 * q + 5881) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 17648 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 5881) (w := 5832 * q + 2940) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 8824 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 17648) (w := 17496 * q + 8824) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 4412 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 8824) (w := 8748 * q + 4412) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 2206 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 4412) (w := 4374 * q + 2206) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1103 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 2206) (w := 2187 * q + 1103) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_2247 (x : ℕ) (h : x % 4096 = 2247) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 2247 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 2247 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 6746 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 2247) (w := 2048 * q + 1123) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 3373 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 6746) (w := 6144 * q + 3373) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 10124 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 3373) (w := 3072 * q + 1686) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 5062 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 10124) (w := 9216 * q + 5062) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 4608 * q + 2531 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 9216 * q + 5062) (w := 4608 * q + 2531) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 7598 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 4608 * q + 2531) (w := 2304 * q + 1265) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 3799 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 7598) (w := 6912 * q + 3799) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 11402 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 3799) (w := 3456 * q + 1899) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 5701 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 11402) (w := 10368 * q + 5701) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 17108 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 5701) (w := 5184 * q + 2850) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 8554 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 17108) (w := 15552 * q + 8554) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 4277 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 8554) (w := 7776 * q + 4277) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 12836 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 4277) (w := 3888 * q + 2138) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 6418 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 12836) (w := 11664 * q + 6418) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 3209 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 6418) (w := 5832 * q + 3209) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 9632 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 3209) (w := 2916 * q + 1604) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 4816 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 9632) (w := 8748 * q + 4816) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 2408 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 4816) (w := 4374 * q + 2408) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1204 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 2408) (w := 2187 * q + 1204) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_2315 (x : ℕ) (h : x % 4096 = 2315) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 2315 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 2315 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 6950 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 2315) (w := 2048 * q + 1157) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 3475 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 6950) (w := 6144 * q + 3475) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 10430 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 3475) (w := 3072 * q + 1737) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 5215 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 10430) (w := 9216 * q + 5215) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 15650 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 5215) (w := 4608 * q + 2607) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 7825 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 15650) (w := 13824 * q + 7825) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 23480 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 7825) (w := 6912 * q + 3912) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 11740 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 23480) (w := 20736 * q + 11740) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 5870 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 11740) (w := 10368 * q + 5870) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 5184 * q + 2935 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 10368 * q + 5870) (w := 5184 * q + 2935) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 8810 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 5184 * q + 2935) (w := 2592 * q + 1467) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 4405 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 8810) (w := 7776 * q + 4405) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 13220 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 4405) (w := 3888 * q + 2202) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 6610 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 13220) (w := 11664 * q + 6610) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 3305 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 6610) (w := 5832 * q + 3305) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 9920 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 3305) (w := 2916 * q + 1652) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 4960 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 9920) (w := 8748 * q + 4960) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 2480 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 4960) (w := 4374 * q + 2480) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1240 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 2480) (w := 2187 * q + 1240) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_2587 (x : ℕ) (h : x % 4096 = 2587) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 2587 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 2587 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 7766 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 2587) (w := 2048 * q + 1293) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 3883 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 7766) (w := 6144 * q + 3883) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 11654 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 3883) (w := 3072 * q + 1941) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 5827 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 11654) (w := 9216 * q + 5827) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 17486 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 5827) (w := 4608 * q + 2913) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 8743 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 17486) (w := 13824 * q + 8743) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 26234 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 8743) (w := 6912 * q + 4371) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 13117 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 26234) (w := 20736 * q + 13117) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 62208 * q + 39356 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 20736 * q + 13117) (w := 10368 * q + 6558) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 19678 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 62208 * q + 39356) (w := 31104 * q + 19678) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 9839 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 19678) (w := 15552 * q + 9839) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 29522 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 9839) (w := 7776 * q + 4919) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 14761 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 29522) (w := 23328 * q + 14761) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 69984 * q + 44288 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 23328 * q + 14761) (w := 11664 * q + 7380) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 22144 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 69984 * q + 44288) (w := 34992 * q + 22144) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 11072 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 22144) (w := 17496 * q + 11072) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 5536 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 11072) (w := 8748 * q + 5536) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 2768 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 5536) (w := 4374 * q + 2768) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1384 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 2768) (w := 2187 * q + 1384) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_2823 (x : ℕ) (h : x % 4096 = 2823) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 2823 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 2823 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 8474 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 2823) (w := 2048 * q + 1411) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 4237 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 8474) (w := 6144 * q + 4237) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 12716 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 4237) (w := 3072 * q + 2118) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 6358 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 12716) (w := 9216 * q + 6358) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 4608 * q + 3179 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 9216 * q + 6358) (w := 4608 * q + 3179) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 9542 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 4608 * q + 3179) (w := 2304 * q + 1589) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 4771 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 9542) (w := 6912 * q + 4771) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 14318 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 4771) (w := 3456 * q + 2385) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 7159 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 14318) (w := 10368 * q + 7159) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 21482 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 7159) (w := 5184 * q + 3579) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 10741 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 21482) (w := 15552 * q + 10741) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 32228 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 10741) (w := 7776 * q + 5370) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 16114 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 32228) (w := 23328 * q + 16114) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 8057 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 16114) (w := 11664 * q + 8057) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 24176 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 8057) (w := 5832 * q + 4028) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 12088 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 24176) (w := 17496 * q + 12088) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 6044 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 12088) (w := 8748 * q + 6044) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 3022 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 6044) (w := 4374 * q + 3022) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1511 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 3022) (w := 2187 * q + 1511) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_3003 (x : ℕ) (h : x % 4096 = 3003) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3003 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 3003 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 9014 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 3003) (w := 2048 * q + 1501) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 4507 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 9014) (w := 6144 * q + 4507) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 13526 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 4507) (w := 3072 * q + 2253) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 6763 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 13526) (w := 9216 * q + 6763) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 20294 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 6763) (w := 4608 * q + 3381) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 10147 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 20294) (w := 13824 * q + 10147) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 30446 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 10147) (w := 6912 * q + 5073) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 15223 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 30446) (w := 20736 * q + 15223) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 62208 * q + 45674 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 20736 * q + 15223) (w := 10368 * q + 7611) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 22837 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 62208 * q + 45674) (w := 31104 * q + 22837) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 93312 * q + 68516 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 31104 * q + 22837) (w := 15552 * q + 11418) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 34258 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 93312 * q + 68516) (w := 46656 * q + 34258) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 17129 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 34258) (w := 23328 * q + 17129) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 69984 * q + 51392 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 23328 * q + 17129) (w := 11664 * q + 8564) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 25696 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 69984 * q + 51392) (w := 34992 * q + 25696) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 12848 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 25696) (w := 17496 * q + 12848) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 6424 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 12848) (w := 8748 * q + 6424) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 3212 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 6424) (w := 4374 * q + 3212) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1606 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 3212) (w := 2187 * q + 1606) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_3075 (x : ℕ) (h : x % 4096 = 3075) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3075 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 3075 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 9230 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 3075) (w := 2048 * q + 1537) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 4615 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 9230) (w := 6144 * q + 4615) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 13850 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 4615) (w := 3072 * q + 2307) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 6925 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 13850) (w := 9216 * q + 6925) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 20780 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 6925) (w := 4608 * q + 3462) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 10390 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 20780) (w := 13824 * q + 10390) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 5195 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 10390) (w := 6912 * q + 5195) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 15590 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 5195) (w := 3456 * q + 2597) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 7795 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 15590) (w := 10368 * q + 7795) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 23390 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 7795) (w := 5184 * q + 3897) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 11695 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 23390) (w := 15552 * q + 11695) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 35090 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 11695) (w := 7776 * q + 5847) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 17545 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 35090) (w := 23328 * q + 17545) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 69984 * q + 52640 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sO (v := 23328 * q + 17545) (w := 11664 * q + 8772) (by ring)]; ring
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 26320 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 69984 * q + 52640) (w := 34992 * q + 26320) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 13160 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 26320) (w := 17496 * q + 13160) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 6580 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 13160) (w := 8748 * q + 6580) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 3290 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 6580) (w := 4374 * q + 3290) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1645 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 3290) (w := 2187 * q + 1645) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_3079 (x : ℕ) (h : x % 4096 = 3079) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3079 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 3079 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 9242 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 3079) (w := 2048 * q + 1539) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 4621 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 9242) (w := 6144 * q + 4621) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 13868 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 4621) (w := 3072 * q + 2310) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 6934 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 13868) (w := 9216 * q + 6934) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 4608 * q + 3467 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sE (v := 9216 * q + 6934) (w := 4608 * q + 3467) (by ring)]
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 10406 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sO (v := 4608 * q + 3467) (w := 2304 * q + 1733) (by ring)]; ring
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 5203 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 10406) (w := 6912 * q + 5203) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 15614 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 5203) (w := 3456 * q + 2601) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 7807 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 15614) (w := 10368 * q + 7807) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 23426 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 7807) (w := 5184 * q + 3903) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 11713 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 23426) (w := 15552 * q + 11713) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 46656 * q + 35144 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sO (v := 15552 * q + 11713) (w := 7776 * q + 5856) (by ring)]; ring
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 17572 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sE (v := 46656 * q + 35144) (w := 23328 * q + 17572) (by ring)]
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 8786 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 17572) (w := 11664 * q + 8786) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 4393 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 8786) (w := 5832 * q + 4393) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 13184 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 4393) (w := 2916 * q + 2196) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 6592 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 13184) (w := 8748 * q + 6592) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 3296 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 6592) (w := 4374 * q + 3296) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1648 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 3296) (w := 2187 * q + 1648) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_3171 (x : ℕ) (h : x % 4096 = 3171) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3171 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 3171 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 9518 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 3171) (w := 2048 * q + 1585) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 4759 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 9518) (w := 6144 * q + 4759) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 14282 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 4759) (w := 3072 * q + 2379) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 7141 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 14282) (w := 9216 * q + 7141) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 21428 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 7141) (w := 4608 * q + 3570) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 10714 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 21428) (w := 13824 * q + 10714) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 5357 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 10714) (w := 6912 * q + 5357) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 16076 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 5357) (w := 3456 * q + 2678) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 8038 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 16076) (w := 10368 * q + 8038) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 5184 * q + 4019 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 10368 * q + 8038) (w := 5184 * q + 4019) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 12062 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 5184 * q + 4019) (w := 2592 * q + 2009) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 6031 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 12062) (w := 7776 * q + 6031) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 18098 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 6031) (w := 3888 * q + 3015) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 9049 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 18098) (w := 11664 * q + 9049) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 27152 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 9049) (w := 5832 * q + 4524) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 13576 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 27152) (w := 17496 * q + 13576) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 6788 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 13576) (w := 8748 * q + 6788) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 3394 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 6788) (w := 4374 * q + 3394) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1697 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 3394) (w := 2187 * q + 1697) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_3307 (x : ℕ) (h : x % 4096 = 3307) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3307 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 3307 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 9926 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 3307) (w := 2048 * q + 1653) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 4963 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 9926) (w := 6144 * q + 4963) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 14894 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 4963) (w := 3072 * q + 2481) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 7447 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 14894) (w := 9216 * q + 7447) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 22346 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 7447) (w := 4608 * q + 3723) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 11173 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 22346) (w := 13824 * q + 11173) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 33524 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 11173) (w := 6912 * q + 5586) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 16762 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 33524) (w := 20736 * q + 16762) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 8381 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 16762) (w := 10368 * q + 8381) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 25148 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 8381) (w := 5184 * q + 4190) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 12574 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 25148) (w := 15552 * q + 12574) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 6287 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 12574) (w := 7776 * q + 6287) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 18866 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 6287) (w := 3888 * q + 3143) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 9433 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 18866) (w := 11664 * q + 9433) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 28304 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 9433) (w := 5832 * q + 4716) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 14152 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 28304) (w := 17496 * q + 14152) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 7076 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 14152) (w := 8748 * q + 7076) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 3538 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 7076) (w := 4374 * q + 3538) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1769 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 3538) (w := 2187 * q + 1769) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_3427 (x : ℕ) (h : x % 4096 = 3427) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3427 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 3427 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 10286 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 3427) (w := 2048 * q + 1713) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 5143 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 10286) (w := 6144 * q + 5143) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 15434 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 5143) (w := 3072 * q + 2571) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 7717 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 15434) (w := 9216 * q + 7717) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 23156 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 7717) (w := 4608 * q + 3858) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 11578 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 23156) (w := 13824 * q + 11578) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 6912 * q + 5789 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sE (v := 13824 * q + 11578) (w := 6912 * q + 5789) (by ring)]
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 17372 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sO (v := 6912 * q + 5789) (w := 3456 * q + 2894) (by ring)]; ring
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 8686 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 17372) (w := 10368 * q + 8686) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 5184 * q + 4343 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 10368 * q + 8686) (w := 5184 * q + 4343) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 13034 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sO (v := 5184 * q + 4343) (w := 2592 * q + 2171) (by ring)]; ring
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 6517 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 13034) (w := 7776 * q + 6517) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 19556 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 6517) (w := 3888 * q + 3258) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 9778 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 19556) (w := 11664 * q + 9778) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 4889 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 9778) (w := 5832 * q + 4889) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 14672 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 4889) (w := 2916 * q + 2444) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 7336 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 14672) (w := 8748 * q + 7336) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 3668 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 7336) (w := 4374 * q + 3668) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1834 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 3668) (w := 2187 * q + 1834) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_3563 (x : ℕ) (h : x % 4096 = 3563) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3563 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 3563 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 10694 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 3563) (w := 2048 * q + 1781) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 5347 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 10694) (w := 6144 * q + 5347) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 16046 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 5347) (w := 3072 * q + 2673) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 8023 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 16046) (w := 9216 * q + 8023) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 24074 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 8023) (w := 4608 * q + 4011) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 12037 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 24074) (w := 13824 * q + 12037) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 36116 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 12037) (w := 6912 * q + 6018) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 18058 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 36116) (w := 20736 * q + 18058) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 10368 * q + 9029 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sE (v := 20736 * q + 18058) (w := 10368 * q + 9029) (by ring)]
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 27092 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sO (v := 10368 * q + 9029) (w := 5184 * q + 4514) (by ring)]; ring
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 13546 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 27092) (w := 15552 * q + 13546) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 6773 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 13546) (w := 7776 * q + 6773) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 20324 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 6773) (w := 3888 * q + 3386) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 10162 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 20324) (w := 11664 * q + 10162) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 5832 * q + 5081 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sE (v := 11664 * q + 10162) (w := 5832 * q + 5081) (by ring)]
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 15248 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sO (v := 5832 * q + 5081) (w := 2916 * q + 2540) (by ring)]; ring
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 7624 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 15248) (w := 8748 * q + 7624) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 3812 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 7624) (w := 4374 * q + 3812) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 1906 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 3812) (w := 2187 * q + 1906) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

lemma OMA.A039508.c12_3931 (x : ℕ) (h : x % 4096 = 3931) :
    ∃ i : ℕ, OMA.S_oeis_a039508.T^[i] x < x ∨ OMA.S_oeis_a039508.T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, x = 4096 * q + 3931 := ⟨x / 4096, by omega⟩
  have e0 : OMA.S_oeis_a039508.T^[0] x = 4096 * q + 3931 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a039508.T^[1] x = 12288 * q + 11798 := by
    rw [Function.iterate_succ_apply', e0, OMA.A039508.sO (v := 4096 * q + 3931) (w := 2048 * q + 1965) (by ring)]; ring
  have e2 : OMA.S_oeis_a039508.T^[2] x = 6144 * q + 5899 := by
    rw [Function.iterate_succ_apply', e1, OMA.A039508.sE (v := 12288 * q + 11798) (w := 6144 * q + 5899) (by ring)]
  have e3 : OMA.S_oeis_a039508.T^[3] x = 18432 * q + 17702 := by
    rw [Function.iterate_succ_apply', e2, OMA.A039508.sO (v := 6144 * q + 5899) (w := 3072 * q + 2949) (by ring)]; ring
  have e4 : OMA.S_oeis_a039508.T^[4] x = 9216 * q + 8851 := by
    rw [Function.iterate_succ_apply', e3, OMA.A039508.sE (v := 18432 * q + 17702) (w := 9216 * q + 8851) (by ring)]
  have e5 : OMA.S_oeis_a039508.T^[5] x = 27648 * q + 26558 := by
    rw [Function.iterate_succ_apply', e4, OMA.A039508.sO (v := 9216 * q + 8851) (w := 4608 * q + 4425) (by ring)]; ring
  have e6 : OMA.S_oeis_a039508.T^[6] x = 13824 * q + 13279 := by
    rw [Function.iterate_succ_apply', e5, OMA.A039508.sE (v := 27648 * q + 26558) (w := 13824 * q + 13279) (by ring)]
  have e7 : OMA.S_oeis_a039508.T^[7] x = 41472 * q + 39842 := by
    rw [Function.iterate_succ_apply', e6, OMA.A039508.sO (v := 13824 * q + 13279) (w := 6912 * q + 6639) (by ring)]; ring
  have e8 : OMA.S_oeis_a039508.T^[8] x = 20736 * q + 19921 := by
    rw [Function.iterate_succ_apply', e7, OMA.A039508.sE (v := 41472 * q + 39842) (w := 20736 * q + 19921) (by ring)]
  have e9 : OMA.S_oeis_a039508.T^[9] x = 62208 * q + 59768 := by
    rw [Function.iterate_succ_apply', e8, OMA.A039508.sO (v := 20736 * q + 19921) (w := 10368 * q + 9960) (by ring)]; ring
  have e10 : OMA.S_oeis_a039508.T^[10] x = 31104 * q + 29884 := by
    rw [Function.iterate_succ_apply', e9, OMA.A039508.sE (v := 62208 * q + 59768) (w := 31104 * q + 29884) (by ring)]
  have e11 : OMA.S_oeis_a039508.T^[11] x = 15552 * q + 14942 := by
    rw [Function.iterate_succ_apply', e10, OMA.A039508.sE (v := 31104 * q + 29884) (w := 15552 * q + 14942) (by ring)]
  have e12 : OMA.S_oeis_a039508.T^[12] x = 7776 * q + 7471 := by
    rw [Function.iterate_succ_apply', e11, OMA.A039508.sE (v := 15552 * q + 14942) (w := 7776 * q + 7471) (by ring)]
  have e13 : OMA.S_oeis_a039508.T^[13] x = 23328 * q + 22418 := by
    rw [Function.iterate_succ_apply', e12, OMA.A039508.sO (v := 7776 * q + 7471) (w := 3888 * q + 3735) (by ring)]; ring
  have e14 : OMA.S_oeis_a039508.T^[14] x = 11664 * q + 11209 := by
    rw [Function.iterate_succ_apply', e13, OMA.A039508.sE (v := 23328 * q + 22418) (w := 11664 * q + 11209) (by ring)]
  have e15 : OMA.S_oeis_a039508.T^[15] x = 34992 * q + 33632 := by
    rw [Function.iterate_succ_apply', e14, OMA.A039508.sO (v := 11664 * q + 11209) (w := 5832 * q + 5604) (by ring)]; ring
  have e16 : OMA.S_oeis_a039508.T^[16] x = 17496 * q + 16816 := by
    rw [Function.iterate_succ_apply', e15, OMA.A039508.sE (v := 34992 * q + 33632) (w := 17496 * q + 16816) (by ring)]
  have e17 : OMA.S_oeis_a039508.T^[17] x = 8748 * q + 8408 := by
    rw [Function.iterate_succ_apply', e16, OMA.A039508.sE (v := 17496 * q + 16816) (w := 8748 * q + 8408) (by ring)]
  have e18 : OMA.S_oeis_a039508.T^[18] x = 4374 * q + 4204 := by
    rw [Function.iterate_succ_apply', e17, OMA.A039508.sE (v := 8748 * q + 8408) (w := 4374 * q + 4204) (by ring)]
  have e19 : OMA.S_oeis_a039508.T^[19] x = 2187 * q + 2102 := by
    rw [Function.iterate_succ_apply', e18, OMA.A039508.sE (v := 4374 * q + 4204) (w := 2187 * q + 2102) (by ring)]
  exact ⟨19, Or.inl (by rw [e19]; omega)⟩

theorem OMA.solution : OMA.R_oeis_a039508_R1_H2_R1.H1 := by
  intro x _ _ hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.A039508.c12_43 x h
  · exact OMA.A039508.c12_91 x h
  · exact OMA.A039508.c12_299 x h
  · exact OMA.A039508.c12_323 x h
  · exact OMA.A039508.c12_579 x h
  · exact OMA.A039508.c12_647 x h
  · exact OMA.A039508.c12_667 x h
  · exact OMA.A039508.c12_743 x h
  · exact OMA.A039508.c12_923 x h
  · exact OMA.A039508.c12_999 x h
  · exact OMA.A039508.c12_1083 x h
  · exact OMA.A039508.c12_1155 x h
  · exact OMA.A039508.c12_1339 x h
  · exact OMA.A039508.c12_1411 x h
  · exact OMA.A039508.c12_1915 x h
  · exact OMA.A039508.c12_1963 x h
  · exact OMA.A039508.c12_1991 x h
  · exact OMA.A039508.c12_2059 x h
  · exact OMA.A039508.c12_2247 x h
  · exact OMA.A039508.c12_2315 x h
  · exact OMA.A039508.c12_2587 x h
  · exact OMA.A039508.c12_2823 x h
  · exact OMA.A039508.c12_3003 x h
  · exact OMA.A039508.c12_3075 x h
  · exact OMA.A039508.c12_3079 x h
  · exact OMA.A039508.c12_3171 x h
  · exact OMA.A039508.c12_3307 x h
  · exact OMA.A039508.c12_3427 x h
  · exact OMA.A039508.c12_3563 x h
  · exact OMA.A039508.c12_3931 x h
