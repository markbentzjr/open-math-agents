import OMAStatements.S_mo_434911
import Mathlib

open OMA.S_mo_434911

theorem mo434911_qodd (q : ℕ → ℕ) (h : ∀ n, q (2 * n + 1) = 0) (k n : ℕ) (hk : k = 2 * n + 1) :
    q k = 0 := by subst hk; exact h n

theorem mo434911_qeven (q : ℕ → ℕ) (h : ∀ n, 1 ≤ n → q (2 * n) = q n + 1) (k n e : ℕ)
    (hk : k = 2 * n) (hn : 1 ≤ n) (he : q n = e) : q k = e + 1 := by
  subst hk; rw [h n hn, he]

theorem mo434911_aodd (a : ℕ → ℕ) (h : ∀ n, a (2 * n + 1) = a n) (k n v : ℕ) (hk : k = 2 * n + 1)
    (hv : a n = v) : a k = v := by subst hk; rw [h n, hv]

theorem mo434911_aeven (q a : ℕ → ℕ)
    (h : ∀ n, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ q n) + a (2 * n - 2 ^ q n))
    (k n e u w v1 v2 v3 v : ℕ) (hk : k = 2 * n) (hn : 1 ≤ n) (hq : q n = e)
    (hu : n - 2 ^ e = u) (hw : 2 * n - 2 ^ e = w) (h1 : a n = v1) (h2 : a u = v2) (h3 : a w = v3)
    (hv : v1 + v2 + v3 = v) : a k = v := by
  subst hk; rw [h n hn, hq, hu, hw, h1, h2, h3, hv]

theorem OMA.solution : type_of% @OMA.S_mo_434911.main := by
  intro q a hq1 hq2 a0 ha1 ha2
  have q1 : q 1 = 0 := mo434911_qodd q hq1 1 0 rfl
  have q2 : q 2 = 1 := mo434911_qeven q hq2 2 1 0 rfl (by norm_num) q1
  have q3 : q 3 = 0 := mo434911_qodd q hq1 3 1 rfl
  have q4 : q 4 = 2 := mo434911_qeven q hq2 4 2 1 rfl (by norm_num) q2
  have q5 : q 5 = 0 := mo434911_qodd q hq1 5 2 rfl
  have q6 : q 6 = 1 := mo434911_qeven q hq2 6 3 0 rfl (by norm_num) q3
  have q7 : q 7 = 0 := mo434911_qodd q hq1 7 3 rfl
  have q8 : q 8 = 3 := mo434911_qeven q hq2 8 4 2 rfl (by norm_num) q4
  have q9 : q 9 = 0 := mo434911_qodd q hq1 9 4 rfl
  have q10 : q 10 = 1 := mo434911_qeven q hq2 10 5 0 rfl (by norm_num) q5
  have q12 : q 12 = 2 := mo434911_qeven q hq2 12 6 1 rfl (by norm_num) q6
  have q13 : q 13 = 0 := mo434911_qodd q hq1 13 6 rfl
  have q14 : q 14 = 1 := mo434911_qeven q hq2 14 7 0 rfl (by norm_num) q7
  have q15 : q 15 = 0 := mo434911_qodd q hq1 15 7 rfl
  have q17 : q 17 = 0 := mo434911_qodd q hq1 17 8 rfl
  have q18 : q 18 = 1 := mo434911_qeven q hq2 18 9 0 rfl (by norm_num) q9
  have q20 : q 20 = 2 := mo434911_qeven q hq2 20 10 1 rfl (by norm_num) q10
  have q24 : q 24 = 3 := mo434911_qeven q hq2 24 12 2 rfl (by norm_num) q12
  have q25 : q 25 = 0 := mo434911_qodd q hq1 25 12 rfl
  have q26 : q 26 = 1 := mo434911_qeven q hq2 26 13 0 rfl (by norm_num) q13
  have q28 : q 28 = 2 := mo434911_qeven q hq2 28 14 1 rfl (by norm_num) q14
  have q29 : q 29 = 0 := mo434911_qodd q hq1 29 14 rfl
  have q30 : q 30 = 1 := mo434911_qeven q hq2 30 15 0 rfl (by norm_num) q15
  have q49 : q 49 = 0 := mo434911_qodd q hq1 49 24 rfl
  have q50 : q 50 = 1 := mo434911_qeven q hq2 50 25 0 rfl (by norm_num) q25
  have q52 : q 52 = 2 := mo434911_qeven q hq2 52 26 1 rfl (by norm_num) q26
  have q56 : q 56 = 3 := mo434911_qeven q hq2 56 28 2 rfl (by norm_num) q28
  have q57 : q 57 = 0 := mo434911_qodd q hq1 57 28 rfl
  have q58 : q 58 = 1 := mo434911_qeven q hq2 58 29 0 rfl (by norm_num) q29
  have q60 : q 60 = 2 := mo434911_qeven q hq2 60 30 1 rfl (by norm_num) q30
  have q113 : q 113 = 0 := mo434911_qodd q hq1 113 56 rfl
  have q114 : q 114 = 1 := mo434911_qeven q hq2 114 57 0 rfl (by norm_num) q57
  have q116 : q 116 = 2 := mo434911_qeven q hq2 116 58 1 rfl (by norm_num) q58
  have q120 : q 120 = 3 := mo434911_qeven q hq2 120 60 2 rfl (by norm_num) q60
  have a1 : a 1 = 1 := mo434911_aodd a ha1 1 0 1 rfl a0
  have a3 : a 3 = 1 := mo434911_aodd a ha1 3 1 1 rfl a1
  have a7 : a 7 = 1 := mo434911_aodd a ha1 7 3 1 rfl a3
  have a15 : a 15 = 1 := mo434911_aodd a ha1 15 7 1 rfl a7
  have a2 : a 2 = 3 := mo434911_aeven q a ha2 2 1 0 0 1 1 1 1 3 rfl (by norm_num) q1 (by norm_num) (by norm_num) a1 a0 a1 (by norm_num)
  have a5 : a 5 = 3 := mo434911_aodd a ha1 5 2 3 rfl a2
  have a6 : a 6 = 7 := mo434911_aeven q a ha2 6 3 0 2 5 1 3 3 7 rfl (by norm_num) q3 (by norm_num) (by norm_num) a3 a2 a5 (by norm_num)
  have a13 : a 13 = 7 := mo434911_aodd a ha1 13 6 7 rfl a6
  have a14 : a 14 = 15 := mo434911_aeven q a ha2 14 7 0 6 13 1 7 7 15 rfl (by norm_num) q7 (by norm_num) (by norm_num) a7 a6 a13 (by norm_num)
  have a29 : a 29 = 15 := mo434911_aodd a ha1 29 14 15 rfl a14
  have a30 : a 30 = 31 := mo434911_aeven q a ha2 30 15 0 14 29 1 15 15 31 rfl (by norm_num) q15 (by norm_num) (by norm_num) a15 a14 a29 (by norm_num)
  have a4 : a 4 = 7 := mo434911_aeven q a ha2 4 2 1 0 2 3 1 3 7 rfl (by norm_num) q2 (by norm_num) (by norm_num) a2 a0 a2 (by norm_num)
  have a9 : a 9 = 7 := mo434911_aodd a ha1 9 4 7 rfl a4
  have a10 : a 10 = 17 := mo434911_aeven q a ha2 10 5 0 4 9 3 7 7 17 rfl (by norm_num) q5 (by norm_num) (by norm_num) a5 a4 a9 (by norm_num)
  have a12 : a 12 = 31 := mo434911_aeven q a ha2 12 6 1 4 10 7 7 17 31 rfl (by norm_num) q6 (by norm_num) (by norm_num) a6 a4 a10 (by norm_num)
  have a25 : a 25 = 31 := mo434911_aodd a ha1 25 12 31 rfl a12
  have a26 : a 26 = 69 := mo434911_aeven q a ha2 26 13 0 12 25 7 31 31 69 rfl (by norm_num) q13 (by norm_num) (by norm_num) a13 a12 a25 (by norm_num)
  have a28 : a 28 = 115 := mo434911_aeven q a ha2 28 14 1 12 26 15 31 69 115 rfl (by norm_num) q14 (by norm_num) (by norm_num) a14 a12 a26 (by norm_num)
  have a57 : a 57 = 115 := mo434911_aodd a ha1 57 28 115 rfl a28
  have a58 : a 58 = 245 := mo434911_aeven q a ha2 58 29 0 28 57 15 115 115 245 rfl (by norm_num) q29 (by norm_num) (by norm_num) a29 a28 a57 (by norm_num)
  have a60 : a 60 = 391 := mo434911_aeven q a ha2 60 30 1 28 58 31 115 245 391 rfl (by norm_num) q30 (by norm_num) (by norm_num) a30 a28 a58 (by norm_num)
  have a8 : a 8 = 15 := mo434911_aeven q a ha2 8 4 2 0 4 7 1 7 15 rfl (by norm_num) q4 (by norm_num) (by norm_num) a4 a0 a4 (by norm_num)
  have a17 : a 17 = 15 := mo434911_aodd a ha1 17 8 15 rfl a8
  have a18 : a 18 = 37 := mo434911_aeven q a ha2 18 9 0 8 17 7 15 15 37 rfl (by norm_num) q9 (by norm_num) (by norm_num) a9 a8 a17 (by norm_num)
  have a20 : a 20 = 69 := mo434911_aeven q a ha2 20 10 1 8 18 17 15 37 69 rfl (by norm_num) q10 (by norm_num) (by norm_num) a10 a8 a18 (by norm_num)
  have a24 : a 24 = 115 := mo434911_aeven q a ha2 24 12 2 8 20 31 15 69 115 rfl (by norm_num) q12 (by norm_num) (by norm_num) a12 a8 a20 (by norm_num)
  have a49 : a 49 = 115 := mo434911_aodd a ha1 49 24 115 rfl a24
  have a50 : a 50 = 261 := mo434911_aeven q a ha2 50 25 0 24 49 31 115 115 261 rfl (by norm_num) q25 (by norm_num) (by norm_num) a25 a24 a49 (by norm_num)
  have a52 : a 52 = 445 := mo434911_aeven q a ha2 52 26 1 24 50 69 115 261 445 rfl (by norm_num) q26 (by norm_num) (by norm_num) a26 a24 a50 (by norm_num)
  have a56 : a 56 = 675 := mo434911_aeven q a ha2 56 28 2 24 52 115 115 445 675 rfl (by norm_num) q28 (by norm_num) (by norm_num) a28 a24 a52 (by norm_num)
  have a113 : a 113 = 675 := mo434911_aodd a ha1 113 56 675 rfl a56
  have a114 : a 114 = 1465 := mo434911_aeven q a ha2 114 57 0 56 113 115 675 675 1465 rfl (by norm_num) q57 (by norm_num) (by norm_num) a57 a56 a113 (by norm_num)
  have a116 : a 116 = 2385 := mo434911_aeven q a ha2 116 58 1 56 114 245 675 1465 2385 rfl (by norm_num) q58 (by norm_num) (by norm_num) a58 a56 a114 (by norm_num)
  have a120 : a 120 = 3451 := mo434911_aeven q a ha2 120 60 2 56 116 391 675 2385 3451 rfl (by norm_num) q60 (by norm_num) (by norm_num) a60 a56 a116 (by norm_num)
  have a16 : a 16 = 31 := mo434911_aeven q a ha2 16 8 3 0 8 15 1 15 31 rfl (by norm_num) q8 (by norm_num) (by norm_num) a8 a0 a8 (by norm_num)
  have a33 : a 33 = 31 := mo434911_aodd a ha1 33 16 31 rfl a16
  have a34 : a 34 = 77 := mo434911_aeven q a ha2 34 17 0 16 33 15 31 31 77 rfl (by norm_num) q17 (by norm_num) (by norm_num) a17 a16 a33 (by norm_num)
  have a36 : a 36 = 145 := mo434911_aeven q a ha2 36 18 1 16 34 37 31 77 145 rfl (by norm_num) q18 (by norm_num) (by norm_num) a18 a16 a34 (by norm_num)
  have a40 : a 40 = 245 := mo434911_aeven q a ha2 40 20 2 16 36 69 31 145 245 rfl (by norm_num) q20 (by norm_num) (by norm_num) a20 a16 a36 (by norm_num)
  have a48 : a 48 = 391 := mo434911_aeven q a ha2 48 24 3 16 40 115 31 245 391 rfl (by norm_num) q24 (by norm_num) (by norm_num) a24 a16 a40 (by norm_num)
  have a97 : a 97 = 391 := mo434911_aodd a ha1 97 48 391 rfl a48
  have a98 : a 98 = 897 := mo434911_aeven q a ha2 98 49 0 48 97 115 391 391 897 rfl (by norm_num) q49 (by norm_num) (by norm_num) a49 a48 a97 (by norm_num)
  have a100 : a 100 = 1549 := mo434911_aeven q a ha2 100 50 1 48 98 261 391 897 1549 rfl (by norm_num) q50 (by norm_num) (by norm_num) a50 a48 a98 (by norm_num)
  have a104 : a 104 = 2385 := mo434911_aeven q a ha2 104 52 2 48 100 445 391 1549 2385 rfl (by norm_num) q52 (by norm_num) (by norm_num) a52 a48 a100 (by norm_num)
  have a112 : a 112 = 3451 := mo434911_aeven q a ha2 112 56 3 48 104 675 391 2385 3451 rfl (by norm_num) q56 (by norm_num) (by norm_num) a56 a48 a104 (by norm_num)
  have a225 : a 225 = 3451 := mo434911_aodd a ha1 225 112 3451 rfl a112
  have a226 : a 226 = 7577 := mo434911_aeven q a ha2 226 113 0 112 225 675 3451 3451 7577 rfl (by norm_num) q113 (by norm_num) (by norm_num) a113 a112 a225 (by norm_num)
  have a228 : a 228 = 12493 := mo434911_aeven q a ha2 228 114 1 112 226 1465 3451 7577 12493 rfl (by norm_num) q114 (by norm_num) (by norm_num) a114 a112 a226 (by norm_num)
  have a232 : a 232 = 18329 := mo434911_aeven q a ha2 232 116 2 112 228 2385 3451 12493 18329 rfl (by norm_num) q116 (by norm_num) (by norm_num) a116 a112 a228 (by norm_num)
  have a240 : a 240 = 25231 := mo434911_aeven q a ha2 240 120 3 112 232 3451 3451 18329 25231 rfl (by norm_num) q120 (by norm_num) (by norm_num) a120 a112 a232 (by norm_num)
  intro m hm n hn
  simp only [Finset.mem_range] at hm hn
  interval_cases m <;> interval_cases n <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] <;>
    first
      | (rw [a0]; decide)
      | (rw [a1]; decide)
      | (rw [a2]; decide)
      | (rw [a3]; decide)
      | (rw [a4]; decide)
      | (rw [a6]; decide)
      | (rw [a7]; decide)
      | (rw [a8]; decide)
      | (rw [a12]; decide)
      | (rw [a14]; decide)
      | (rw [a15]; decide)
      | (rw [a16]; decide)
      | (rw [a24]; decide)
      | (rw [a28]; decide)
      | (rw [a30]; decide)
      | (rw [a48]; decide)
      | (rw [a56]; decide)
      | (rw [a60]; decide)
      | (rw [a112]; decide)
      | (rw [a120]; decide)
      | (rw [a240]; decide)
