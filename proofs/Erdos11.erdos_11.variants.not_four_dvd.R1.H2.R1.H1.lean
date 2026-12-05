import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1
import Mathlib

/-! Each `n ≤ 1000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · exfalso; omega
  · exfalso; omega
  · exact ⟨1, 0, squarefree_one, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 2, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 3, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨13, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 13)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 4, (by rw [show (6 : ℕ) = 2 * (3) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 4, (by rw [show (10 : ℕ) = 2 * (5) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 5)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨29, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 29)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨37, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 37)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨41, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 5, (by rw [show (14 : ℕ) = 2 * (7) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 7)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 4, (by rw [show (34 : ℕ) = 2 * (17) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨53, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 53)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 5, (by rw [show (26 : ℕ) = 2 * (13) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 13)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨61, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 61)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 6, (by rw [show (6 : ℕ) = 2 * (3) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨73, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 6, (by rw [show (14 : ℕ) = 2 * (7) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 7)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨74, 3, (by rw [show (74 : ℕ) = 2 * (37) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 37)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 6, (by rw [show (22 : ℕ) = 2 * (11) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 11)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨89, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨62, 5, (by rw [show (62 : ℕ) = 2 * (31) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 31)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨97, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨101, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 101)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨74, 5, (by rw [show (74 : ℕ) = 2 * (37) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 37)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨109, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 109)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨113, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 113)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨86, 5, (by rw [show (86 : ℕ) = 2 * (43) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 43)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨58, 6, (by rw [show (58 : ℕ) = 2 * (29) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 29)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨62, 6, (by rw [show (62 : ℕ) = 2 * (31) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 31)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 7, (by rw [show (6 : ℕ) = 2 * (3) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨137, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 137)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 7, (by rw [show (14 : ℕ) = 2 * (7) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 7)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨82, 6, (by rw [show (82 : ℕ) = 2 * (41) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨149, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 149)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 7, (by rw [show (26 : ℕ) = 2 * (13) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 13)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨157, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 157)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 7, (by rw [show (34 : ℕ) = 2 * (17) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 7, (by rw [show (38 : ℕ) = 2 * (19) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 19)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨106, 6, (by rw [show (106 : ℕ) = 2 * (53) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 53)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨173, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 173)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨146, 5, (by rw [show (146 : ℕ) = 2 * (73) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨181, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 181)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨58, 7, (by rw [show (58 : ℕ) = 2 * (29) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 29)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨62, 7, (by rw [show (62 : ℕ) = 2 * (31) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 31)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨193, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 193)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨197, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 197)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨74, 7, (by rw [show (74 : ℕ) = 2 * (37) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 37)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨142, 6, (by rw [show (142 : ℕ) = 2 * (71) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 71)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨82, 7, (by rw [show (82 : ℕ) = 2 * (41) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨86, 7, (by rw [show (86 : ℕ) = 2 * (43) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 43)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨202, 4, (by rw [show (202 : ℕ) = 2 * (101) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 101)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨94, 7, (by rw [show (94 : ℕ) = 2 * (47) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 47)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨194, 5, (by rw [show (194 : ℕ) = 2 * (97) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨229, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 229)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨233, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 233)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨206, 5, (by rw [show (206 : ℕ) = 2 * (103) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 103)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨241, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 241)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨118, 7, (by rw [show (118 : ℕ) = 2 * (59) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 59)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨122, 7, (by rw [show (122 : ℕ) = 2 * (61) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 61)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨253, 0, (by rw [show (253 : ℕ) = 11 * (23) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 11)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 23)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 8, (by rw [show (6 : ℕ) = 2 * (3) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨10, 8, (by rw [show (10 : ℕ) = 2 * (5) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 5)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨269, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 269)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨146, 7, (by rw [show (146 : ℕ) = 2 * (73) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨277, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 277)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨281, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 281)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨158, 7, (by rw [show (158 : ℕ) = 2 * (79) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 79)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 8, (by rw [show (34 : ℕ) = 2 * (17) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨293, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 293)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨42, 8, (by rw [show (42 : ℕ) = 2 * (3 * (7)) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 7)).squarefree⟩⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨46, 8, (by rw [show (46 : ℕ) = 2 * (23) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 23)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨178, 7, (by rw [show (178 : ℕ) = 2 * (89) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨278, 5, (by rw [show (278 : ℕ) = 2 * (139) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 139)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨313, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 313)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨317, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 317)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨194, 7, (by rw [show (194 : ℕ) = 2 * (97) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨262, 6, (by rw [show (262 : ℕ) = 2 * (131) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 131)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨74, 8, (by rw [show (74 : ℕ) = 2 * (37) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 37)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨206, 7, (by rw [show (206 : ℕ) = 2 * (103) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 103)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨337, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 337)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨86, 8, (by rw [show (86 : ℕ) = 2 * (43) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 43)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨218, 7, (by rw [show (218 : ℕ) = 2 * (109) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 109)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨349, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 349)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨353, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 353)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨326, 5, (by rw [show (326 : ℕ) = 2 * (163) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 163)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨106, 8, (by rw [show (106 : ℕ) = 2 * (53) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 53)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨302, 6, (by rw [show (302 : ℕ) = 2 * (151) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 151)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨362, 3, (by rw [show (362 : ℕ) = 2 * (181) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 181)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨373, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 373)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨122, 8, (by rw [show (122 : ℕ) = 2 * (61) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 61)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨254, 7, (by rw [show (254 : ℕ) = 2 * (127) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 127)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨382, 2, (by rw [show (382 : ℕ) = 2 * (191) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 191)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨389, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 389)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨362, 5, (by rw [show (362 : ℕ) = 2 * (181) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 181)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨397, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 397)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨401, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 401)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨278, 7, (by rw [show (278 : ℕ) = 2 * (139) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 139)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨409, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 409)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨158, 8, (by rw [show (158 : ℕ) = 2 * (79) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 79)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨386, 5, (by rw [show (386 : ℕ) = 2 * (193) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 193)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨421, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 421)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨298, 7, (by rw [show (298 : ℕ) = 2 * (149) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 149)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨302, 7, (by rw [show (302 : ℕ) = 2 * (151) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 151)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨433, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 433)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨422, 4, (by rw [show (422 : ℕ) = 2 * (211) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 211)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨314, 7, (by rw [show (314 : ℕ) = 2 * (157) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 157)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨382, 6, (by rw [show (382 : ℕ) = 2 * (191) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 191)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨449, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 449)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨326, 7, (by rw [show (326 : ℕ) = 2 * (163) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 163)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨457, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 457)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨461, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 461)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨458, 3, (by rw [show (458 : ℕ) = 2 * (229) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 229)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨214, 8, (by rw [show (214 : ℕ) = 2 * (107) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 107)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨218, 8, (by rw [show (218 : ℕ) = 2 * (109) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 109)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨446, 5, (by rw [show (446 : ℕ) = 2 * (223) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 223)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨226, 8, (by rw [show (226 : ℕ) = 2 * (113) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 113)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨358, 7, (by rw [show (358 : ℕ) = 2 * (179) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 179)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨362, 7, (by rw [show (362 : ℕ) = 2 * (181) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 181)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨478, 4, (by rw [show (478 : ℕ) = 2 * (239) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 239)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨466, 5, (by rw [show (466 : ℕ) = 2 * (233) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 233)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨501, 0, (by rw [show (501 : ℕ) = 3 * (167) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 167)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨502, 2, (by rw [show (502 : ℕ) = 2 * (251) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 251)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨509, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 509)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨6, 9, (by rw [show (6 : ℕ) = 2 * (3) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨521, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 521)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨14, 9, (by rw [show (14 : ℕ) = 2 * (7) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 7)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨274, 8, (by rw [show (274 : ℕ) = 2 * (137) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 137)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨22, 9, (by rw [show (22 : ℕ) = 2 * (11) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 11)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨26, 9, (by rw [show (26 : ℕ) = 2 * (13) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 13)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨541, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 541)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨34, 9, (by rw [show (34 : ℕ) = 2 * (17) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨38, 9, (by rw [show (38 : ℕ) = 2 * (19) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 19)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨298, 8, (by rw [show (298 : ℕ) = 2 * (149) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 149)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨557, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 557)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨554, 3, (by rw [show (554 : ℕ) = 2 * (277) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 277)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨502, 6, (by rw [show (502 : ℕ) = 2 * (251) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 251)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨569, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 569)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨62, 9, (by rw [show (62 : ℕ) = 2 * (31) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 31)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨577, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 577)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨326, 8, (by rw [show (326 : ℕ) = 2 * (163) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 163)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨74, 9, (by rw [show (74 : ℕ) = 2 * (37) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 37)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨334, 8, (by rw [show (334 : ℕ) = 2 * (167) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 167)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨593, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 593)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨86, 9, (by rw [show (86 : ℕ) = 2 * (43) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 43)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨601, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 601)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨94, 9, (by rw [show (94 : ℕ) = 2 * (47) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 47)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨482, 7, (by rw [show (482 : ℕ) = 2 * (241) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 241)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨613, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 613)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨617, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 617)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨614, 3, (by rw [show (614 : ℕ) = 2 * (307) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 307)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨562, 6, (by rw [show (562 : ℕ) = 2 * (281) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 281)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨118, 9, (by rw [show (118 : ℕ) = 2 * (59) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 59)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨122, 9, (by rw [show (122 : ℕ) = 2 * (61) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 61)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨382, 8, (by rw [show (382 : ℕ) = 2 * (191) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 191)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨641, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 641)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨134, 9, (by rw [show (134 : ℕ) = 2 * (67) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 67)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨394, 8, (by rw [show (394 : ℕ) = 2 * (197) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 197)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨653, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 653)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨146, 9, (by rw [show (146 : ℕ) = 2 * (73) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨661, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 661)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨538, 7, (by rw [show (538 : ℕ) = 2 * (269) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 269)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨158, 9, (by rw [show (158 : ℕ) = 2 * (79) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 79)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨673, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 673)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨677, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 677)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨554, 7, (by rw [show (554 : ℕ) = 2 * (277) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 277)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨622, 6, (by rw [show (622 : ℕ) = 2 * (311) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 311)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨178, 9, (by rw [show (178 : ℕ) = 2 * (89) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨566, 7, (by rw [show (566 : ℕ) = 2 * (283) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 283)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨634, 6, (by rw [show (634 : ℕ) = 2 * (317) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 317)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨701, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 701)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨194, 9, (by rw [show (194 : ℕ) = 2 * (97) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨709, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 709)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨202, 9, (by rw [show (202 : ℕ) = 2 * (101) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 101)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨206, 9, (by rw [show (206 : ℕ) = 2 * (103) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 103)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨466, 8, (by rw [show (466 : ℕ) = 2 * (233) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 233)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨214, 9, (by rw [show (214 : ℕ) = 2 * (107) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 107)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨218, 9, (by rw [show (218 : ℕ) = 2 * (109) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 109)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨733, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 733)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨226, 9, (by rw [show (226 : ℕ) = 2 * (113) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 113)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨614, 7, (by rw [show (614 : ℕ) = 2 * (307) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 307)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨745, 0, (by rw [show (745 : ℕ) = 5 * (149) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 5)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 149)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨622, 7, (by rw [show (622 : ℕ) = 2 * (311) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 311)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨626, 7, (by rw [show (626 : ℕ) = 2 * (313) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 313)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨757, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 757)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨761, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 761)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨254, 9, (by rw [show (254 : ℕ) = 2 * (127) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 127)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨769, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 769)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨773, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 773)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨746, 5, (by rw [show (746 : ℕ) = 2 * (373) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 373)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨526, 8, (by rw [show (526 : ℕ) = 2 * (263) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 263)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨274, 9, (by rw [show (274 : ℕ) = 2 * (137) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 137)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨278, 9, (by rw [show (278 : ℕ) = 2 * (139) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 139)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨538, 8, (by rw [show (538 : ℕ) = 2 * (269) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 269)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨797, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 797)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨674, 7, (by rw [show (674 : ℕ) = 2 * (337) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 337)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨802, 2, (by rw [show (802 : ℕ) = 2 * (401) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 401)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨809, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 809)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨302, 9, (by rw [show (302 : ℕ) = 2 * (151) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 151)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨562, 8, (by rw [show (562 : ℕ) = 2 * (281) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 281)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨821, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 821)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨314, 9, (by rw [show (314 : ℕ) = 2 * (157) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 157)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨829, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 829)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨706, 7, (by rw [show (706 : ℕ) = 2 * (353) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 353)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨326, 9, (by rw [show (326 : ℕ) = 2 * (163) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 163)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨586, 8, (by rw [show (586 : ℕ) = 2 * (293) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 293)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨334, 9, (by rw [show (334 : ℕ) = 2 * (167) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 167)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨818, 5, (by rw [show (818 : ℕ) = 2 * (409) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 409)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨853, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 853)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨857, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 857)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨734, 7, (by rw [show (734 : ℕ) = 2 * (367) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 367)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨802, 6, (by rw [show (802 : ℕ) = 2 * (401) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 401)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨358, 9, (by rw [show (358 : ℕ) = 2 * (179) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 179)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨362, 9, (by rw [show (362 : ℕ) = 2 * (181) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 181)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨877, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 877)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨881, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 881)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨758, 7, (by rw [show (758 : ℕ) = 2 * (379) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 379)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨634, 8, (by rw [show (634 : ℕ) = 2 * (317) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 317)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨382, 9, (by rw [show (382 : ℕ) = 2 * (191) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 191)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨386, 9, (by rw [show (386 : ℕ) = 2 * (193) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 193)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨838, 6, (by rw [show (838 : ℕ) = 2 * (419) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 419)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨394, 9, (by rw [show (394 : ℕ) = 2 * (197) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 197)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨398, 9, (by rw [show (398 : ℕ) = 2 * (199) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 199)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨898, 4, (by rw [show (898 : ℕ) = 2 * (449) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 449)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨662, 8, (by rw [show (662 : ℕ) = 2 * (331) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 331)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨794, 7, (by rw [show (794 : ℕ) = 2 * (397) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 397)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨862, 6, (by rw [show (862 : ℕ) = 2 * (431) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 431)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨929, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 929)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨422, 9, (by rw [show (422 : ℕ) = 2 * (211) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 211)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨937, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 937)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨941, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 941)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨818, 7, (by rw [show (818 : ℕ) = 2 * (409) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 409)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨694, 8, (by rw [show (694 : ℕ) = 2 * (347) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 347)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨953, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 953)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨446, 9, (by rw [show (446 : ℕ) = 2 * (223) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 223)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨706, 8, (by rw [show (706 : ℕ) = 2 * (353) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 353)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨454, 9, (by rw [show (454 : ℕ) = 2 * (227) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 227)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨458, 9, (by rw [show (458 : ℕ) = 2 * (229) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 229)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨718, 8, (by rw [show (718 : ℕ) = 2 * (359) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 359)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨977, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 977)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨974, 3, (by rw [show (974 : ℕ) = 2 * (487) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 487)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨922, 6, (by rw [show (922 : ℕ) = 2 * (461) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 461)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨478, 9, (by rw [show (478 : ℕ) = 2 * (239) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 239)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨482, 9, (by rw [show (482 : ℕ) = 2 * (241) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 241)).squarefree⟩), by norm_num⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨997, 0, (Nat.prime_iff.mp (by norm_num : Nat.Prime 997)).squarefree, by norm_num⟩
  · exfalso; omega
  · exfalso; omega
