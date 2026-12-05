import OMAStatements.S_oeis_a096913
import Mathlib

open OMA.S_oeis_a096913 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a096913.main := by
  have hmax : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 9) → l.foldr max 0 ≤ 9 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x t ih =>
      intro h
      rw [List.foldr_cons]
      exact max_le (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
  have hmin : ∀ l : List ℕ, l.foldr min 9 ≤ 9 := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      rw [List.foldr_cons]
      exact (min_le_right _ _).trans ih
  have hmm : ∀ l : List ℕ, l ≠ [] → l.foldr min 9 ≤ l.foldr max 0 := by
    intro l hl
    cases l with
    | nil => exact absurd rfl hl
    | cons x t =>
      rw [List.foldr_cons, List.foldr_cons]
      exact (min_le_left _ _).trans (le_max_left _ _)
  have hds : ∀ k : ℕ, (∀ x ∈ ds k, x ≤ 9) ∧ ds k ≠ [] := by
    intro k
    unfold ds
    split
    · simp
    · rename_i hk
      refine ⟨fun x hx => ?_, ?_⟩
      · have := Nat.digits_lt_base (by norm_num : 1 < 10) hx
        omega
      · exact Nat.digits_ne_nil_iff_ne_zero.mpr hk
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨m, rfl⟩, hT⟩
    obtain ⟨s, hs⟩ := hT
    obtain ⟨D, hD⟩ : ∃ D, (ds (m * m)).foldr max 0 = D := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, (ds (m * m)).foldr min 9 = E := ⟨_, rfl⟩
    rw [hD, hE] at hs
    have hD9 : D ≤ 9 := hD ▸ hmax _ (hds _).1
    have hE9 : E ≤ 9 := hE ▸ hmin _
    have hED : E ≤ D := by
      have := hmm _ (hds (m * m)).2
      rw [hD, hE] at this
      exact this
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · left; rfl
    have hpos : 0 < D ^ E := by
      rcases Nat.eq_zero_or_pos D with rfl | h
      · obtain rfl : E = 0 := by omega
        norm_num
      · exact Nat.pow_pos h
    have hsm : m < s := by
      by_contra h
      have := Nat.mul_le_mul (Nat.le_of_not_lt h) (Nat.le_of_not_lt h)
      omega
    obtain ⟨u, rfl⟩ : ∃ u, s = m + u := ⟨s - m, by omega⟩
    have hu0 : 0 < u := by omega
    have hc : D ^ E = u * (u + 2 * m) := by
      have : D ^ E + m * m = u * (u + 2 * m) + m * m := by rw [hs]; ring
      omega
    have h3 : 3 ≤ u * (u + 2 * m) := by nlinarith
    rcases Nat.eq_zero_or_pos E with rfl | hE0
    · rw [pow_zero] at hc
      omega
    have hD1 : 1 ≤ D := by omega
    interval_cases D
    · interval_cases E
      · rw [one_pow] at hc
        omega
    · interval_cases E
      · have hu : u ∣ 2 ^ 1 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · omega
      · have hu : u ∣ 2 ^ 2 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · omega
        · omega
    · interval_cases E
      · have hu : u ∣ 3 ^ 1 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 1 := by omega
          revert hD hE
          decide +kernel
        · omega
      · have hu : u ∣ 3 ^ 2 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 4 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
      · have hu : u ∣ 3 ^ 3 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 13 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 3 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
    · interval_cases E
      · have hu : u ∣ 2 ^ 2 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · omega
        · omega
      · have hu : u ∣ 2 ^ 4 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 3 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
      · have hu : u ∣ 2 ^ 6 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 15 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 6 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 2 ^ 8 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 63 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 30 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 12 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
    · interval_cases E
      · have hu : u ∣ 5 ^ 1 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 2 := by omega
          revert hD hE
          decide +kernel
        · omega
      · have hu : u ∣ 5 ^ 2 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 12 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
      · have hu : u ∣ 5 ^ 3 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 62 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 10 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
      · have hu : u ∣ 5 ^ 4 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 312 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 60 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
      · have hu : u ∣ 5 ^ 5 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 1562 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 310 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 50 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
    · interval_cases E
      · have hu : u ∣ 2 ^ 1 * 3 ^ 1 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).mp hu
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hx
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hy
        interval_cases i
        · interval_cases j
          · omega
          · omega
        · interval_cases j
          · omega
          · omega
      · have hu : u ∣ 2 ^ 2 * 3 ^ 2 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).mp hu
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hx
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hy
        interval_cases i
        · interval_cases j
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 8 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
        · interval_cases j
          · omega
          · omega
          · omega
      · have hu : u ∣ 2 ^ 3 * 3 ^ 3 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).mp hu
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hx
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hy
        interval_cases i
        · interval_cases j
          · omega
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 53 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 15 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 25 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 3 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
        · interval_cases j
          · omega
          · omega
          · omega
          · omega
      · have hu : u ∣ 2 ^ 4 * 3 ^ 4 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).mp hu
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hx
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hy
        interval_cases i
        · interval_cases j
          · omega
          · omega
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 323 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 105 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 27 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 160 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 48 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 77 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 15 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
          · omega
        · interval_cases j
          · omega
          · omega
          · omega
          · omega
          · omega
      · have hu : u ∣ 2 ^ 5 * 3 ^ 5 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).mp hu
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hx
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hy
        interval_cases i
        · interval_cases j
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 1943 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 645 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 207 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 45 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 970 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 318 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 90 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 482 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 150 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 18 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 235 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 57 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
          · omega
          · omega
        · interval_cases j
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · have hu : u ∣ 2 ^ 6 * 3 ^ 6 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).mp hu
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hx
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hy
        interval_cases i
        · interval_cases j
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 11663 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 3885 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 1287 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 405 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 63 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 5830 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 1938 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 630 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 162 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 2912 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 960 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 288 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 1450 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 462 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 90 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
          · omega
          · omega
        · interval_cases j
          · obtain rfl : m = 713 := by omega
            revert hD hE
            decide +kernel
          · obtain rfl : m = 195 := by omega
            revert hD hE
            decide +kernel
          · omega
          · omega
          · omega
          · omega
          · omega
        · interval_cases j
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
    · interval_cases E
      · have hu : u ∣ 7 ^ 1 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 3 := by omega
          revert hD hE
          decide +kernel
        · omega
      · have hu : u ∣ 7 ^ 2 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 24 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
      · have hu : u ∣ 7 ^ 3 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 171 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 21 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
      · have hu : u ∣ 7 ^ 4 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 1200 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 168 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
      · have hu : u ∣ 7 ^ 5 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 8403 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 1197 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 147 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
      · have hu : u ∣ 7 ^ 6 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 58824 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 8400 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 1176 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 7 ^ 7 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 411771 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 58821 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 8379 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 1029 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
    · interval_cases E
      · have hu : u ∣ 2 ^ 3 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 1 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
      · have hu : u ∣ 2 ^ 6 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 15 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 6 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 2 ^ 9 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 127 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 62 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 28 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 8 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 2 ^ 12 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 1023 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 510 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 252 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 120 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 48 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 2 ^ 15 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 8191 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 4094 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 2044 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 1016 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 496 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 224 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 64 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 2 ^ 18 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 65535 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 32766 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 16380 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 8184 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 4080 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 2016 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 960 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 384 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 2 ^ 21 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 524287 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 262142 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 131068 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 65528 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 32752 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 16352 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 8128 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 3968 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 1792 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 512 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 2 ^ 24 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · omega
        · obtain rfl : m = 4194303 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 2097150 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 1048572 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 524280 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 262128 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 131040 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 65472 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 32640 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 16128 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 7680 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 3072 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    · interval_cases E
      · have hu : u ∣ 3 ^ 2 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 4 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
      · have hu : u ∣ 3 ^ 4 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 40 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 12 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
      · have hu : u ∣ 3 ^ 6 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 364 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 120 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 36 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 3 ^ 8 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 3280 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 1092 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 360 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 108 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 3 ^ 10 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 29524 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 9840 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 3276 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 1080 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 324 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 3 ^ 12 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 265720 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 88572 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 29520 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 9828 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 3240 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 972 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 3 ^ 14 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 2391484 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 797160 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 265716 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 88560 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 29484 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 9720 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 2916 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 3 ^ 16 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 21523360 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 7174452 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 2391480 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 797148 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 265680 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 88452 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 29160 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 8748 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · have hu : u ∣ 3 ^ 18 := Dvd.intro _ (hc.symm.trans (by norm_num))
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hu
        interval_cases i
        · obtain rfl : m = 193710244 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 64570080 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 21523356 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 7174440 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 2391444 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 797040 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 265356 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 87480 := by omega
          revert hD hE
          decide +kernel
        · obtain rfl : m = 26244 := by omega
          revert hD hE
          decide +kernel
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
  · rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨1, by decide⟩⟩
    · exact ⟨⟨62, by norm_num⟩, ⟨66, by decide +kernel⟩⟩
