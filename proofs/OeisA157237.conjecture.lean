import FormalConjectures.OEIS.«157237»

/-!
A counterexample to Z.-W. Sun's conjecture (OEIS A157237): `N = 667623212539751 = 2 * 333811606269876 - 1`
has `a 333811606269876 = 0`, because every difference `m = N - (2^x + 11 * 2^y)` with `m > 0` and `m ≡ 1 (mod 6)`
is divisible by one of the 98 explicit prime witnesses in `P`.
-/

namespace SunEleven

private def N : ℕ := 667623212539751

private def P : List ℕ :=
  [5, 7, 11, 13, 17, 89, 19, 31, 43, 41, 47, 67, 79, 101, 151, 29, 53, 61, 71, 127, 23, 59, 83,
   107, 109, 157, 179, 2393, 37, 97, 103, 137, 139, 149, 163, 167, 173, 191, 193, 229, 281, 311,
   353, 383, 397, 419, 461, 463, 467, 541, 547, 599, 727, 787, 887, 967, 1061, 1291, 1481, 1487,
   1583, 1597, 2153, 2161, 2657, 3119, 3253, 3469, 4519, 4657, 5209, 5227, 5233, 5717, 6871, 8297,
   8539, 24203, 25931, 30493, 41539, 49333, 53593, 101173, 111497, 124717, 421699, 991579, 1846153,
   2952689, 4452533, 6511469, 8253541, 8641541, 15130439, 15134681, 17732999, 22220267]

private def chk (x y : ℕ) : Bool :=
  let s := 2 ^ x + 11 * 2 ^ y
  let m := N - s
  decide (N ≤ s) || decide (m % 6 ≠ 1) || P.any (fun d => decide (1 < d) && decide (d < m) && decide (m % d = 0))

private theorem all_chk : (List.range' 1 49).all (fun x => (List.range' 1 45).all (chk x)) = true := by
  decide +kernel

end SunEleven

theorem OMA.disproof : ¬ (type_of% @OeisA157237.conjecture) := by
  intro h
  have h0 : OeisA157237.a 333811606269876 = 0 := by
    unfold OeisA157237.a
    rw [if_neg (by norm_num)]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg ?_
    rintro ⟨h1, h2, h3⟩
    rw [Finset.mem_Icc] at hx hy
    have hN : 2 * 333811606269876 - 1 = SunEleven.N := rfl
    rw [hN] at h1 h2 h3
    have hxlt : x < 50 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp <|
      lt_of_lt_of_le (Nat.lt_of_add_right_lt h1) (by decide : SunEleven.N ≤ 2 ^ 50)
    have hylt : y < 46 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp <|
      Nat.lt_of_mul_lt_mul_left (a := 11) (lt_of_lt_of_le (Nat.lt_of_add_left_lt h1) (by decide : SunEleven.N ≤ 11 * 2 ^ 46))
    have hc := List.all_eq_true.mp (List.all_eq_true.mp SunEleven.all_chk x
      (List.mem_range'_1.mpr ⟨hx.1, by omega⟩)) y (List.mem_range'_1.mpr ⟨hy.1, by omega⟩)
    simp only [SunEleven.chk, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq] at hc
    rcases hc with (hc | hc) | ⟨d, _, ⟨hd1, hd2⟩, hd3⟩
    · omega
    · exact hc h3
    · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd3) hd1 hd2 h2
  have h1 := (h 333811606269876 (by norm_num)).mp h0
  omega
