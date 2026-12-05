import OMAStatements.S_oeis_a277272

-- Problem: A277272, the conjecture fails: a(95) = 23, and 19 is not among a(1..95).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The first 95 terms are computed step by step, as in the definition: at each step the chosen
k is good and no smaller number is good. sopfr is computed below 160 by trial division
(`facB`), certified against `Nat.primeFactorsList` by the uniqueness of prime factorization.
a(95) = 23 and 19 does not occur among a(1..95). If the sequence were a permutation of the
numbers > 1, then 19 = a(m) for some m > 95, and the primes would not arise in their natural
order (19 < 23 but m > 95). -/

namespace OMA_A277272_Proof

open OMA.S_oeis_a277272

/-- Trial division with fuel. -/
def facAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, n, d =>
    if n < 2 then [] else if n < d * d then [n]
    else if n % d = 0 then d :: facAux fuel (n / d) d else facAux fuel n (d + 1)

def facB (n : ℕ) : List ℕ := facAux (n + 2) n 2

set_option maxRecDepth 100000 in
theorem facB_ok : ∀ k, 2 ≤ k → k < 160 → (facB k).prod = k ∧ ∀ p ∈ facB k, p.Prime := by
  decide +kernel

theorem sopfr_eq (k : ℕ) (h2 : 2 ≤ k) (h : k < 160) : sopfr k = (facB k).sum := by
  have hk := facB_ok k h2 h
  unfold sopfr
  exact ((Nat.primeFactorsList_unique hk.1 hk.2).sum_eq).symm

/-- A decidable form of `Good`, valid below 160. -/
def GoodD (x : ℕ) (used : List ℕ) (k : ℕ) : Prop :=
  2 ≤ k ∧ k ∉ used ∧ 1 < Nat.gcd (facB k).sum (facB x).sum

instance instDecGoodD (x : ℕ) (used : List ℕ) (k : ℕ) : Decidable (GoodD x used k) :=
  inferInstanceAs (Decidable (2 ≤ k ∧ k ∉ used ∧ 1 < Nat.gcd (facB k).sum (facB x).sum))

theorem good_iff (x : ℕ) (used : List ℕ) (k : ℕ) (hx : 2 ≤ x ∧ x < 160) (hk : k < 160) :
    Good x used k ↔ GoodD x used k := by
  unfold Good GoodD
  constructor
  · rintro ⟨h2, hu, hg⟩
    exact ⟨h2, hu, by rwa [sopfr_eq k h2 hk, sopfr_eq x hx.1 hx.2] at hg⟩
  · rintro ⟨h2, hu, hg⟩
    exact ⟨h2, hu, by rwa [sopfr_eq k h2 hk, sopfr_eq x hx.1 hx.2]⟩

open Classical in
theorem step_eq (s : ℕ × List ℕ) (k : ℕ) (hs : 2 ≤ s.1 ∧ s.1 < 160) (hk : k < 160)
    (hp : GoodD s.1 s.2 k) (hlt : ∀ q < k, ¬ GoodD s.1 s.2 q) :
    step s = (k, k :: s.2) := by
  have h : ∃ q, Good s.1 s.2 q := ⟨k, (good_iff _ _ k hs hk).2 hp⟩
  have hf : Nat.find h = k := (Nat.find_eq_iff h).2
    ⟨(good_iff _ _ k hs hk).2 hp,
      fun q hq hg => hlt q hq ((good_iff _ _ q hs (by omega)).1 hg)⟩
  unfold step
  rw [dif_pos h, hf]

theorem st0 : st 0 = (2, [2]) := rfl


set_option maxRecDepth 100000 in
theorem st1 : st 1 = (4, [4, 2]) := by
  rw [show st 1 = step (st 0) from rfl, st0]
  exact step_eq _ 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st2 : st 2 = (8, [8, 4, 2]) := by
  rw [show st 2 = step (st 1) from rfl, st1]
  exact step_eq _ 8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st3 : st 3 = (3, [3, 8, 4, 2]) := by
  rw [show st 3 = step (st 2) from rfl, st2]
  exact step_eq _ 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st4 : st 4 = (9, [9, 3, 8, 4, 2]) := by
  rw [show st 4 = step (st 3) from rfl, st3]
  exact step_eq _ 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st5 : st 5 = (14, [14, 9, 3, 8, 4, 2]) := by
  rw [show st 5 = step (st 4) from rfl, st4]
  exact step_eq _ 14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st6 : st 6 = (20, [20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 6 = step (st 5) from rfl, st5]
  exact step_eq _ 20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st7 : st 7 = (24, [24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 7 = step (st 6) from rfl, st6]
  exact step_eq _ 24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st8 : st 8 = (26, [26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 8 = step (st 7) from rfl, st7]
  exact step_eq _ 26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st9 : st 9 = (5, [5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 9 = step (st 8) from rfl, st8]
  exact step_eq _ 5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st10 : st 10 = (6, [6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 10 = step (st 9) from rfl, st9]
  exact step_eq _ 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st11 : st 11 = (21, [21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 11 = step (st 10) from rfl, st10]
  exact step_eq _ 21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st12 : st 12 = (15, [15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 12 = step (st 11) from rfl, st11]
  exact step_eq _ 15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st13 : st 13 = (16, [16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 13 = step (st 12) from rfl, st12]
  exact step_eq _ 16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st14 : st 14 = (18, [18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 14 = step (st 13) from rfl, st13]
  exact step_eq _ 18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st15 : st 15 = (25, [25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 15 = step (st 14) from rfl, st14]
  exact step_eq _ 25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st16 : st 16 = (30, [30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 16 = step (st 15) from rfl, st15]
  exact step_eq _ 30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st17 : st 17 = (32, [32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 17 = step (st 16) from rfl, st16]
  exact step_eq _ 32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st18 : st 18 = (33, [33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 18 = step (st 17) from rfl, st17]
  exact step_eq _ 33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st19 : st 19 = (7, [7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 19 = step (st 18) from rfl, st18]
  exact step_eq _ 7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st20 : st 20 = (10, [10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 20 = step (st 19) from rfl, st19]
  exact step_eq _ 10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st21 : st 21 = (12, [12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 21 = step (st 20) from rfl, st20]
  exact step_eq _ 12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st22 : st 22 = (38, [38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 22 = step (st 21) from rfl, st21]
  exact step_eq _ 38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st23 : st 23 = (27, [27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 23 = step (st 22) from rfl, st22]
  exact step_eq _ 27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st24 : st 24 = (35, [35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 24 = step (st 23) from rfl, st23]
  exact step_eq _ 35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st25 : st 25 = (36, [36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 25 = step (st 24) from rfl, st24]
  exact step_eq _ 36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st26 : st 26 = (39, [39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 26 = step (st 25) from rfl, st25]
  exact step_eq _ 39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st27 : st 27 = (42, [42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 27 = step (st 26) from rfl, st26]
  exact step_eq _ 42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st28 : st 28 = (44, [44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 28 = step (st 27) from rfl, st27]
  exact step_eq _ 44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st29 : st 29 = (46, [46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 29 = step (st 28) from rfl, st28]
  exact step_eq _ 46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st30 : st 30 = (51, [51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 30 = step (st 29) from rfl, st29]
  exact step_eq _ 51 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st31 : st 31 = (49, [49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 31 = step (st 30) from rfl, st30]
  exact step_eq _ 49 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st32 : st 32 = (50, [50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 32 = step (st 31) from rfl, st31]
  exact step_eq _ 50 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st33 : st 33 = (55, [55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 33 = step (st 32) from rfl, st32]
  exact step_eq _ 55 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st34 : st 34 = (57, [57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 34 = step (st 33) from rfl, st33]
  exact step_eq _ 57 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st35 : st 35 = (11, [11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 35 = step (st 34) from rfl, st34]
  exact step_eq _ 11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st36 : st 36 = (28, [28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 36 = step (st 35) from rfl, st35]
  exact step_eq _ 28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st37 : st 37 = (40, [40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 37 = step (st 36) from rfl, st36]
  exact step_eq _ 40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st38 : st 38 = (45, [45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 38 = step (st 37) from rfl, st37]
  exact step_eq _ 45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st39 : st 39 = (48, [48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 39 = step (st 38) from rfl, st38]
  exact step_eq _ 48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st40 : st 40 = (54, [54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 40 = step (st 39) from rfl, st39]
  exact step_eq _ 54 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st41 : st 41 = (62, [62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 41 = step (st 40) from rfl, st40]
  exact step_eq _ 62 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st42 : st 42 = (60, [60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 42 = step (st 41) from rfl, st41]
  exact step_eq _ 60 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st43 : st 43 = (64, [64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 43 = step (st 42) from rfl, st42]
  exact step_eq _ 64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st44 : st 44 = (65, [65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 44 = step (st 43) from rfl, st43]
  exact step_eq _ 65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st45 : st 45 = (66, [66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 45 = step (st 44) from rfl, st44]
  exact step_eq _ 66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st46 : st 46 = (69, [69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 46 = step (st 45) from rfl, st45]
  exact step_eq _ 69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st47 : st 47 = (13, [13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 47 = step (st 46) from rfl, st46]
  exact step_eq _ 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st48 : st 48 = (22, [22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 48 = step (st 47) from rfl, st47]
  exact step_eq _ 22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st49 : st 49 = (56, [56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 49 = step (st 48) from rfl, st48]
  exact step_eq _ 56 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st50 : st 50 = (63, [63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 50 = step (st 49) from rfl, st49]
  exact step_eq _ 63 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st51 : st 51 = (74, [74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 51 = step (st 50) from rfl, st50]
  exact step_eq _ 74 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st52 : st 52 = (68, [68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 52 = step (st 51) from rfl, st51]
  exact step_eq _ 68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st53 : st 53 = (70, [70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 53 = step (st 52) from rfl, st52]
  exact step_eq _ 70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st54 : st 54 = (72, [72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 54 = step (st 53) from rfl, st53]
  exact step_eq _ 72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st55 : st 55 = (77, [77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 55 = step (st 54) from rfl, st54]
  exact step_eq _ 77 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st56 : st 56 = (78, [78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 56 = step (st 55) from rfl, st55]
  exact step_eq _ 78 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st57 : st 57 = (81, [81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 57 = step (st 56) from rfl, st56]
  exact step_eq _ 81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st58 : st 58 = (84, [84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 58 = step (st 57) from rfl, st57]
  exact step_eq _ 84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st59 : st 59 = (85, [85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 59 = step (st 58) from rfl, st58]
  exact step_eq _ 85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st60 : st 60 = (87, [87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 60 = step (st 59) from rfl, st59]
  exact step_eq _ 87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st61 : st 61 = (91, [91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 61 = step (st 60) from rfl, st60]
  exact step_eq _ 91 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st62 : st 62 = (86, [86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 62 = step (st 61) from rfl, st61]
  exact step_eq _ 86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st63 : st 63 = (92, [92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 63 = step (st 62) from rfl, st62]
  exact step_eq _ 92 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st64 : st 64 = (95, [95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 64 = step (st 63) from rfl, st63]
  exact step_eq _ 95 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st65 : st 65 = (93, [93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 65 = step (st 64) from rfl, st64]
  exact step_eq _ 93 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st66 : st 66 = (17, [17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 66 = step (st 65) from rfl, st65]
  exact step_eq _ 17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st67 : st 67 = (52, [52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 67 = step (st 66) from rfl, st66]
  exact step_eq _ 52 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st68 : st 68 = (88, [88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 68 = step (st 67) from rfl, st67]
  exact step_eq _ 88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st69 : st 69 = (99, [99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 69 = step (st 68) from rfl, st68]
  exact step_eq _ 99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st70 : st 70 = (145, [145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 70 = step (st 69) from rfl, st69]
  exact step_eq _ 145 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st71 : st 71 = (98, [98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 71 = step (st 70) from rfl, st70]
  exact step_eq _ 98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st72 : st 72 = (100, [100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 72 = step (st 71) from rfl, st71]
  exact step_eq _ 100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st73 : st 73 = (94, [94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 73 = step (st 72) from rfl, st72]
  exact step_eq _ 94 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st74 : st 74 = (115, [115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 74 = step (st 73) from rfl, st73]
  exact step_eq _ 115 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st75 : st 75 = (102, [102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 75 = step (st 74) from rfl, st74]
  exact step_eq _ 102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st76 : st 76 = (106, [106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 76 = step (st 75) from rfl, st75]
  exact step_eq _ 106 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st77 : st 77 = (105, [105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 77 = step (st 76) from rfl, st76]
  exact step_eq _ 105 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st78 : st 78 = (110, [110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 78 = step (st 77) from rfl, st77]
  exact step_eq _ 110 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st79 : st 79 = (111, [111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 79 = step (st 78) from rfl, st78]
  exact step_eq _ 111 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st80 : st 80 = (112, [112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 80 = step (st 79) from rfl, st79]
  exact step_eq _ 112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st81 : st 81 = (114, [114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 81 = step (st 80) from rfl, st80]
  exact step_eq _ 114 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st82 : st 82 = (116, [116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 82 = step (st 81) from rfl, st81]
  exact step_eq _ 116 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st83 : st 83 = (119, [119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 83 = step (st 82) from rfl, st82]
  exact step_eq _ 119 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st84 : st 84 = (120, [120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 84 = step (st 83) from rfl, st83]
  exact step_eq _ 120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st85 : st 85 = (121, [121, 120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 85 = step (st 84) from rfl, st84]
  exact step_eq _ 121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st86 : st 86 = (123, [123, 121, 120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 86 = step (st 85) from rfl, st85]
  exact step_eq _ 123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st87 : st 87 = (128, [128, 123, 121, 120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 87 = step (st 86) from rfl, st86]
  exact step_eq _ 128 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st88 : st 88 = (122, [122, 128, 123, 121, 120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 88 = step (st 87) from rfl, st87]
  exact step_eq _ 122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st89 : st 89 = (124, [124, 122, 128, 123, 121, 120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 89 = step (st 88) from rfl, st88]
  exact step_eq _ 124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st90 : st 90 = (125, [125, 124, 122, 128, 123, 121, 120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 90 = step (st 89) from rfl, st89]
  exact step_eq _ 125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st91 : st 91 = (126, [126, 125, 124, 122, 128, 123, 121, 120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 91 = step (st 90) from rfl, st90]
  exact step_eq _ 126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st92 : st 92 = (130, [130, 126, 125, 124, 122, 128, 123, 121, 120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 92 = step (st 91) from rfl, st91]
  exact step_eq _ 130 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st93 : st 93 = (129, [129, 130, 126, 125, 124, 122, 128, 123, 121, 120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 93 = step (st 92) from rfl, st92]
  exact step_eq _ 129 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st94 : st 94 = (23, [23, 129, 130, 126, 125, 124, 122, 128, 123, 121, 120, 119, 116, 114, 112, 111, 110, 105, 106, 102, 115, 94, 100, 98, 145, 99, 88, 52, 17, 93, 95, 92, 86, 91, 87, 85, 84, 81, 78, 77, 72, 70, 68, 74, 63, 56, 22, 13, 69, 66, 65, 64, 60, 62, 54, 48, 45, 40, 28, 11, 57, 55, 50, 49, 51, 46, 44, 42, 39, 36, 35, 27, 38, 12, 10, 7, 33, 32, 30, 25, 18, 16, 15, 21, 6, 5, 26, 24, 20, 14, 9, 3, 8, 4, 2]) := by
  rw [show st 94 = step (st 93) from rfl, st93]
  exact step_eq _ 23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem not19 : ∀ n, 1 ≤ n → n ≤ 95 → a n ≠ 19 := by
  intro n h1 h2
  have key : ∀ j ≤ 94, (st j).1 ≠ 19 := by
    intro j hj
    interval_cases j
    · rw [st0]; decide
    · rw [st1]; decide
    · rw [st2]; decide
    · rw [st3]; decide
    · rw [st4]; decide
    · rw [st5]; decide
    · rw [st6]; decide
    · rw [st7]; decide
    · rw [st8]; decide
    · rw [st9]; decide
    · rw [st10]; decide
    · rw [st11]; decide
    · rw [st12]; decide
    · rw [st13]; decide
    · rw [st14]; decide
    · rw [st15]; decide
    · rw [st16]; decide
    · rw [st17]; decide
    · rw [st18]; decide
    · rw [st19]; decide
    · rw [st20]; decide
    · rw [st21]; decide
    · rw [st22]; decide
    · rw [st23]; decide
    · rw [st24]; decide
    · rw [st25]; decide
    · rw [st26]; decide
    · rw [st27]; decide
    · rw [st28]; decide
    · rw [st29]; decide
    · rw [st30]; decide
    · rw [st31]; decide
    · rw [st32]; decide
    · rw [st33]; decide
    · rw [st34]; decide
    · rw [st35]; decide
    · rw [st36]; decide
    · rw [st37]; decide
    · rw [st38]; decide
    · rw [st39]; decide
    · rw [st40]; decide
    · rw [st41]; decide
    · rw [st42]; decide
    · rw [st43]; decide
    · rw [st44]; decide
    · rw [st45]; decide
    · rw [st46]; decide
    · rw [st47]; decide
    · rw [st48]; decide
    · rw [st49]; decide
    · rw [st50]; decide
    · rw [st51]; decide
    · rw [st52]; decide
    · rw [st53]; decide
    · rw [st54]; decide
    · rw [st55]; decide
    · rw [st56]; decide
    · rw [st57]; decide
    · rw [st58]; decide
    · rw [st59]; decide
    · rw [st60]; decide
    · rw [st61]; decide
    · rw [st62]; decide
    · rw [st63]; decide
    · rw [st64]; decide
    · rw [st65]; decide
    · rw [st66]; decide
    · rw [st67]; decide
    · rw [st68]; decide
    · rw [st69]; decide
    · rw [st70]; decide
    · rw [st71]; decide
    · rw [st72]; decide
    · rw [st73]; decide
    · rw [st74]; decide
    · rw [st75]; decide
    · rw [st76]; decide
    · rw [st77]; decide
    · rw [st78]; decide
    · rw [st79]; decide
    · rw [st80]; decide
    · rw [st81]; decide
    · rw [st82]; decide
    · rw [st83]; decide
    · rw [st84]; decide
    · rw [st85]; decide
    · rw [st86]; decide
    · rw [st87]; decide
    · rw [st88]; decide
    · rw [st89]; decide
    · rw [st90]; decide
    · rw [st91]; decide
    · rw [st92]; decide
    · rw [st93]; decide
    · rw [st94]; decide
  exact key (n - 1) (by omega)

theorem a95 : a 95 = 23 := by
  show (st 94).1 = 23
  rw [st94]

end OMA_A277272_Proof

open OMA.S_oeis_a277272 OMA_A277272_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277272.main) := by
  rintro ⟨⟨-, -, hsurj⟩, hord, -⟩
  obtain ⟨m, hm1, hm⟩ := hsurj 19 (by norm_num)
  by_cases hle : m ≤ 95
  · exact not19 m hm1 hle hm
  · have h := hord m 95 hm1 (by norm_num) (by rw [hm]; norm_num) (by rw [a95]; norm_num)
      (by rw [hm, a95]; norm_num)
    omega
