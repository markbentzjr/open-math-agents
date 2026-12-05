import OMAReductions.R_OeisA38098_conjecture2_R2
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-!
A verified finite separation of prime-density ratios at squares.
The packed counts are certified by the sieve below. Type-valued PLift
containers keep the closed checks sequential while their projection
theorems expose the resulting proofs without proposition-definition warnings. A checked ordering
of all indices from 2 through 15647 has strictly increasing ratios.
Its checked inverse covers every index, so every distinct pair separates.
This proves the noncoprime prefix requested by H1.
-/


/-!
Prime counts at every square from 0 through 15648 squared.

The endpoint counts are certified by a windowed bitmask sieve and population
count, evaluated by the ordinary Lean kernel using decide +kernel. Each window
has at most 524288 bits, and only primes below the square root of its endpoint
are needed. The complete range ends at 244859904. Ordinary proof definitions
keep closed numerical checks sequential and bound the normalization cache.

Credit: @Dolcruz

Attribution. The sieve (`multMask`, `stepW`, `sieveW`, ...), the SWAR population count
(`dsum`, `swar`, `pc`, ...) and the certified-table checker (`Good`, `chk`, ...) are adapted
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the notice are written as single quotes, since this repository forbids the
double-quote character.) Changes here: square endpoints, a sieving-prime bound of 16000, adaptive
window prime lists, bounded sequential certificates, and direct packed-count lookups. The implementation is adapted from the accepted
proof proofs/oeis-a262999.lean in lefttosolve2/open-math-agents.
-/

namespace OMA.A38098SquareRatioH1


/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-! ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

theorem dsum_swar' {w w2 L L2 : ℕ} (hw : 0 < w) (hw2 : w2 = 2 * w) (hL2 : L2 = 2 * L)
    (x : ℕ) : dsum w2 L (swar w L x) = dsum w L2 x := by
  rw [hw2, hL2, dsum_swar hw]

/-- Population count of the low `32768` bits, by fifteen SWAR steps. -/
def pc (x : ℕ) : ℕ :=
  swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8 (swar 1024 16 (swar 512 32
    (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512 (swar 16 1024 (swar 8 2048
      (swar 4 4096 (swar 2 8192 (swar 1 16384 x)))))))))))))) % 2 ^ 32768

theorem pc_eq_dsum (x : ℕ) : pc x = dsum 1 32768 x := by
  have h : pc x = dsum 32768 1 (swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8
      (swar 1024 16 (swar 512 32 (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512
        (swar 16 1024 (swar 8 2048 (swar 4 4096 (swar 2 8192 (swar 1 16384 x))))))))))))))) := by
    rw [pc, dsum, dsum, add_zero]
  rw [h, dsum_swar' (w := 16384) (w2 := 32768) (L := 1) (L2 := 2) (by norm_num) rfl rfl,
    dsum_swar' (w := 8192) (w2 := 16384) (L := 2) (L2 := 4) (by norm_num) rfl rfl,
    dsum_swar' (w := 4096) (w2 := 8192) (L := 4) (L2 := 8) (by norm_num) rfl rfl,
    dsum_swar' (w := 2048) (w2 := 4096) (L := 8) (L2 := 16) (by norm_num) rfl rfl,
    dsum_swar' (w := 1024) (w2 := 2048) (L := 16) (L2 := 32) (by norm_num) rfl rfl,
    dsum_swar' (w := 512) (w2 := 1024) (L := 32) (L2 := 64) (by norm_num) rfl rfl,
    dsum_swar' (w := 256) (w2 := 512) (L := 64) (L2 := 128) (by norm_num) rfl rfl,
    dsum_swar' (w := 128) (w2 := 256) (L := 128) (L2 := 256) (by norm_num) rfl rfl,
    dsum_swar' (w := 64) (w2 := 128) (L := 256) (L2 := 512) (by norm_num) rfl rfl,
    dsum_swar' (w := 32) (w2 := 64) (L := 512) (L2 := 1024) (by norm_num) rfl rfl,
    dsum_swar' (w := 16) (w2 := 32) (L := 1024) (L2 := 2048) (by norm_num) rfl rfl,
    dsum_swar' (w := 8) (w2 := 16) (L := 2048) (L2 := 4096) (by norm_num) rfl rfl,
    dsum_swar' (w := 4) (w2 := 8) (L := 4096) (L2 := 8192) (by norm_num) rfl rfl,
    dsum_swar' (w := 2) (w2 := 4) (L := 8192) (L2 := 16384) (by norm_num) rfl rfl,
    dsum_swar' (w := 1) (w2 := 2) (L := 16384) (L2 := 32768) (by norm_num) rfl rfl]

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`, for `len ≤ 32768`. -/
def segCount (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

theorem segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 32768) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

/-! ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- The list `L` records the number of primes below `f (j + i)` at its index `i`. -/
def Good (f : ℕ → ℕ) (j : ℕ) (L : List ℕ) : Prop :=
  ∀ i < L.length, Nat.count Nat.Prime (f (j + i)) = L.getD i 0

theorem Good.append {f : ℕ → ℕ} {j j' : ℕ} {L1 L2 : List ℕ} (h1 : Good f j L1)
    (h2 : Good f j' L2) (hj : j + L1.length = j') : Good f j (L1 ++ L2) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < L1.length
  · rw [List.getD_append _ _ _ _ hlt]
    exact h1 i hlt
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have h := h2 (i - L1.length) (by omega)
    rwa [show j' + (i - L1.length) = j + i by omega] at h

theorem Good.count_eq {f : ℕ → ℕ} {j : ℕ} {L : List ℕ} (h : Good f j L) {i c : ℕ}
    (hi : i < L.length) (hc : L.getD i 0 = c) : Nat.count Nat.Prime (f (j + i)) = c :=
  (h i hi).trans hc

/-- Checker for claimed prime counts along `f j, f (j + 1), ...`, starting from the count `c`
below `f j`, using the bitmask `B` of the primes in the window `[lo, lo + S)`. -/
def chk (f : ℕ → ℕ) (B lo S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | j, c, v :: l =>
      (lo ≤ f j && f j ≤ f (j + 1) && f (j + 1) - f j ≤ 32768 && f (j + 1) ≤ lo + S &&
        v == c + segCount B (f j - lo) (f (j + 1) - f j)) && chk f B lo S (j + 1) v l

theorem chk_sound (f : ℕ → ℕ) (B lo S : ℕ)
    (hB : ∀ i < S, B.testBit i = true ↔ (lo + i).Prime) (l : List ℕ) :
    ∀ j c : ℕ, chk f B lo S j c l = true → Nat.count Nat.Prime (f j) = c →
      Good f (j + 1) l := by
  induction l with
  | nil => intro j c _ _ i hi; simp at hi
  | cons v l ih =>
    intro j c hchk hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hlo, hmono⟩, hgap⟩, hS⟩, hv⟩, hrest⟩ := hchk
    have hcount : Nat.count Nat.Prime (f (j + 1)) = v := by
      have hsplit : f (j + 1) = f j + (f (j + 1) - f j) := by omega
      rw [hsplit, Nat.count_add, hc, hv, segCount_eq _ _ hgap]
      congr 1
      apply count_congr_lt
      intro i hi
      rw [hB _ (by omega), show lo + (f j - lo + i) = f j + i by omega]
    have hgood := ih (j + 1) v hrest hcount
    intro i hi
    rcases i with _ | i
    · simpa using hcount
    · have h := hgood i (by simpa using hi)
      rw [List.getD_cons_succ, ← h, show j + 1 + (i + 1) = j + 1 + 1 + i by omega]

/-! ## The sieving primes: the primes below `16000` -/

/-- The prime bitmask of `[0, 16000)`, sieved by `2, ..., 47`. -/
def smallSieve : ℕ := sieveW 0 16000 (List.range' 2 126)

theorem testBit_smallSieve {i : ℕ} (hi : i < 16000) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 126, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 16000 → p ∈ List.range' 2 126 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 126, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 16000) _ hall h2, zero_add]


/-- The primes below `16000`. -/
def ds : List ℕ := (List.range 16000).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 16000).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 16000 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `16000 ^ 2`. -/
def NMax : ℕ := 16000 * 16000

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]


def dsFast : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def dsFast_eq_lifted : PLift (dsFast = ds) := by
  refine ⟨?_⟩
  decide +kernel

theorem dsFast_eq : dsFast = ds := dsFast_eq_lifted.down

/-- Only primes with a square below the window endpoint can be needed for sieving. -/
def windowPrimes (stop : ℕ) : List ℕ :=
  dsFast.filter (fun p => p * p < stop)

theorem mem_windowPrimes {stop p : ℕ} :
    p ∈ windowPrimes stop ↔ p < 16000 ∧ p.Prime ∧ p * p < stop := by
  simp only [windowPrimes, List.mem_filter, dsFast_eq, mem_ds, decide_eq_true_eq]
  exact and_assoc

/-- Restricting the sieving primes to the window endpoint preserves every prime bit. -/
theorem testBit_sieveW_windowPrimes {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S (windowPrimes (lo + S))).testBit i = true ↔
      (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ windowPrimes (lo + S), 0 < d :=
    fun d hd => (mem_windowPrimes.mp hd).2.1.pos
  have h2 : ∀ d ∈ windowPrimes (lo + S), 2 ≤ d :=
    fun d hd => (mem_windowPrimes.mp hd).2.1.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < lo + S →
      p ∈ windowPrimes (lo + S) := by
    intro p hp hpp
    refine mem_windowPrimes.mpr ⟨?_, hp, hpp⟩
    have hppN : p * p < NMax := lt_of_lt_of_le hpp hN
    unfold NMax at hppN
    nlinarith
  rw [testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : lo + i < lo + S) _ hall h2]

def countData : Nat := 35032326470040728051251563408088806043178262727455311151052155631179514686708003356871925108132381737418371028992805825242737870815962877801785207047554661790499120417631325814143490967778184328350648144850454287632990778042316522814230431763231914513558606741767168885149344611975707095941261199473382438262908319424632332392415405267336286264326645268123213171084652909368044883192639850290695135541510088657881372394156028120299962360483254729135432894629181400419863030424136384827933798566438708721943813372117939218748545230812885315688263985399542035597195811427612819081555979389437829194259653239399386978940579160470765451502214229118889362712265425923834587321920838366838558618355152669088339564084018865023433900797191538742966381415853892646435082058576900815187774108651482092005049980088048702205756049188433360768989610010246676462054074378638477519435131304800591892423907489125289877749139362098374708628835060377279586435639289529742909677171560792275403152443192606315839868889198136752845005532416843830525794003697121495995583150705427168805091536290276498583032185067581100288124456393971901250137037774130941547348042249216905788876417815642791335589412969632659211906796291073518172591518829884045846519139878735060294113076850603207152074479198471156145104170222374672872876852016581800325119147814846045204271614139008730628256151496772226491358336380533829022601306550092389145239508937380876622797304304110155731028172985424124949094988444133467768819806376435300765507567105302542805606734937615545837662998559527233127377658252542444840648934771787699548449826556822479238664132585388956788566046568480711319010430764028521748141503703506698142454004665137023883131312271364769950602432277273499628631910465401315644816736806726451774903000139261645784721188426447721573622984910979844727516717891327795775280168315548659904280434871668934601279846607903616273314211571399582698348637054413221463040091359107997216684693260719799642003830782448856712281161303867552912751131682600966135517725387791824932216383599623006010941190944232217492330019070277750141809079715656335168355700518215935418131541069626406185404408790092193051296562202311047645534528610752558799896727115894326953947327250539401146797590853107348790878148486216772465584010469576057494376811766381705107312421765047608319330609843937825453506462221825971146594179519269273399898120393024769449712061712900885315740348015829312862963049060022013155031384529673435417517717226036093698353206374210226638232316775882734176060503715846717346793616836739285748441383645122217673667719567247569798445554898449294579823265449313243170437104039088541153196523095252279735843691635809945232733660888734310978169212680017295309567768023313975744565540536899267572534858709333849884158372320352548275052261951533553425836646240589270466763927969554005528365237071508542155185480777916246892586372108951215182772177151989916237041533197533864870381295533778747158750397392365908000862938289924971719041452380462191974796091662489574468471359861060345425298280347537099166805449283344332011880861599909275304905501135014873934405030923815928550860137069755615098840997817809939436966046361096960412052150716132014783068327153789622692226068529881891027931574773837914423228007767347643299857706421088037857502023344828217491115171790331303792581771462416251927035413528291522051841528375966246865260617650814919974429524100570730958264541545885191868834136592794331372328199030719846492707049029168306027252150387295593714651884928764805228584622452084394111471363540902911922075920153165037511850968844625188325605260529124411002535841252880186623909166914925426018313871478272754750240525942410204896103867803011917504211444177170209786727953554888464056356792140238979362682392861674816511278689321076041837383268048589137470338826038675187814320745335912818783497755373372190070887721049908969159580706584949668578508930528818647163839561607960065813104245898249679421427767897048775868251587625634396884490664697058234281145138452148489708581949622836746863210897584002286125743789408501963150294460888714726189844201118638069401691513745420390808426909509928404210086785777025079122170866421464270991406476384838193555418169961434584748971917501475110018026216904537909924455785121559605782041893687698385272641999826578851277765625531471732722410621023917986082645714915030732273744612094058211184756285162125587342853909008950446040080692071268504448314416806954842491131038407197864508858551744757307141296373447529673744036691820025284776140878513710110264999599474018420187231337480351914392607936656845451314095966195744992143647128186097588315879857452951638960156354187243642458629313806783226723160793714471578027086815045958781694220836497025952149452909578524205616147179722732296600363534098080029410923472433286549095899218743114938425334814610918688226577149459824597027438401649904863950570802301334357626947815089789075324741756357142615406688755066416591776253527528048775334404032567300098322236683406093257234683227824060528276747489928727122256385063149205559668073165557599217486733988178180616628492329577679400398442058470526721599216293967384330242533841368596038045275861356760271310809187299549591942895891973934071315796501311748194454490575323681302563502126436551252312698469548591600357249244669352538510194429749591302797498702497713675997705814163312961617019377418332579918512940303144521321729581341371164678899555976465032681481536271258617944493290172468022585985123236093494940447718623454330400450124113119588450788181573577999386005499697455092879212379116258924616211588853946954208553407731033297396095228499895982627682984078537327002002795425232055422697706967857715215032268465573388239997020133452220870478720077442712318280808691429304141620993870827055248754714242110329688659462661313119215283905272419082281334948019626428072665001141574019209875539555067879316118304596100076160867126394876566429460566034496827468806950393046694746783599753832932662554750586391650976229995513724985470357844235419571449389761962676194915945754691881060545311492441040937116733355730060560559841323411327916998483968795838221384797528053852762572730638590840348592851152415351091130479729444208713152537475860956007213544585518233776593910312115148898224794157865179192808306404500275552055251488469252894164620706407562411943114906721622189411317979421389839852546852014323537635745009031352738888081021749665915861136094328833234908541174646232007202910880545471787354870987144423176715456950474309582236820407491676434965790755407072135601485508591376614197705163627094927654185570979424370453656510509225161776583573891255619054844603753886249752611246370498238914846343561700472304045723436732222824965997462445257755232412870034628126577955726748196521632301638655872118530048131730337679111389797070304907398726256019873756434666131113552365620496093248032781844111906161771485526765228640436925149116455458697421517633177571585212519567944432503744527805826567554843916468067234385188968499738696400769143075477095355878564919876227493757621474659795493170213421030340467584331715726428832601535613130090597893453698835055013506214494413363101154338873740145757366474275428359783630856249150039458133508113807596042086241026460346885627140460687674671276425522315379280544320786309538124004180702824248059086785307437319641018012324764180140857547687523324354333837181598484248533126168557626858912565365659537911839591755421978808777020377479288677606002838431115753289590079891477432581200797056782595459488878776948544833502477663878556361781659099664340597234021402341009692970974169037758199454678546062540151667168637993735685237381170375827315964367137129936948754430229939121266995729060124984661894794919294356843204112368244390815470782425826983614115191394787532875561075079287501189673281887017832765358831241621909392172184758031763281272842071921670638100315015554214290312333717832719004105498514787439827680847987422918816511164120240521263638064297146012750759000915924524317236700607303877340475057317514238467097401162768751963316043262720279966672721922690902783619957191579225889414676470915014432387144609255036365166907569972094118970977012523570620915545364965317227556028326005354332430544860584181055712245697509869947332633167150775278925579885357715947005279616001574676529899026570247834916275897851370846803559503707893261418072793986162264608488975737380572266967607903984168647936362545714818106688549547045486692904709346515917030633685515292053457062330166265080970149151704054531472730689197690631157702674558586671960821096458842520789955485262385502682065562088869569287315074625274638555219440907429976836524494474454800048704951508663710680858136570527309652714518261387323698304601209543557079119703851407324509867029737648243078490525842970616059941019588468295566385543908267149957304408555334243359012077904527872402925202877132605879582996520099498697658703175753866897478224408310262157958614950987565210924868478208833634477080662934534511827081376956503937584380613072481158953377026629526499398235841709806586417770446958389795815373574183230776655875509802155997136068516018666101371209999941995872438619409957472192086249156550065558327642866748360907286039619679729113807982453980650567452530056592052030816616264869950953709521833601670041796959040281832363311491923669133060256851852784298183168663728061262011663780307422231817991954877383891599426296808191166799788576459234865040204999478438364554920521200119496774481028408890915585755334858392399011902841380569932965736157628625270571782715424351908631291175880458687205770071033266727538242983597762218756823283813143689250111699217769047817271857045724638195865811901470928507021337900922603168328322884174284665237326711486623194930464932300534821706632672221838298487750144344512138649010936364439123631246889260549704452178839881951200660671899893300770618393704910402856890123422867961097522567848507056220153815642719235695418379874551081350742019436310881873038351244458455332054216058449024858846465861622922738651390400657430390276395293946708680341195416675689381902195017813221023582242563199719571350814195064850433696410754016346564152341699955349643406959147830288063029721207171425742631973523886335268383193950927995468425063850956776212278248585884395959457062442643866211913430646573258778126210844134833852027475749960792931674979224248355978165689203300076926717104246334024633904530827943150426582649736269852543826588367719172176457259433498806233946516759797015988842950255731848780509369401930947774401555962555984288391612694933774638228832484144501182021756025403037886501426099783144589921766002428197349322409672268776482057638444209007943889502878132640575394255546245925829603601525424973529624377068384069482597423578939044062592064606696249861721793338807287355735680561922528298015482321412301321094771538719311350483548591942661436563663039046558084802960590306901784953634809369354918426713366551744472800875463296420892839725771422878913384008421594199389731349820013945360557311271003926284453343271504205311728641062961378005144575868585777784989832449971942539490840314940636883156176206432133011133011338673813779785875459546127876552213960216795587787491465409264236436605041460217135611829607163194200115085133592693805132782809433080185619362417287378884726997167564212483137964853707569705989633679200603922536578669603908142765864666840019407682298355632512571542231945852990909736239308022856153591033263044125327199696155628621830773747770127939224286123525876562926471773883243113283398104278972427493728622850370240315129100822761621652639250884338449799910941248546836922134768891619680768194495935600456886831702579835207396656938875670736151865362178434216476844451519786737670060033632237891396157772969071479841991412608088804298211510044666748553626649854760267260579416508438203358215413627787402695740053322129928070117872171731932400279019772455942244073842864497813992704593876711269739971313085973187109794659367907009796588322054705312673875445391490399685577741920548921200351926287815461218285289683528252782670134574094315298190025173366876794369372327039231372933825170809465271861582032851973209987400459764512182136841171925114283787999840071018959357982506047928737282492719900415878739054735796926718189168786048244332278310571725185873502680799596972224387384360481324207384878291087792852912795178953986357151574815326677290251873424219457479565686456672933779155717312181181563711181253857380357344324908127778680126955397829922727424109926340108327947862004290693774034695129974637828848033260959651511184772035123820097829980111018162834738018780022345148899769448147661581566008411509057423761267866598996749771058202415067300925778160216749843152575334349163881963936383087102713249067745060118112434208318971945492378262106979396446505169247061239129575166226397565878336753148180764583113786054110592659366554875894155840286439926541303906888782412422056555309235217309673168699481310964743228309576496010278759780586567466940326712379795818730429612070788162148396015996413468970656533765139012989040073249777739936486829051345942256276946387554439416698981429432144787598549344326606685810799911472204383977479079629537976178005281289761613085333362087169559977978149918716914178890004264990571841350535883732538626036037572480286955655341969460524993448603653169911026396287458656451091228514333777499411696999221890189992805014171475837542196616113744621181769414071115019409566322448936690556903236242725043133232842240580266424936933027591106957349252574737166058958004008917034720815769912180042745478866592638220817832932009146465807095788970337231666713860984841536766916323674286561960776147738071985937604305040054520528172008496768970003535627959784543847260570468213421381180306442306156979135348873549609268357747979607797003840959600708495459230359131431930362989648009140619937185457546492848615412844159699996103382439639674106402908628248145774628375221597396015566329952429408429621014495090329761606332302764285544832881557903467912646092433179978615510384716904909320848525648284447774413249062127023926525634706872383969055273346158392662199933682326983943829130944583304533117458552356509818974814299504582051582294946108761005854973677439686391586416496596583596891610314393721449070784072023944803121921518948366632163820980374740590612690894529405844737993885601998639425751458005826677154492412525741171034243994557790938716674294093694431601939932157595040442468536970413982877331328722834540689592545153817468173327874231127966732369748717250013406675857876477643710315733485688765841191281170727758082608073168123656047105126500621297666193664931479937042933755430805471427021185609943937184175020199527322163172393027148202355563465969880612766217419869961073427050302997575232337316855558978677912628953816031297381956111867358870648226258836887341579910490784789297878260790330798285236634114595106195643299250193854357518118420077258816503813741776719601363046823127445662235071907125889879053610535151846978687578809459642595322863710639086908379729250240444862020912590691165960742775165901362726310138930038885831468871000374009580343911133659972111620132554332385610764314346486770003808580254565079223899222312600001680489739305635270347299849058242444803000699645557818941419923535754508388773759860597273720816714631940875175234175683681645480162669062771459139764900240993253052968615053847173308700093574950336563809769544181221149660729263609256790367892623483329743361147236527774654925448081365558467175477512001424680317042442488813489447903927374290012518047517699333507604729939345601648606311278594157590336768581988954698833431468317241246768943095956874161563210909642494878376847399057385335155539666563450110621580087495770636525106186754689894051490480780271143082004071729329235718394125691707963225679064715103005918901414057372131783247921370396354992241531664981049616855460808533020634083447241663793829958498859202983977220691925601577440158424420377152928254869269750499626983318863861952695671880389925061412291155502390964763999419835414735008297881287464089926300648863886451407370968601588912250535549762844028912155332422355006399527972641116551946856337647970962441180500452036052323844863656014100936061604652565714650768877983487951973798408160465254451754795667626398534200574236704929804181069487460216582229847789768774062743011465138710318707840276614766523285407359146261831739416796747803307522387454865176456518444415847583948428508004866224834629340867954168917789042174665712871191165798104618992502252899435471026912064479652684114441654072138170905221124699167053003715755040501761469230620995339376029994401678967653189014666852254444004947935506936368451775672046330033966517169416178187030722863429040405839790004986419690185592996039089376970116248327481370664696070360094323508678006548413485187036012199840555477531313988196228484894527028080939315170019900306785968186148945734214105735751917285617657224866215137265005214542138126585249235078001495756868993033095826929381807649317626906188063388951401899788365757646400980107199246234648784826653435662442137462602223317644897038436258968285709751169562773275769612245996119980677501771859793884437152782936645212413650149532111149049565874415184311961944119636724679186300874331466495702991893480442589927995047585236195670689199611608270783185602540210646968185298890493234552223977311071986764154165905766251331139843121300541798209845947022738911217449864927252699149459574132486247148144134027273793202620241821041720571620093981270707539388465333907136524354653412023365327854914758455333112889919771021373158277342846011185746359042675656236719919633694573449158100558298226824645395117372673556478012027192495501450275351409017177776247042800005560693978362806960540081637291781249310546969689422235699782311006436752160225612068686616479772165378854396997802964658312547638484942912053812370319353752813940770160097781989557272436706616256769621571183324277936106290896233664824597157648188138673548006101376874745967672498119115693990229683560552478265954722322777649815791561241441393720018403320569815304982820630143939439137526438277523854472600257095826432245882612440193352135555226718369225255628571605390116071416535150144377793724567380113557429623492589990315868553469400392598622073060186831313838812889134822772503840102750840926737423385465377211244838213556491359613017075102945283609281797310581924170191199862792579983520899174341265729447643837782894242067752845040549029737363280406725924949487315755379620637219169710504852871020494595494395417789994649262617195602255691042623782505660815686232326431628918072489273671769211441118164092901918330744017680756379595519961104230631340775609173386401160664991235925194292181453173253294459585625783163842436018965739570944129481802781122174636767852518074628716004965253190949974389538867174096728228435584846074217800606300726768510743639399377300068417207681313150562211418329336250664845748259904630921254080666388110225509637415791313324956565201004012837730640164273990064247431684595599619216250474487776148628566938299266791049324628229399480485483221732247131869450396909783209283256001741279958278295532998638907085853946441801082092650014904334553468340152616868495071785401014614478076377207431594614597259079743405216307358626801271009101176757333288469618897091417904209618828566873701377231196237884777396850769560152390305714736917470577809784064493001091606239827130201431029312091495306273749589549358711609977973339515545185660088966460377088244041365789603426674769209336902807745698847626347915775221920513202983513714988633516532024564287979548119044419502520182845616590817394108160793959629008997944977408166369275967634359886316021942721374140798941788353047755657347661120494791245836531170089092462175725767306577546892212422884896790410133150458120771220778648812326000157560796851554040558468840841450767163502104653537811017687193384459795398880431539346966409178762111980063505499780801344966585071296700339283982605041628709068257213068065789598297230767738430452758397384381873854771426484330402062879074112987436607054439563810354341444600107273211623391507801602874967296264071001162877636785440932115591670025131991115238677190064797950100504615043231487206225548123832156303278417272708335268822805347024693158279559211583024673802177736880009368355777925275052618739143011058714644032174146444704073201880128959397392859271112352662055917426059411637586286920991264520997101654741810266451599519621710412630419580042034367116394201758715813019818141908471424720753876231312319627301805137987142960089265386297542029071955211702086562159580360087409983912744371976116626830186331971211327205418963452203175327665086632381264572224353912657824397565472572082698072570400050607340107373434472815218963244985265908029629307180644619982132032997873375315220543749308948144438512101651414366713779720966309271439708168884064079216926274805803744542615995508799448503245224331205045408140548464780887271170981569773929010630783287332753097685997773530227513258042905482485285369545698911160474252709231181091681825418904291485006848574817562766274004464409883497605945277564112090209243132295510608703038222911840207923195114113350671436657035928844641157801533352863107547650700774266881282301799523860951628159802700688558208898084271707648712982272007699326511202023665121469317569510465273708003040282423837990102414895420253148150491495685698693002363342183867265559220119407328685637661281048486850442894417524574024832446098961427549531667534171933787574240556738351547040466767501437696381932552594346382151189851014173542465073555089163783185439866617090206821175517634775856857906096847599138711784342675972942543574933983262499321444136714320181625371911644306677875164552255334542892426438502996039253490218119902543884932394211142217987794768670533558759182294176003880242204846167292467031647764155631500255928049911776533769091291832042178680652762817304681256736883151870538899212096974232568035434424660648149741914151127906323187685263162403137972943422381447569340580766218479471526690598285919412952318158481814114084404589567011820356055113098990423566393678169246626654051112538820322487297743261628629442437366612607860259110194384281471833642370992898188457396243262758194036981235157470480230573959317643788220054499364819323412124916306346245727855301888917783909754028642158925347102376928564127042820093907990505938195890625419014870246684464805761358825911925430754839216556886310774075309769939278062543159628494055074219454857715701644476112146723665551625761870120205969398900693491756555565093624710860960700771968671306481631697175688808142266322830623142204901756199645117239894325081543499341176111117004220921743996436720531607468566069210692933137438221596099741980459740996099392805058664325645346443745430664519034227644437044047823317964560451107337719924811018635722728456302083694041854945546424356998398569213766452525888495966088733586718206306005376761935687225587543853470822591550247073640481287826041581521473532418110962600016088313106986276534130989508371237866351577385039907741231967476780707466294956202882058752778685399580816182210858802309416865907823539214094718909235625377867483154589287139413727816028256515681867097598797387374241816110245198427778740313995523316018849673798757960090653037298380525443527263836154142903545654093106079850487622520515008639843571477636312504141250429232216350718157342533877635725220618590517976621665378623264035313304045213841356234312502915205985856283816846397727316392532031935248424729244390712387578065034016395074094207152373518325987283447080529501280339340966268348829798435263437839462941800416500286020664320012080310648102403778311250403666763866232036273229700726059079524624593251604435722597040936271873333252619161819378750492356425262307266938626988231241101751560974694732042186701706325450010573900638359064883469014650498966425462211285645311277824607364065614951448374117516583864260143606459029327723859111857967458739406418995155046724060860568989980600433650158866397501703712074768244576698999121291839005447757087250533704865180162451714779859865479115374598112356733597255891135841886745483923539733342836719170970659163305269216498949033166135013239170228626431298078842178812620453100758416945348652662844140448637585661685629098596590297454671056765137060794293096071941910921677919367012517406583421250219667846169937742226898098790709419242612784987176143133626252007326067819350855942697207807954604074493752438709372459279539614421914069985496414862413378466076383224015083133099079980684525562977999803665466744529199950220299533548180260055352672084419843536433362323262043150330029636294132299656616149223338539987116531222819865929565931131142339511000182711010934693774609970991651986665513850017391500614319821080470625613556430308629393890178899506347365751209392914581274202256446282903828250360702461186112848046648545751179052526787577378361911109723959189695220070913006868429710774678957491313931468865670570704547811004384093071964277358872880984605908099750705845710081358973847893601419086808374112971177227268327380976703826600981544410192160799539480747564919247621256987877710306887912337690037861180933340706429581962019151465342824964997837861022543903748507682358200670076802869829588452044083075476020161860365895323925365697715981254268795362928724197205565048640727987076832735469125079251013689122985902847214868383060840058901547369190044501741314678854705827054341092615574822359526698169186427627134634071961962743996563172620478456765292901992160333824502573279504507238255380190978918456689201809782851912672574883581805535890712616254180655055976417064548722993582899129967337952412118257751928030565148775491562198834512765400983697542272615548306767029814902373190292797173730559324840903649294893110074220113011340503620093682312046911538978408579487445751400260872905158659550743551816055721415114767070005966334457975759726618280964688076688025999739265963289353168404883409859972949868835066516844954745085598558664261564900429854029266618093201475244048925792848726062905950941633364934276862981796056394453094187959313920165481504809042903868511915798080633422840868903128140684078573095895644581297578318625214781514817645857365104377901339893556936601255029954826964670566245399841225087401664125817274448895930298174658450099316451798057444184748006859864441686614222446806860515764823063631307553970399472200321089213436712298362534013369840266407273756014447635595989936263407868967636754333047220007699335218661704055513783092635610898726395953742815399287808395725471336873153873890194622330069703653475116302359323053276928440272004393826326138729495373658270178664575453105762305121202127974728697850482650425439228247699076454733633989390400386596396984042080549988721856226441689133901288885234949788222124292303748412632198654761791875869587610742576667079120598787080905968151501197028566309890016985565677988359085669982189944852927370896200689796671239319624735028498064122103585766765513164227483040111554050540428043582433777294829322076238852078994626366484860596398674173160813713362436560491344964740937862059269842475780474152307251441020473265192669598921765133080578564898692038760829234503797097581407155830932424542536540694840174159891538576734176241554023857422740916808570654481106466824209360586701020587196580007832244788249653092892556285164160758796958740685820184806201207445011397297512391277378189441070115339687886737234597377422924218461291303706513007497198818505867621705052387403340631709301659017358892846560714799923925940778583174658755113076749469740451514399070245259040405297591118121580894050636977964222409346610057852284075248724947236460253312568992418512190970785000152413521509315939684120534631981813338752196173031447204411108471241209404591107762264883290669315472179705833148825669777187925467095084719780633097659547017109587627912227445197885066597572978125465348284004821790295554909617504823304333731940708085912408867535135205708963885280535359884384847506514164901688069874047597097337492139276109083826462904088362447095698733998639960743199525623305371552040931056498904900231725812305929079769852389128874575072103568140920039237712930563711126997384603293810712590812704454770254051216282449707118241006499602635641332639568766631580835752328966079998440370085314446084569137406233155087003213577541421608777633332997161817195616404136560711909338626912487720890548235336185733501834095979533782633220869310508710201501658529853253708446445115184409805040461397597456690237507215953363472450079639185957748025458092724032550860455529231684066615473789041119877581773075269035224953981739554792600288083438608325885352883594906281277181157978400213232595553525657830126845221124101986552862359865507170141318464460689677183466621363794375527923282402417920451418742560593862653636691017170142734891782774927804016576425303844286635530165659759789206761725715863875561863089348591290764975793356432759487904059175399110237742519870811801960035058213062204690654356109685475417594826479883480531919477360861716881161866126907285767963796573923367170011994259953524084458048331034622902289935571762364998317245892592997271776464627903771745814653371065209618898350678844796007700060020060791930313402219384757115069739087256379322790874293607853144499232577478453271216729736798994058859461257649785769798172829557990437135171021654433271972391992627279271106564919228938973308704166702761200563977150345324125634775472651991828470372542009889596295588575565141231517790336091062673296409606535431692407810518350985237686208743037705165933333439882560057425184441746740254670362583864072413166007089309270963008960773867462448718268267494975571790134404892475820181108680529238651459442153743395608068712930599024033045217436124316889123650671206302520209947986129325106568277035755069034748957203734304216368226643065516347065849599409585268428307881536176325503036650854813686742002555827701155064624463683598448703260666404072584551421044928064792604264148244578346582979780734511764052230786975003903872232053992011722690883667097660926371743394270277562152768217002182699700051802992149534278919767153745179311553609599994230101406892812215857007372318152314094772960877224701105312293095060655151254170549229780719734162110048397122080511350010828648722217649740817783695405031463638281952243916398957217866262232300933450342003221008552708192635784776225709600378813881557807351972024606494011348096015001243513772260681780482625232615990748824595365551610374417699462867979456167959133166944680446568436614661789435842774258601248891756260668029268982654193364930408003311585183223629423281068353514430223696710492886794164816706292436859777284282579436077371358527001552944523068050091204762994185621772355801481334004454566602088673140311898859303722435544363626046068671647385810353339738166841422795967909408586688895310364118995945011026180808616230950379734866084588953049446975587893795453796458312726638896924198947327370170659258594250250537096349199474708498443642509556293640126746213472003492358398949968308828763252570954140040457657241027916931550784428536839246022132344004199125447727995995236756512519858578797805883023892525054803651305076791820405087351607817361458312216844163706553036936126840295825372885946101227070031320682524746716701252495524492744150965655384786053365354404178627850889258756869875963044824026040826295336863390019151022148828214760746694547452311569688900353356559668084814488669606413549839768719627736700358610140457128960575217167338242236387379447004903810341555056018097207456868729556038367053095046937491169344589318816371147954124058635944448691390870676839697701064569235304142479875175749350932154345453092560533552140903697563140937009264059423143947895465784795136743687801252216569587351750702077689882100065175795609062655981667567182408042924564749159382714129412825898559715139508976243362835794611205180480907987948255872248133592059225213183809780544189087049484001861251167588970193587028425068710632919388688608965403492053673391100519221662856471268162401667309363069880014895375229480296366300681001865660224625436921003684706556503433992459969668592147668957412763140971334995796977471383958245363139510973115121717886099876975741772342019469912705036421926494613095412549324710512087311879316713560915640304100013639708353802369579052653698683817168606000004858344995110678625455097872976070063507289463291808188983989975027818546685549776630957770044732851516487697019846506409809088491658422058761060649294833428802766945921684784852219148441280046217261971056214697640735567931277849090244899039301885927796076245859307611769519451114434763052456583812448162696600908851364587088797019443321809980408328305357804282398240095730286739878249638042306610750305450319809122126633823154558797088576221480162186896687419209975336484368253207644916677818757171317228134354466587633493771319981952349100498053094257503462988136332965004517432392197347206048556650078883877603532180732981937744674520052991325400461110519617778752902120889463975053652305371225285376269208207438308916870137871707017112216631430711253060651525205064575545422552865725567122862220060923746096721804774767759284321094332799040565487116558037905837158366201181534034531742297951229341643501286418269113092468626640839347725713962370227530947200707216786191780149898350677867211697372778640333805589323138823329166456329532225370103426700765082888996863277732203561410751211367318518353100666591643530491372540270493461263791763342431789906784139023190339968122572133621739248929334408161084797511556274533867369349745570935483681102812471506110021262578208376994608045091954653874948243497502032892610940793421571400266974344243761186919463990513796182080990459869786279632155432588027448395338493368668569281148295344760242197311630536147872894676204426157814859245077527535249020967767357667686137240125887099482076988607275869514144919102226668140614604320778193189658733787019929740615525477002738131077628858985555933802690750288956648790676876427212851894024216220398243427234125829608704689268274503470736277406307190932105757471765436559570217079046648485032758738900090013911131783418371091025101497293570359286463489996806181577172567355106732916699533152904072839143333916690612617305926345469653788604263515534800315159657263806233674753872129542973900067874249571626712652783537245086965475103931059234031256086608736515531631626340308507984949643333662931545015054682416556494330491547704823113851347840350897630613783514685333165251130411393185978632363115593730991854430575449114460834945221952338018601563017001061447290773481027480004349427150434977369764274092349286533583262864688266214373707940442409929220070883485247067147673185597877234087321815307522998661547944632443875888708849570731005856011655275028360362071407787594229425264901342373521204752037430731636110409659853302747960677127673837555104362773503094009585609397615322554113702469470419854300989376133130165100200604057666122859835303635007038582680569148348298632150996204989540694653978129001419706589602769373788861111632924653257904312155837523152834863601140617910773423435746018359067295521047077070853523395442640517224561965374223578725016195645952449714476805439079293453609377842785393015119780497970877004656785050622654233533837818431165720598801342911593425851075133326242928321961353561842958984264170186966146673469515596785471298457969710209501778388816667696711280415812209088839714257515054576605175404102880519345429796398183583394079411685537046837536350148360324253115139622937355821183048503500858969750027942996621845409180007746941357747206506923631290209679062462400322081939455944889185850117425897877082438330766762607729454883864648027882566048777826551412214447083747710191783532941000635486400303865440053191770947843664724298033696656694802596678558186497845056169318895759520892047790985653488382471630836675663974153937425859290581342772319711531497916368169418916856371891865188437230482319979361137704127969742301958610637218304207820999877006944646937608491830570357591191909615846461988024079213050737202006753563276052222064588688372548728408816677738987084051967221519667735360550964672194984325415530385263986693023374606584037037055249497245692565915640099207981702964069819300807608685203933397010311988021457274632474265184805096760379212330341396149642803020494961376559027540712885620670092116704523351799330235486246518732485565002776756038561927721984579176746355442613770250669114357072148262075922273517041917794629291496712375399357954944291179262234371618751936560331461685862509314096501262657248551567645027951599946527028925287632884923956840406417414713547917860601399810198359803674600442073396448265721327649598420806223270724491727438969769175973062824203997911085990988804954238260442137091370312668912255043004796252431352235385422509638231005010179725598676917661231654678365021003111588202337239798534415178200082079223048660355210092425174413453635377428478172867461359585028039891162509234991320885939850129179965474220747855239093045989979941243365592783665047366759038505525207540130117000662282896597896434453249917697701905747333948796583323031305649997184874459552324844596097821450049164143546737301228920053697077818110733118431881824683835678730258427648694113501145739995206338342842776125731852135705223535223793875965016770004467416830850007702870343581415437821925013335221955008466175763112158357872847225446705782977649031923611408153619392119478481388443018057612900011598234251982352914443780829587143093321054978059544003784985204118466727132681918171738368339691706331640610824569100822772841917306581983419716615313848259684460409323776807914592102402450698233882997412795658788527493505535721755816418814958551077509979962622057683466840456638628010146425816853692231639037220461092678939705091148226949171803547093922528002973598784652295455455045409429760102210646143641987095492881940198063810284864320876585915629865939963849823564267081807877815252678378471443929648451284165146900678640923463508644476617040493383021440585620911413576573134325275230269499149663842069860935474570765711240883259519757159685606705873220975653940321591727315073514073667178584641525303272833244159896572058239797569729588841382008853031944081171224331093655554578737678403718194035553845819114282668614338575034245746377307644088479367531415027914033296898035141331805224239471572130811435148862106899278313600741426755323021637610800664622643610032363700639184246244889150978511865321350742140220778162791775498992980881046669432467044472516235250080721634924840587721549613631392479594837324794403992064771310586466436600806075312607256221090658704661593591208583385160953455421053649894957548541218807093164357461683879691396789900693640990930884885759165031509907443951340773587598413813382241332671393833821672843647349274676035539745119451987515529455664647182032946966178076163672418037719837546966869697011586557307256762385202787839811182963855393878348389346398798846399740848496362561290489388098744323855189221184109886434477811044149622781369950458986137998270072166275765466121200439378227985882695981577957832760643211178051172137457477079347211085847367444958157372567122482682875676321005081955365342571161913192343799669533078556293622301406012208651095692041101374956517876979774249728144389616013546733135687598041795893378829004104209169635825994883857778084394345883851365604463408135394362862036766119986871529641915699155097630841809545119689681109305311923543833472565305441471024317418483407330598157478945079317756756327488952354317083569528413443571626459110151225239768160986193795417877332719513882154046781854991117838103030352063498715658213085887097792190032995776919688820736906769270499369223032019947947230990563008408525106506180589242122931037046248441254076472555103538174143191492061496839254742387134533224115492878616846688720655687772365445503425661126042914494599142011840846420214365274098175830588393191083181901753597889874560849100454868871887071630576461243169420350540378080163320328451681752909236140384824082623198383618241490344554058663007166217358916590347722054057007212513576749171419233627252193079474772103432957453707103843199274048470173542829809699852109250599637999203431638838277525412192816867309999075799957234764011811826652540074616200504374551419744939327213544937576094618731141216185082603977394789613977030349471635756205839906364187309748887027373789050076765639270836075693398788836256545443128546265923668981726997438535257909094059154595576876364722786304916192848679570995135121867510987709035372503671619590727146661553862849820958990532320688830981129383337461263002908859301459967519799649733997060633204246439059772509072970724443699573559426269078057642857497736387851015246293279024297268511038954798096077474169736709372949031728826238182795978442965803756804410418647391374179393833911207414177166815425411947205062604594816986100071255633652421456196936148999429488717385501517235427234282461436824244713887700001154412079454721082397025199663696030819915072554203894235398839606103911683272159584469073750867109279094204263742704896370054055324844036422057529177316270671510409834683053699473718756487515356411322750541140173321704663440148929632986463098095211488155209309792733527395719224150286054882551594683242614819248227590187772847826286651153141041563836467294515539764612870232447078574433312247342089103348718224780094453537038659306475196069692261523829250002195704439397083308809435242759604613934173227522198612269878407291010074151523348069847396483235853314403623764280213707902444442023570120950705298729246517338464640516814506281491096012894531811986518242815441258286482659985473305743160573352804492543983980369772497733245670653037202493618685206575817933332899426968575057520467980059096085063102385031673484808052813917268156836780504621476339484598701087475838729486951519414043910243418464648284052210358496696821205402431655252681901364064578462481940362157502075569224977869010017631917386842977420562309268683766707012628123495547645334148878148162677138055112625957521400323142036498076467565376784413002870821883905931708380270924616247058580756910708015143036659887912495484869148758846001202856248231034141490173802894139632052226704687992277520666726210738334398465952234896517750785822087447639287792560421631100134585508909490448105140137127642119965968188082962758841003919431124877683735765422777454527446825461347594989309293746518738329512726021790892170365339200042365816783950336065823603875952624858492517431170426380449611053197204041106964982332287116675133469513652995985819268933902173221717954456125006232959707640035606537545402122644920706298878859281884525042126725252365276127920312963171006186832220876247745682213355379054024732036447445836414768673454651900847978797121225567291241955329336490250485911193278178980497826847482896342059655832408613221235582077020619092921205252813652917173793933845645663116913836131253888716063702536127203544410099938074212940121472654633956429764461502065757249079687421971619711933395177905561684544897285258162080965964430689372416424518751695816453839988448334875363386164314747545788462252199309440130802835334854529108547622529280400523457160317477317330243938835283557276883665620411970549902579229615969082210206568389830126874474056960364092707655914476201251588999361494548130359985664329863122163185860542693302972471129712968759796644477542564118834287161929119806110310578233589436622128352101856034825568524297259024537485588345057806493773023738294340289680955489989567058998213972994708213648855217006040319433402959426795789607569242154028677176516863930725537283297535865775734258106514191579791383080520714404506847583631574319440291717504043966727437749020491659903086224925793564870752626870173620958344455211859101510003905668332781959697825453840418954888126122918908503457168825853104820080281523952421912376363152230824337429508500996153608292045037094720664531896964764861449083977010057234444414617588900334445733254893765089559142951510954678730701995344270876605054250165484930784654031394381959083822255055192105275761620977390322990920142708058240602351566873654036376037944227417063151515594366757751534756011573575364164064076100575445543990832638350725522301842521673083152186551804987805026023131088066776429114497979259265797886296733434035870206237525951381160984573894016701515479344222744775827622086022173480405818650380474580878202372920858807471088621931406177241885464358914618391092202097565062121476307191631804088442177020015954063994340400005749184733230130513487732282946335235008464158291760187761275461238857452399960584497193012312479778415459355549490324476293977719390790461557855376809765616193674048909778855712173488652404061830021890280014521545051322180310469458957686466595419393385173975925063473632541409658904344434593697783943205168556818757162599093985785280651418843888023065899282375044178010111320861922493394175380834753351460635496009604227619136413384425446476117453291047490608649839514932132273334933426469162910148260133147989716356169447519657719376409612051258863406653826747009334673871604928660280576502157796051721407045315145140052622703364862815087904938602163330488593414223414744441379576540768167229327991377492705214782505316238895365148476207865624477699075422847935559966249918928980409593041072658575152780194262313892049926934746441242366640721722623369833771549081601541190009430793265537117017942603128791036669704110373672359330038383577746247546347341650125097055314633638312886309828073183166369516636041962251829627740871830077306587693548294445699060314112590269237363836305683454816259829998607915802202580960773552997806708464699561347037015300272252492203529503938332887137864780562685466090245826383064852018084247195585087529898932910660361147510916622975040313114818248892801728449838648531717742055797418165110879006419307834717311899054000236902579327184916919262195250476010305845698885031768365440181193646074661136906687520532375378715876839201344008438609726113128437752129668929379746506355646344783745582366655583874632277906945466654063730308205649869246907958910593281639746163195151744800774634382391899664144821855177731363218526389438338355337531688980144360925392941100555268077933022332029814253358449655495349622220327360461378855094997830322342777542397005617153284406690271523349219208731428478747906818898917487172347942911948802979028295386557516765407463780939693979457201883888902314995033080643711588458763734370485182015415653684852488306903416464060294046105642691263796032487546624519437194933700269119060201902005307816654058898646261120081938877378959864577418136961644470432252906756669083140422447640923734417026865895329484124508278851691639955034192213134206902188341208617129972707623517053313960244327289441103095658009576274073299314421277233552595039136675126047156945172459274543978797480300076310855308668110388342916392103262220010828269505125653861915107696370548765680232818731670707755784550000875781127037039092264312629524318382765895984959747706011208739417585466036505053476362928742628842545359463481549529334788294307327177904588392621933969001825216114194075916719159032189937794853591190575039194863742421082638155895040489661128799369982276011880961984777222146352740716676080604039595822802906546273922004717672878559230914902169548274173351331551941288576836991536337490314162075307708321632656496822452092543539750858842742627721435504831902720348150120504089675661671404795153623483044990078921804918186912142910037568781378388433073811705127460653190748533589965165595665603020048182534891587913291757390071861135403072389006450475480107385990502076603792548036760174228320533418498415490830866136841983726673001508294637348603673323028336885789943032777103060732423840855456891898664576306378641685593714020025012945261082962751077606489707927927023726569571531600235300278425496121857889692275562773447609050241067608124256193811635499506938602615800270326622534556268580673954124492089280641631618505365303206596036598556222878566935195863396661158238244113350790174324530407654742079225833825338809534156093264726016619695358189163994877151581890781852689772768206899974202950926139597464644358205963778883193623785705429496864762088620244860322653184988818458584253906810657758245123708829396342150224385209603182779504885552327656189194748871346903439939265111805087742390439390160358323720358595921981781235334784390911835956071486374831243798443757189150767469122229462933453384008359731365184079698848139423219637599647574221425712390696114948946496027579822976427689936311620786532455286873866326664517927616458947624583313414478600949829599746836999753612705845892997305459957229221582826897602890624709945861403355953971349742706429457461829868952876727049717794025869651234968338797179127102469244925792133201164590667596406599248407260034643617567509663557155940680108713210743621249311874200151063085430793307570177614460794710174960387842516301999157306306642311391981223186509007608619303945279895784336400440591541137906450332224249515605637368960068105496467171209103714952643673252639415406669250687365910306453278205442363844525048640902073099762377135764835442982284410771445396820989367264856121144701948996307276209390830025611725395653402152649795189865484007542840453081563094467486802194024407032353180481792159015863614776993077519852910158464127238475062988546608852342120930866178133255061584282941602362660293452811458372662074001983646506234479010141771086156824032945769528593078897259436276896666794300198797292708577528034174976553246488075557682095235180288851191917800388548539415831055497790385963857495631972543965532765729338594097820122235159451346053521657849645021969238707872154648717393190990084386786403818802197915492744972981165787628570124128450978051359965277203070394347259800600197115612738225355135533882353097257988856915808374897243045229909875739887595992934088365645582117319951120619185483295751663292542688718151543602729807854347938882984332976264622722473704476850086504049097227691634437566091010221474087860412203215172936834325902038301802817463760886447501873590732503743342450239336345756214414209478596667828994215827815993237406214621567245973157698127343464490486911905434471899939070871107254168258879297994384687730226058649105094131685223204377852036261268517659251448413448070487025936308343075066716996269273120866869478758148719876231598652599253041305450574485943956702807760222806498533693161313767869529116526355937017105735070621891082526133179130605114896653235656496708325096880812546925625692869905189673545139183008626123644778482660120280514712583142327080857281908580456278141020628945810469951927263629459012431276633817094149113476550528903460020726348410049293417264238949845352305775764439446980047575099365955391049891067012327782194424017865839863138476999217786869743042351634604374692573190740333673693106185109585761378379784049038652735580548005795886956634113000973575322026251984449690974041221701486992714241733681498325424865520026842380566953552224251861863470540776402266742754958893458017135914929066537523211634075312960971627605170183801201178711132848757848988397396327526337482268665369170813006123126240863689853542143929192805995805582162328478831991397166477499384157250841272926681586579339964241528348593361354415576078496904547249611754175945215359088537124014713865597594376431288724436202506636566638139375534176007842008398149773395529438901036110373426340677156374569547240306111172023628531433525177756316752142209757521401503426527359652370877012138418827763893530835380832588549063887109587865613267171174615807213045007029936808006937703841904065453745778359560532351870364454176488927365839493066220686115635369095954347336169924806850552530558261059940319855299082657270352222085703280710457386127851323132340100500202730690881227841469907711057498623637187761156223354391699801120064008492622684821284571186924745814038788858282974338808107212013444460124569029045573979843980683877486409570060125601995045231783507294966096429074938393531214298770087228253616537113417281307997770238912152938627293480195781604755096501477410863454066517921786810418679279443013011725433603002151381911838999652606364573408202621255580098103737980040710643080311435820537692364530367300975697002858668820949700420064751241043631123677177197019936896019622333965222443942425069516860548695365206131812735675014629606912227001277328572899580742615782809088016266513272276445256683946129531946943650778079331038215289031006249651545108564650024343714896846359338374205085251933001756953489881786271102113425067859209326603914471344569317006259797458428847959327007603947256766257354891199338924796472770612788200091223065086531633668767213375244049366427149504063237134642205070143164167556199331552828930668495453713519426124798118716021161118613458053332420158457789745571335184066263296124339156443938162423266119226392404997648540013221817775724115334884720325603179657185227978481572296629161184419681397336547029467858144642564388950057634230247009643317646664102307734192139912356244956697745745253266607913576666972094292031164354908132475719509061861769609061908533579103493091555112980573086786487953083649905741966315696310416817813333976056170978118652799327023393310553040081068555593476479149108953852138576380537621053107568148371998218010801440984624609548419697069808293308889718147841635768979188196786843534291341778854451791053162719184322767500904824122904386673278841069504296451230345820071460332765165843844007627392100721761618219561145781076074719658892279735390529534181922791519293627185600541375098700302622401643037735964125138506355186547543059901582453031702896163492420361658840509419227370639440071441117676696263472812497256848356324823217171156980072330071722908178616009390266319070859240869897437342746108932235415866848946630749000389705951148999976502098411238450844459406230471945956652707553372882441395040607915290329600020824683971858676468349141896994702993024903281231103599318761617797552485233506317156974512593025332034069121076497509711710929892864172668555816444527626151090381004028774189386184288502800939943643932918193839683332028551154188938315797864569126651043659262898759176158812026723924979166557441977715959861888294080772957872811995416749611166627989299684055302861282416427272509292015273951070358429299782943758488633706020331071101922703719376744017788596058276139857301615814441295376633089187499679467137967348134358362992104580702709657365382066381223123573832939014278780266939048158027818826877868927636105093116454998763855531976837133291482391441642170299481605170087336944370298945664600754895071982138380667176610994531334239755630317897196093231913912701325037482047830707615133560664750311648488120850277689448020836113054099623713882286023252314983872026980553227523051408900605313360281105699557921911952849211325005047668335443048878591619046353326422663213575249789865922457275384607757381611624364235858084658837628166276974651277666415447463461641613148698607853025572444192527215014860709403217209066625605830277480389339449821144297868587804243634787549520670534885903574528105107262922507734243016213813191062559656853936950094035287243527721396626030242533471070101955183080101172607178288372560825528657831842868627253125856123345466775725427966074834836441946200996191371180795627325471656023641113396078951242907281841009727431649060511267522751560229552460608198588919725768990151562097568672754108993189103044549378822089081025281493233726773207391690887514398170162273079223634573521678118589039693109033666449053799946233317062321491987397272355105886568536337444963550046430637314686616422520515393346785125282819163920767250930080776972762529056085703309426046526077795608942759877017959984283748408285884425733823268420804647691377406941844330049393578330125646980941763795460925196793764839072807566933808781078756490937023781855741730305800567954178569069008579016939724816943333353449379021080005799892181561224001723606857709195185921756016704744866348909688626855350052310773232930171889378049711386781278592114072120745719479504967681408272046179376640466674153957045789859176901787964739408202362107231740047672967009246689899578336904203780517647784886511321928577496734268311760799929187983264858141792425278810321185150118123139142350109076631829472722611779277030569737931332325710414679501758870315753147052324542481671384655474444983121992996820420966855236219965942146175118503463454893690292129975232804287157306988230634264415969717154722977088105125819475055668568232760860680666061337835883632174237039959242966078981404130769405579024077423656061065153045326465400212746820709700458948817520656196547847108122327805595500373018463844092283898462294682498494597380530333533715769484765383713824399364504777648380169798010434323220597385740783042259564931334066704008973787136672622931820966896149010285999036145756953395655176476339442914804866813157594984408620341042740762698132470575550379902031483117241876783555973668588532915816585999252960283330572189055863383807313376848860038043348736552291596819640705210837211387074451891480833239698185633834609151836520736278438031652212139376265678103980852105080563473200465572037340274357900199234382846166658266490018316713870447328302714057358536778690728341538785778363022551665232789242183583748689422723515207077715896701292975406702098355167042423953838737945614475984225237619960469741421991616708569170299488134563414764811100746879447205315673391204646435797476163829845248028648964501143960363186113692963472376277900764180698134629803114855070476477844363235664506942943117859242578318214285241819908748439723876408895912563177484345926579373267427236022148766072116040370650943069923057467040390763897889555589323124390313732425749176621083750055930960562942339470956898660492524953047737640313661161665259334510255230856799382550681627374275392022853261008001949520358256865133464263405351602515908218470048410618334662448193192470629344038549727501196774889440555096361383232772887925277343454793107501047562456043228127407314601481670027381101630333619046487225570465606542198274409900041507016740455276568342271010295106478697635871649841074204479191365874994579292503072278514795560219166770254456997498374821562069686934863400680180195770608666392905879629584153154721799207518160658537582995635294685825922445530464869008434301826357919401012159479046794126048841670762301568563720418915991998276706835448972978727436662428017634460633335024232465665753941752521798311991859048142507132846558277360157802938358281432759065693515266991215751248201206270985353246846252722763338780308340683789891762368710245875431748382369480172860557787145035263384117698013301421380257585367191012746297713225199209561757311909810882922284293522391021889195863194932071628137521307583500318500320413431285310825617064315991795779419736728968340517848816634425485717269460733142197672880247381732263603913570728659781354569661256892023147348729721739783606710852453239622696995637585230333461478079238677182298081254682381435183453023128812534503055117304848559343524829438991449778064015784926923918317511872460706554706028490686328301580414005734835867038404815361262336901206333393093559400219557922891764588798999852618391603302761134694804989951078920544102563271647783770057044560016796780570906784573454104230279792220571945323756823663457341349960869364098284388107471584047284960580306758456960672587020928871512950092675061776268297486670294950941136007945915097010236619780763888176337008916672892721072067391483480777173595518995553116984232995212748073064156695487078473303356086515783289416381261601903341748697092283580947214549748555555082313174265679276859669856353750301636898449654600403257479713770622965182317000273639305432748668801899841966417949540742496683718854944019738916234153083442228103706399827944625489806137506105372954887343054458054548152607827961526546652272460361306202746680908415799555462228914645160883792337994928552716034045868015557706579423498513919937665757921147668407741627229500623488770796778233479824017332305873288996187844328114257135991908459270919532224950142913145839486758022091709911859640645995821323504377094129640468820486643205363460847821907154107850010859753403855677948443853583738273148290858250002576500493729634334458679991212978705762462158438061456507156828753052321243763468489856986423678258426925995600184579906423457625339884356430364034364006708509657544986551356717594630535307097535276224122426831210780090036560429956444176767953671017688390222067378122553072454253540924294798349022799264590703399711288362228308495807198154541477098989729896244633167351786277515582451924346544988453231929951190858882269336051307555446322574525376594697085063457425953082783257863708424637913982314919160148616588396217743723303141495938629470743924063276116109619313983874655071140330073151757092765447114720873455964086214515685591153402412131615022698707918411765809765965967315706645652096193769523524622310860110161655836661188161925133273736403933744015173008017709998085218046868645237185633767174141698469528069932951671353885495874665522099708111621951363614459737005411110219298829004922275549944292056820661242012130247886722356732760544854776880861113313046333099153686755568798415177921774831127584373292372645653279089511263773511018953848777191947914514686497054291314397270510166206752690725515427304592557772694203341771572112425898609702381391459987878262698848009447769533514672514349772295604141063668332306439583833713826774624588634797613856558324968370749077770217693972269958663661061268825208197079125017523958900025457674726192210586127351752504723070126535999671975612975035123173608179790913140718630377477077734630448773065113934080243897606841891885182169400886146115783241220872732576740554724770038330101315878132377909716907431600466409680720168188567440277238359726607092285857710801508794137943450684837058177455682199600921383517747784098187551765944840332645225933886734328467458958419748692845502427747019924533900913103704107554392180685148142877423269917290101669952375346822193322891875084151276398533644376561003630600390782147703729943706358768814187945430683304331380114312731132164261737883117032756805670743923838801193622173273023414453241787426464271288380974284126847000794986691039080443279932927433030602604560263081135849933565690555416163458070359692639486818836780112385392195676489884141824996736700732848011110288226740725832477898947672335292611782695126275058574974761674305844305444011248257726684422273334019415318292978552666734941988393165972815903604015198767267057056103981537184390481956973847822263211766779219441193714100600343712523467049104549194390890340952890852828356352971034908996464835233952911111483088441681995666416589332270604245286665502529187323449265288982684790580064624882574417395927509182520852044516708039549395631600773638685995817070692238066587004213917636963115435242793879907894132154883734622379030339148655254352706791015860694314461971157795860991795586178800847194322840149197862032999419972842863218652636767869789521540468826356976516577939666693562179302632047368935159299272049782669332124997926226628549611051002332559183688525616850125427770478832771140171340767707007374313638900887426608535510317956328963089997222554192191904544130744765585930723599817237818051161015587369829200536617268399813808522686334886377927344660271053723783797890053277229605600044842189937311167354448443954686667453357599891916288441014688044409765101329225521021486036221604496592224573332841812820331903056477863504413811258680130920947241268741995906900464880681521949431413373248410612303985321539359609722063317202244536122510707249712689192838078075770900866467213699154773943243934970306680550736765924252467148480235681167910837265938842969476111626321382136581724959974854319574699946615059049369388493866279821943323638090239198878038214204181258484969534969221068696268357755841366070637734082326785206034823870642017215263590854944997943723954115082982949112300087470558909368149668897546726345850903633074771580371815929341595523213669870582720495559763241754539475290016668085276997824587363556513901615032735571605801250199256885842311015617610723603279486370630013051992789960662264546937514193874548791614999214064207536546208207578113634632684087059416389738328023553459809077850247802965850780969714548799375096347349931492972123076967535175316493846549698095686049088884866638975885404187813373481187713165747301614354065853116197224655497828575258121869824405596791158207386712007814975688674923813861228150592365042512015708938159009620254908140115303992870092294176003245632836205690690447306839637367824048081438267970396163593110839433244125685080095105298150652132575097721778561957504389028818563611120460897825461125778612675674326017313450574656413875562958281670275719797504086628297721765492567223206868035988196202892556864231414212209711082774820203065319903822528057870225946036596916231531927545991451587375092453662800587758069804561925773857594751875079128233853307705699331517310655025504764103285254693272939079513623102135061217841640138596204052949542993661425856038927263127750410351301509278088823856048972381126988312478036866209329089657246762443275468575323933203100045604724478265318211146827644096095256875866104597753163719698424610598525861529099739786266542501499970858786326860775022016700509738358602723668350313573541248698931203120893134730998511490321825645369051058462342853632632297770294319643731333363842579987573347626838899120793960145313945107428780296938118248451058355785417211104141473355653212574899710590379666797912552382137056570344426753625917432094061141297383041509938087029736188230019253830175129906940328044030275172545076840514725549907715569403685758380311685447389491325582862988852950879115202512559174920305473252387518925029162399546031911130116265829624511827131494158589473998483621567302628734694892471647772179018425584617642095751649624332123116864137796550689531950721257342270165818295406470370783600065965152701098290832468636595824179645390884995096709985878810192838554940366653025853637339969545108171131887337775395553842300318620674030256492829865321466199713803555233823679568255730863952657360762847682292391432102012055096294806220021563499399212948123930819220101393165113607009968407254284612687675515048963803844400762023709894228203466957086913706155747424722807932609282522931393471158349665178595336376721793621102140012696093838143008871558897268676243918233684467779379234497044538866667040209828702936109417337165094329235532083907751870722347437055139414664671657417833443314107908626129228689486667464966500014981063526646414672784989230331861108476319003070440539710164742409787474678852291205651952575836095381184838617504231766362874676479583180885376389453433509572480180921920608652737286067835097503780002600613085301737130047045859931147180478215117659330678771044160375255218833583438565918255896881829369034380844161328573735036510247352123877543250122128035705248105447460834860802427899823589850806345319553958396752264314540921078046714932438736748156931687487114663518155663925307845362091046519399740793004982907142872402843619279801475251464783429870452838969507499349750254310962298848569483176145438865622995975249329921399674356313980247458717028191551011846266394718886597806995245240366289352398857129384492973435089593080435347911892447200148364078323763112851796216568218990606842032049247593256880576645463026139058491975581457128693328688732304685816476106360300324368094266425170048531214940352087268529348948841579323162879343188343787457727902574794216046459835446003815717348902409545043372036868662560299102326929586159983697613643885021570150960372614635538807395363734000275847250468350789848500829036510250771197838290106184817453865664470368458118221028046931041864144608646043286123883690584774165560929441552293703448031081885707816056986031987537664756504299512609112442918231483606955325436283336517992465653628013436448112200080417981874826693918322377253299257529509471754515246731283975681568561090963757070074371148830137755956782957079194540348749512187818631067287388952996431722347527968257803050889895580189914467553340355698905557609659013327343008557084256237628961815824916239405907688870881488425109595472198318691702403698485893245493801334092749193730032137178736258948576453092426723252850233291320265716576224408316871320075064256623947292974881674656606218350963144214592851478105597599556218685657000738757825032407415881871780944375944031625421268052714739607569746378503085068568411166809794715884557907482498157373992847122567035509824303040319756269481562384904265113921974706351455341708555842817119325862914903977762953458082510222072834804744498898276305455291390861745280640268460165747557286449081148224906697300966886558919364857716044151883676885580204738989339086416846895052729759452482833066599530425516759834655413087414714321359207117271859139289359822440135376876194686373719602054823390847575947000376071965270101049161752543464181226539367429173358915257737016454311540634958060053357821865929522538980363973959514910862325855269616071384785072056304192542640542656443376797883943437775149749880237059718387321935843958859136818145473409836838149139160310092526646605630299747629421134408731929172850286405335737875668899156737429282224381743364047113966382566275026707344087406307409776576771165461501315877293236171317398468376784165076674100817143970362592900371499045771822006401492973863309158418082918553992476537331782936269185656555278486737667179704708546552449820090058259597994476203580447461258230241722227494509157227996501351473971959191463712319940453609935375948459392434614047721327030629474117156288965437731325724585100076375675528616602699310057519335272600417891216851971176542663828511554880757865693003021854232081186112903839082540230845767983597397433166934804167011496465171025132348140324659186492397301667606499411760655556140468058941691092093143530472046241807392363883281545366714043861750314160381574208677344066034264184679764778412480493389981539850395785228570379010443147038411126456382086751400250788963000655218087452266083229984462762657704646377606897799993761486069061346069344137559400425433507879456384333996949839557994863968750754949552952686138160354564417180527209991613143089967429425790985701163870200990494615696243516403962318369549060182615486062087342323838769130113616843032354181313000410397828217607995012322597894103260189248317008339485417880059335666072634258961505752023977767731525433721084205647959702807285898037657856586290080632134080833083862892288325502614730458005584126154947415484016954675006188558528519818508405469361798853377902261336448264849852825634683890282895563871708236391694137873836416116993320814754664430306817394398410379820975338110337986539432804299559403483466836143378067362868097717998397185417901136788323699237295946796036134467577822721205608780411675069961572888739030144398988090559184089145575432775715735797902253803677165192194798597008938544625416884574528970354511473045607347695178046286547820508151129087676089040224936135072154387509212292900546460785589854341910364161850765402127782703709227060740984768744988015824932423336617084685567317339109608652743767570938934181550205554565176964048832329180814202577114438363686948587052732927202789176080263146181240419439361378599932106812901755426788397932364876845075469485122099318196312959487782973682363730988694296713393129614287018146045890995245049706515512820853439674616715107993892080795251578618130826550335653175921228304790645127140156147592762035551557378267281192836097685905646731544434800698058261917791242857298422885314772416115126515916017183342569751556282016422727068401833925184845171924208189489948400235980964112437043135777355555113387279316344659871752876597947801253691902217047491570926248202719451348574563046961177718478231951476097792973327776328023729100498222655532768542586584233811440189480980333873637217444956059601540246505953671181439741777277631672718754633523585271487738365227538897380262033188903871571349920090569945565696113653695689211642719279590867890718811003767271757935776425129039819817132187511141435393181868181476894842439935567311880748614214772765025930756059871024425896357001935468998932315833017602559905688086883628140335508064972514329561000237589535807335098491203041464597716987764114044628010353716583415875372545725981870312225261024918140870714773782626154901791182682333895944951294626312893010795503902427171565816385641576547402860847775427487574198561651901092641102355644812555614281976384774766493531861376071293571811304696409421022207584250832996470486569593320482566660102842559657826845123416297658695835430223967466701069400064778556974495553234190340980630528704284931532775582724752851562915763175270656227868658693826018737769225899942577566676511164662582648146403968586983951835817663516878298994614284472033678657714378283921256023081054922633654996697031256088001120590289391062949887349511366558267583840684819205701746155630224935768236412795922902422469589335893268550124503435157969552627714161886269521340290310492110232862409456631510057386316410200714589593296274887572950508327556426366007817637310124146506796686273921062358521175523825489673295615848763886902541589924616715369662483534778642515320773115261055669307357798708415821615663934065752878038130660530441399810409767639821216991685922646569909176845230141505635912803341982988882350925037140754277284519253362049464566624610606069779428894271877875095435096002916229071037401617267824636780379163666604531622670997059565518598358285350060520711386483798680515603575291164413842965194496128195881738335633311199324689270732142294718727860182672412515382811187904236952600677844468381431782163315879222048242217792596590506665674274524189639988038760353544631247226601544955925387517340354543779045765719304870633740990078446864720393291392222798821001195001516260667792212071291627856197456342582070108883030731128286495381440143295269274913403132353510754888046470301468216530808606256139727275745467136878028293722528347313278354869207256402660432545535921641577839782152881917207334483735449129207356977720560741647669921716341189374982380037220216106527945979243964552495808712959014688559566217963104518719008905903010066780495698406893206255850579350924280941101796145472137818078461315581199298597182819305522732573520235529042479067978826184648879291868781290286200091680813168663427860486284445979146122036599097566286273112162875532803046444276671993103383842386147722937664051864025554149779980157474123209195023183980260909292481356405034330739987806175597910273759102991105246133152398198695581611731241704669265668027754734474130515055426705612142399375460155857016214589205446939899338693244323056806769043532085948048722181580575506279890855220738398335909210544289593133710557098760986379262868887009710898398011077094995473468272363984639645490041218068939240327283744493859991474050378103450750991610319039688418905809919212484154914693451291414809395320156351647705110041940255263560461266507292842109670462220872340126697706978423435496121792914154164547562741857482367461614751714490580607777655293761928733294252239854494433521176250217331480685672719835382248615098874939930199323863456536744881490058636105425285969138970343222239131412465391931890973573661414882007454376547398036046893805197170216493812430063864483029170196768300586512823515153593944323606601134879858396079819020780628434141542162797586852581944760786994082779900446110017860799019711410503134623836432826121980075652077997866737204956317282755858895823218505499874598834091134780665166659001045774746955533062234336069606317779069407066476574400809154067179303696768930427321300394032720185413454983709600248117683760107659441249224066380100314756339585146988101324372276150805967408857233010969771094720564864281100646525008561830790020859630758366573958756151144510446243070267091824308471479464667388381282644580754030408428521239371726625938174750377435841621227506662623212427236050979064127047542883892123152374839601453206984224356528590679340882798004961134852031209795720172318985681855019957594201975713881072989291277549143347350077717616591560695174766562078515086838731088723782262838084144498210766815410859253435434632931381043134550266521994898983014725217540433173375421109096175990935450695888028555343468110205355006403903156076973087858147590224264747194635726789913094720046166340370060117303894214392109536036124214242233766310386602966421301938584672579316777027753726499088341748373607820154042135863770207185754873536480476357128727437904396988504411137955961477428265049235375510895957937296922629598814726764353035012562968498482043512039800868863122788451712283021023215346434964284585280050780600541688013858478521585530219302630530877502792510279783185689351123905767575577732734101908106682598278404083762153068535725028491294293054957347538364259202155427894946132945615979404388788659117578448388556426081831913145549836668849898000627618891880163509660405998465347894469187962830037519164494411927874910981484349014151765446997336124192878341409185691653761078824312346391200311839164716734122149373401705613258410968475806252653195730209921716379352570261421911528047898452764877853974636311814713987822620497105855309101503957660098520800769895238656178431441861467389293881999477837455874708117519346507192687523015084004264470676382709805238662535499624529671543498333269845638192351813171224423203481291972121923002167846256905311389978608468588463070052083959821939491208495118783093413525236347964954135140989258859777030332130772680225695484596511201739368096005458578919008629488893249696423112811714404199336308831301740802155585242488448050033012435729612719609346822473339145149877873966417288797046612430905777966743059606721711496160666045873622138287538348051179132214109222725290576428490302282185833416606813568284212548495386024586429951890456763035418686762464589652864960304516246324259544396694005162110912761242466787531390962099693934212850517899565863379867744331741142689803956688034660436921172494725020596384092710521674519163972042548925532629736900908929700009111850556803610283395611211065313302987768216381296148345882163443828225522229819330906261567632559433908389727837364605199201363519244611871771860587244646021316535582774741749592919949187938065778137271220349719281882069873637204081150978595369180917886130697148105588731233104975090874482110615981601922478749438611565100675470108338777206458910312285915042073585031028524309513536062010019133335210384873539202007059657410100939741427908653914198670098718132609650786662187888714669394803316287345030787643188164594991120110611696461212034543482561491390796094829570186978471799450453245386374423244822708586512530044749747336162164996921141502657224849548970921525556182273233208408860938236805161894815305359695512492043525464520102334582670674019382269710035984600542457363678154234899254021019207550615786638869658071503065361389241185965205542383118169057166114197138161155277786221387548154931604249609229274484266820160309236380877628599455545444741811429575252132164046178945599719800713368907830151281593896600449659425491935771678779645061861877234204883497961080362130147163573194616253062717758465252437038531267724627600898711737465340982161857064279902136044833644546443289542241198727141333290561329925672624444986838426536539322378404516514339730732093128393582154675473995912127281659955348694500936187328003865411484579671240957649450169346052483519897303780974059253774298490312561200783652837111052489919790589524865972683239909075047206664380884783860271121631515579206001954484635817792914083917849230755096077628352973806378194289337745525649404585284402521268555224098841739638151352416903756548174540672325625794533393021923581470367993989190193465163715800698602843962405309777836356603333210284031165019520748830642141922044955819048073922576187579051065966194882388467165774352939780006140776199764055740475597493261722527646485367619004066093894492617432631292577833665904909354214655014245226755840419738079388685947488238996793063219241595038378177550624078683418375112068982965974939260906322012909396363788626899771269459857287109503760071393926360255348716443769084968955231604427420885344349575979825609438982207955808762441049683130103412025529611996202876348735294110742607506264707060070840448834230061473140763511742055921352062657019253838118281850473948909291533346874678462052821444455985512249726786296572255463253352771508711012232318122838317036327092534756648477074944542230901909650903448051867647028502074582632074317065804791009753655627784005031865246677204590525371144862447399544740429870210600561304444206103080070513017852131986848673656525718103501074731057672037972335186384303078508055619255172194227502460725511544757854216583930636047420377027127144274131789522301435096884177606170544608770629571304989874343660164423665622094587076838209343307889652508626170853730242538072203733639516318099705509031938580821309171281743999769664669224675175301956302755503162741343450371435236296851420832872835115905042868214547223408378527662422098809012195520445313029186542384314650400936551870209586666684237755355966742037714875592549620499084293208169745365709326325476598594600008843390997250873694356298145597116681346758689107144773807839247306860077257869556581236765558238894047957957336517647131240429868813902046195382436952411383366851705218613845314959460874962519359274298923632567251275993330127408878631758081779193826871035016793811111988166368413513281593178103522805645295837567926011126211199461225266655297808873452300931836122024941031191345256540298967339973975323002828694961720526353412702504826838586405225385381326552278315048182678858331451299767733596264103596461299742351301542894752804881867087475714644893894477853245278060626337394508212266632431012665006029174791418113432880456147971422258306088013974179759521657508029877174335103125559341416963613268899232101286308987427619024374688970796258792322166546159498659538475858461625527622026469605672907325223766570117315432415986702986594195851421520328638591422570335240643071626145958096346374955006892571862970892190509668140444584573859208065679834491814143412577412714125784569996129019057181562767855342397588202743264124323117128699359321719225648730096626378873816761708666209738631521477158549132928240468850755844109702504858504012520603781873885425900648716355053903701207898088549451983840609770927254919280169735344861362892841774730965622889131530408346687478141295586810949676921557266479442857398735744360343758684732159341711280533084821342552624627212808123005919003307796510189316814088845551353413059479285607509618932356789768783916644302733663006964447280634726653893815007994861902194646608236770196604033273634601052335671916624594432648225499451438214686685579487943415906602826479217317543985922661976573386256551673780246244432384552174324842295435036213847874076164647086228297386339542746709330272821004176283919097565381281874625327597429015202412201277047259335526354504528316421298422967790783028379871906196808285549693668484059916657329410253238997381917364020998502156276616203287705726676122143251749976611033223854344264922576229961922082693654752912826893489060427701599283040174794723815358732566934458835365215963783037797069008943685653746901097273713996419503355574912047906466072295035144222631613739144237598534458881647050924831998805945479310627758515898818915754636975559508518455522759871871383108149599070312791166793864289335849979996567257752638992054048534559372677209627752033364977714349981688630011123097177516614756267117025161571314729536250416060136625834486678202962444646544876780124799382341360602643450653206294698722234145863013233402155451995448337892357840293718463198789023126317106262630917023867952448462613267936458790922877500257994895406590340136360617492465488976166251294685266154032079914452016653982524085563285968896868067069664973639605254742510649127803340779463420066492401397486275464662401823546512408356731879417427966651593416498374251105641100874656200277551213577928611400533200212503509244194612236603638771280843604131328454343858972808312545325198032181065489214983371496368471942453309531073755301914348315610137971409269656464060913678472965516771803333285133228727518038828665230908405178724036513281472657824904347723316720775742713574086676519969933695781920863574839771543922349422876938530938809914497776032954786017673662772865433585630628081582122437151242913736727327296980241216578877636723637728278868766066315535550057251566588995449996699209520580469029705154352407315118559027754808421973507805492225966462365842265187944449134016617840931791568710330221877499705226055140020398434642125195709845054759968886158985501391425574134420534361385989395595745401061090792226155295917415328774333956423112550481770816597542468627926940101274916109950742618398602894634348330422181727063882229749317475408987246626004314676232295119561635058412390318752697989241949491917918724202703115315845346271718587425930365955944289149643033087039778514090188138505615043914593137698482572731999631210742488596276810072812785405321205074694220699614576146920827012633791372003596913642974517320579635903722048075772087338906175644157171488726330107406988852059653683463904246365310612606483035131055128116632009375845392456910357836474673859142678669481469294305710000352853496030130173640157331507979655455573531365267183403663532021850361343182385026905421080882261606693499912579041891018349221346367177646396379204641551333465217112114091169803497055790690772371348605596693162643671175831034096132864061511491633772713269242011844176014773135834163347938005900183348608730722597689053352639793355213597717919132008281111081355576960906648721790612691792850197562673840502567864708662786278891196384914833836318823033069462512699541743892569757653955605992538659933814321343911579304338915556797652884121739986161896458144374246871467974991130042806406244669377027923517470246454444026393577618252814296126042051066644323777092578846464840038879381715239496948101561301830461822724256588996161728939405423203136930711629045803822671074556941134080629735370837377960019153560252994164333093954562386387090360713733004475730389312649589149689678441583688603089608264272897275999278033672571572319065105627274483105980725414258359217167306753593977009359863705563634502030708846353600190349473394023944990979861419806035153815153211455740259056670800085983790794851890102482909089938578325420538521387735403320336717871891264770814291083197340917564689875838345423669023322449302531364873051403364253780136862170216583695586131506159730588043898429814675420716697233371895291131182977835116824478953744573006910160153783377003406268692698272159996601004848359949443924978770995451050662399014843504889576563553301066736728717340639896905186269742161381224494693483217551401428040343530045656340110503935713093043551030453298237397488602953802864650103488205727057939923106535924622428415127860611589963572593958199989523207748332302717900483794549260558282038070067817531664736545563597991075058673241516552943325090959550779051810732936572403588729036472250959998973755326717117499292309832438372723666805414531719242616196560324931775457552674984248621529096611918148854092441625219853686218454259667076470081603357846607784787911398253667150983475545865210583533509886392673114857452584016084271271087821089204106183960897464074388129420008407033731768514668964461947302080712165770604042200597114383417200442180545159915187929249933812083948768337193450762896036805344293857542000069382823024369239357367383928426145626530642947356152215058488547374808587502062152701587461710308896769709276116073433445952767383550589655693650124394033460750177968421425688664784352108540145047378771584096477477093315830429251985611526772813249754792840733085034657860181875344703467900509434796493490758598276107780594741802873338527416342930210209890078547859626486003347886309572318860836349573927627519032365447973972553319727558024854122878952093963448209981300268835621842119652325682034694436958860249135456827051638970284357029051616622088541085761112641634635052582905299682682649876381962914586425659612607804054635235782343479454559110884191711881666420300880669574826657257287417777285466152161008370405224899270680559789376956523600502763694941704336977544215059738167090772318402953338853132747368906149505957509504000326775264991165500264683467243407757088856427039071335761037415863710951299577255093560093572182838609745298824546768203633820783245830315231809422734609739783273620210239634110793898704328884757641639621072419534528623444178432959853344630977244465088403804876595901439725382545257207323821702120644851363518291393805912884288445287167034330251470423222949727021964393114637117862432120348972917478912175919153039355434764866971234077406361973244157476690239738187833390759072749727857049981052148681553536747529859487925534268741955505737421148935903189777746406481209026466067647378153459657554466216256807101829870510899988162534396270828945581235894346933505052776774491915935064292980030422105320916654769009335996099536177278530332625424466365159624953496051111259826260173137508714163067182306611784336873348465123720110661053399477096647343186688098964829370997404533939859971278166664681216132777357455876576629004835313401820591971879481957466517970234545834897033747408918170266203218207873372740415531854748573035567277485061468650879465226407184882640382871957987088104722229474019670456561203408533746992172467384707780456977188633177336769014917503071534132843003751805773534952185415014690078851228784743142301966008515426383273202919796590614142903631040154346704456607371036410398062428746051355673188971842334743075374242689002363328562559687178230577714726812483804887950004590722991999815098982558456998377145039342064673936548356813864593272762399265406067800252815330934454327981644703880770807225029008682535216113249967996834804375016166352202936328499451242060496252320351810789476555185631488053208814454000282695437199884661263673259871016335649294892607124815709317863247519176317447972910602546235375323357104583255420010961790131297091631257474609519687782000251553202276402104796905521169043876290689839441713973480133804762180025763549256035992108291221191032778164514060094998407745904786432815960054207521122548813041309542425139735367507396339329128136710446601849208488533023601137047149248210951330212848219331018201479847881862410474436010622351370023445959567146913256978079538409561382593218861504894167202877591324740174455233735544752652996862817340452512390035657190910671306877592409972351664489394598765326192281215188709821167527760349042856923704761324466306574446803809829560309553656472303990903706004513217504407357243835578721005214569102337761291885605925317006810328635690068920560726610009371934136795434107368638851677957856711717085183445325671599173872282740961970648301198537551282119500207284910431415199943417779226209222213924340084083083773371053743063158571200765280685419454267907082145435536269440326266711515304773928736783458895216555001862432956350942067616030149961807378679230943307400441761770660253642752461401292329872030846569278623939232505985325573866801172843662003494433586709604675060097323223586175543954899306575403142659845889433393667413975815339093435144842800691925705890093362731149257743166671163346179032084653405325879449400080419473498845265504510063485647830620565778644210171932890292101346839276348453613192489259390338709490443882978062992226570092647938300081221354532488516698997622727882678566251383725835065981027084324147637985866990064885150171238945840459873851429371390252133076491290495347046789210184545705832761814674037829781305582384951093516067710357770702856099042110380418535677001228208985678377197314594420680125662036283865086794286839473759159028207177044101158460993441325804799645980237355298582651925389734567238585033033600233775393654097977074720726530138771356379569544822320165248455634757060932206133827134355177845709744647813317815842045502020781856497111321525658462482455617501026635916113855041799351928425352921778020751878214897206201586934432857130875234246409438783541997980845260099673357912096042349059591707725717531186058943152467520268466936462171100118774199415948829384310573175954683931859200456847956615886914628706250793595332666951367754614639013533426741306403735705510442436412713196340716860859708189470322516376512666460817422195721986804340203340084597403376579104565887707387246815239058464010117469401267828422534620746317563005221893492394051991358378506650018111608917301629287074197162370599907832277447466321588021576825317338184171158971473482979545347834073207754268686855505158249145929851300058025730444674742796066279403246621417504495798453380042042725047631432342418327786151716570662353021912867434526739522625985066812497814833777636586360609432358691388699821678395532872905766792592158068016790172381256296021612493950625191878100656148230079601449883005958027956737328951481634381338527342405936611583073037748969584736181175926457782895304661936225728662878138841303449420168260246811893533309898584424363371272891108422086566855640261504300680474890142196605220958739184862753147691544481382917727234987209826016286277402380225561986633412829959158648358276313736098447774928670215272407681071519963603592284392695013776115533920687744467430171844275405689536572582722731223497862509544399351871533529515744039182483394871873221182595261305201124272416687968816356375480714147512337720591671947875511906686821118794575233829587883258334757402848611982017005420092763055068406834558059734386035444503326232737668662218801786423531160124088491287023794076633112357556428723808532834904107118778557581172957338032842769062020888940348569881955177328626678347284252234481837275049384536132512096058971298956739879273552795794208089151807734078786186380841895163123409890307984495108949363825172547227273231555183953708024898208820726865380460488719936907190631355018864233946296001152629728888470119066331492351818981569576047197139608743887048715498033952051067724026374400954628584793044956163697763013718417814940337017311449182848566135181792985968237692827931598798513268897625008251145018593505167529571841717791847830345492199988815169589599868924945533331776087635779436828457602648803118007469220982183075010582103149379484377077761562190305329329466100036672572986623433187059354857428115718359634704866653467278458710090203430901587277022171270870544640911266413917463774198518092712318847915437600201466492963516435426584906073611087041506651619291064114085241980736753684493174502628088280690121397719070962185367535331663180982443619003328557311397327698948694990633349761406683750848406881756996602091200697316677713607436134602937632569351318716950185785916742634820725774979742897019178577909716677175954160527507185676108794960807356196467995534604114454565141670779036795257453618811101142458008226417628002149055286266754521757236542334202365549907342296298886618547279768394497868399465748110707644243948446498351145173004422843388313594909591823450855733268740949082715098897363053740264755251092792591549848532310026561318507748082697399801285764429611822644779969503279495841350610242799636554530692596964401412373598144623566661579521401889024470462248280293283004688665213564784153491248704902611577449158964551663181207642718879720943783118147553872863054883808137500770740092380818209875500381044506958546379123856501479502272590933418792552573000977058033613112037676968271876977507108221577602954078669265711147426798980447237477547839855234602757614668179930897727667080708699580919964596154143617537409650260339679443444089611244335031326460851373320672696638629336540509748436924000782659743444639927967142516615359504873064105424855659552859550919085584059775640984974451662547472292157038963093972170343497451274636901991711527290723725765404245359451439349440293665336646452650171989768447647008985739325937768175036772090380781570568538465981120181618255749044803205775102638215047409714762996833481347340841517275336283283304067792155418500039742726944424808780915978622378152136084602696919950881507195209130384505812473963394449715346043465943193147702103057982058080185522844992574880717640325544983251320196862583955966866044028981406234594913965087545687272293498213111928977434132240338024425242865754408862153916696590840310605285091595529713650700888856342167297492314516474014504527313534565473986807739952156561877623276767296651067037373114282720897278392088528016339131842661055199106702841026450011659207764191505111863593831498042631857084539608678220334285792780898884672316708646855192109144342656015318953618130985870223724242586779201485157106428756435921226093172588387582306420882905040662152760311007388321089905174230405606196511963108118400992743935226456297918716581161036791598551358687904112686689889244847081642212840894633958056493508974135995695899452181513259616738867811165103151656869447211910846556987908623733655432017056520431038279701115219239589199657116481850318750497022437791282570134107442483046788963028887632530664680920661547657152397376510838733505710303498851466620751271110945648840377738461772719208248033714511421602868330423913276589061532906107850786376499458738204283466347632217484573236553162189063613432637157160478905784701803348470813361756833962729665537892309148881032880995988161376596958139681164219058395076281279641601955710334875600874786463388121505991140330334752225322587616864525487438766695679094248039950420895670562905234576771439852965303066194627201110589072940049874517600363226509080782441645387137631044775002658817754198916948806471606604760729851051844103020160132177857471132804952400287307568783504867966040558763841324405601970457683794028978078984233767407490243485451694296725613645603477029937065921515823279377174413552952905733559997532593107877114989097773328337780817463456599030239514402545003505919452572316034930537042141083063127821955641906754727335161190293883138281850709019271899558532930135237486425736380259907118148826500429170132955758414276900793633543082876351408910957603420028876545342458901834406694915126380041729752672533069962636857572857978172751558838950265881742294228226162102335642243077436712773457971825830799644118475337449841459693506606246360667542349859883491458090907722147883418608479955941437713156018660323479312385010047068271857547597558062610119903300590567652538483980604015516797327981186209137916265402537718632022533589500505524084979987149052217884049313827439721194852999999235917085327622389761699864918380668105434996999780075431362323078765911121570902965916345664872046883786977681044970109352750782891035752826005431966888004858361492228645574598046382456150631448042474381093877844299085758046296293862924619939376745061089194686816326448926776128269670882929452964762133917320168395569630407424283115094214030530419889469066015120335841181496754483686555188765090604531046295198239428742486538614329100249713180242897152870952115624554640679126748932509610699932864316093776106503988385653658364432584668030273320052481037219131745503996730384937205188638198488423580163366799042710520551282652683576186733029719732050334581486734190891303077946498396840461117588157141376079008788121413182201322741265519586662661420268064367322872212582556400735290777071710996183995517952738094924588044791797236288463768585603116632814357324191729538732793631495018107045724178059360668672572065204982062271858014362633710769254065473965737476452567954430252990302101088264258949338146536570786402671377226353135996664739740701304236139841065579766931882423315125228780099678484853711084087598571642574759366210030326809686576760688022545514111424504563721721250747673126701296067775854649363648972277367203131059938724088734525490915039202175858692006096552573394477513604327438870274006168409576371650514556016583821591929676507870546316284098090358142537075305878468633503014655627744770398628788476856821639380779746890678960350465221055821192574419449076550321749891161118249282883045382916242854772454107814741594221791127170578249921464864891380267309124953233249549202285542662574479840700484686919598119962970894997615386771228079219996711796488180853142689608809635653359904137465310897595402405689934597982737562411436166209861276846162237957086027834128031644097716566296798113204183356953643871260664737588722641077948832883838016509189798885025909481276888863593590010424319737963081232208966764998853868467394758933596561069160571898345963063838621712705515809672484650214530277578848046018095739972869718960567048307007756275832017647994022954575581454532136191988921630718519096087895656632811965461669175261946145636377004465305533581419014019254541371576459322671605364385855714838039216987369667706188174365541778549081046561741045877196711880308973486066692687013398401398825854161027065540817245649745307977227320099751927447326649421588360784208796050804040284824744301266669167494504133597274282133114278698796417350128496407879398820137368132496230733982964311872484811555017933228230319563429215733540978624213738871355211008249455090278415335899205526790469426196653295962987653707816675495384205249759780853996493745786622366823196538645815496319643112464521414305949327580954488657910976414885691378429231473276412854144775561112980319628891494540037522546102271974540858038503117060955671616796802042451424448960386540191665231928565161285211274365315441921105227196432273081827489945382888300040983238497656345569755907549319762660011323071080697277172435414961910121320525441839825898831585478856942366491452027541387122011186543870349788859096192912655103654207928162641332906502661255924059472994132580510586623394306212593848324441007810397430015935148901095291715036714832252706609634960772039169570855111305499847716848100427706834648211485093239005316254841052936027189406771895802602951339859647776524528830645506808420068612986197930374726613239266911097470828485781427327561544818370334528940063375411898304268359016515016074305359397839139135092710768289851487177896861482448231499736385599519834812992932859331496358846442018627248815029569097343765537398276279211147319253803782782011511625823619492153564955563010732084110459553894089910139897071909822803010251869025275896281524670079695139360915525202123333646169966366084014729233186404251231889400759508758907176635963641738103691170123074211216739425646283024345259397271901516665453562355510315193696537800183800641492826640954674169626290478490752665900426092391596093866630775065861442280182989214697162413542893604658268791346353705530144024403680822807031344786817807964080641197953438389623200080048980715661772595301582844350703964660395486319156863368551619122538289071655371161309631687687384105121555760741707462039789225095241487157287618066705112475238401427856580606357404333942732798824943072797368139084338919719139318445494294710017388241114736650104492537947132658208461121126709917757357395385410879614978726092930029911058340736782637571969396282247492123476453989989223321196650350358908613774067795729700269599860226299741650749666880955541392924585611292747821741681967703684535791309346336245747287750945512857472094310525240604410722098916592136018790894201661918324748793701373555165590528875536516050063909131850565078971577548434642296430118612979320693267958243815016018876029683662739184109090115377460371654439702782247733715262284840099391056703967146250856576445396522395189829655343268739703314032935911992963474959407917880282199858704045723838351706359072015520583129581463956491645709957945480841076766929218847249406504998198325620270632596311110379402364316943961054612716560140633348765608717022181170796719691045006767528940500893929200684735401062039016831357984299050345877442996881742377320803085247652419829202782470478167351610843282973936996636826295776258683427955473103132977660035666767057291080147509220146578349425915376134962381470710418666594392784604232300381526878925153242184725477785600874108857545079261288529647077509275829685575915716954706361052072818741883616557979388723501625505512644769195942155307905790905806196805406765067626352682935054021496113525686879394584709358544695439137571093910664972626353556292622951436863353161049921861414844916220537880905481203024273813060746035659041710644051130215364717341799956842347635077609997236386456129312061151130925426544453368936627111236410846665508645219860752748175084300403884356995756122420773093211972123431547468542073330522206650947210494383998247750237694977211295252261765934566476704050287625038258334929641070798988569816875454174962812678085833302746052787030888117684180088610929742449683653106047089696423216696726700699652650699436350550596644978314720764961101516363816228836046522361934227441628760382387184093410367044930050190910073176079389357731400708291563348132052608938045670648681413027718979449147800836650918072835920773984731078142189778781727886763293670244063892584766872180226439937842535425373283380806755013595896040510994372466388755828948273025429289310538671925098055707007475953587923668306738370836894330148760418508704954818174902823341794734584493779911800713793348163265230538144932457839435154044239880396636140952789404192269643276254919909926686927343176716236342737654930293682474389252950487596972590715922666690243605018929549052033808472973876678634986754223740833867170956778540774066238519050948151239069666726405890648550456113877103692910074344935275258199545558787201635773922852120748197236954539408333100516740285274790242256324452146537108578481775497298917515117013718087684432215020343626926245273104582983699333966468255163026816251887975912707661835704137092278100936454031836854229565798564010195500587785037548827540243560283112088471650383028409985936385107675413222922940724270787979554572154754460324392984038920435444963788462304605313122918882136617868349285470488685927651018419277559706479987276992395761742296306298205687355836927169780360622665691408623115615381418670607903643070281940563199894151567445699689140985858572380023546957195694271522012478788088444352170847827852672674009913619978582228965663744624892247793611470943464825289549794321142563370925761472923314239694682538718121216044224486603732783148949839182236537696506546239695139575980153053567262720892866508898084458439907044701889404429736319983720392657273725091371173952479031997665915436315180790289392573751147952116145759123451859166907100344974161858115730458515650109110967355551404294226632152245990913738717472604308476742683974017333521461531479839138437571094608854528427629095759495959984035240304530543367377727338036286597071381199916486148066583466077648842936769591441522535919356122920476807514019788957312026605438785067955868934849027276452047926801863257842458572728110511745048264297144412808260621339536489025851064354654336739268219054993556502476486193716957078899390546565166485221441663519668416486203925670755412521259919178431090584359143272294399239358788746019044243421990244596095089384758435336994279940227057582795852338530378062574552527083838553268642880581069133451644198321977581749273734155489027883988080112988564679552105081345011171498285690221511295685018068549589181424223516900909862461501193409447164237678377755245278960912629650367253947472572563316676065518916794279095798423827997325309383156397721096925403932438746684752675307257199445681348642027051479544342050684639649498453985373218791846439411589088199401887417662213810737634063499267286913579279922119791918815374867811702332008027326930285976003455087543997798105874315580639772061579610939270903787941536039755764017446239035525954445993857832407845568355026280718049001473800172814267320211805158335122833784642247929233456670627441710123948646498008528518678415716635628389269515250629248676642230126952078220847061692489051877665049375880523216145903476282062758535380127782175429121070618611667689162919805348296387077717108492402487747814332084241861329766694306712812838327288979774549884067296436241366646628701699067898646076968932918736283105086930093908081759218847314481791079162506904609061508242895848734760162622160579073604755435870660337115657335895765525483965099123154382899083761986390803126855706715500216743732411625458116310061340494353007653097212672966589948076982798900022864854884098297357655635088087616659441031959960357123359657561680296950626952123446216052755957324221760245378803781920363497986510842970074991110519363282212718461225139281958480782354397169493870192734125565098422789892698351399851760845517627902138035483596615688786272955444531911209569492465104525128377659337642751470371511193026991124128094508385572219716682609204611739057164919484027597078943193433343557624520882141127385064629981845720127211284511551217874347032812218676824442472124953264327145528637978101144574600436604733051670703059110785047843027581081416761048335596740010415227961355654065201317954131127790139687375647605852184619310437771238686969999692572025991266712974046560017713650430358748070899550014850459917234527840101427203453282911678282653251421249144401431423537960943412872611348668142408265829044348233596404971652714290872949133277451806025644628238573815431434547601214420753859419160082146783326341196055501843474253095097233570669512496357054060864568477474924336595599926908883788555840604083795134846833184807418973579878084543238826742562471470718704149303465954059528972386166688018924875976559242190109771884019155380913663281738011269505778607724021471943473820225583236795030901790934012522332244173715457005141797914666316746949586492074442778350311948815119700326678121256688023396565225137026733854052960746477752574353338075816768014051001394063942049532975467991897325466180246896621615264798613058166758306387665288497524122163448976193129075444303810982393187346334764860081596333492063454267040086495736474815489123413604015926315307390874574602261099457824665067303284552753682168485049380346488572566378851219251046463525525946010321008167628776130119168352046009615772070279074439516155261117627750385423531407859823148359417851968788383578791739931417474358071794024240668895782959935900407537106213226643574317872518705939340388652152655604217176121170181964599016446529337964586602869293550062757503702295724686383951492450673823792468173370062771030570224773500096995168260806569326717253525629966986089300312697606202380269527674976334822930224087512442085018919977139946916150586687886783079449739635860667467029110663505639840285325950245434504024117907179576848733731610597378199103849675259581703096437366375833973922022271035301512057441551896943819298975102131189705270359751276279270696923703427221280669991891259451894958030123394127882937756534123626579797208126849748063612079169153448051867382900358483414945677928050287897263765909430539972993765459383295738702699270757706718925968042813678136241450029692635320417210634556537154925661759365658940267890317703950570492819239881982249645134849631355508111775791924576935564176266120193098374045538760316366164688479828603475664356314246268281879374382759620855967248725730052081188878306109202166667996813080094459741845445914002465931505675334330080198763893448689344345745767924194152568833908590217316411472035886130438754057884012116628345608710576588872429182388462648344571498675344862364694738382548704001065371151621806546699013686533105186638914327043538534864977234261249342248327860063200530357517097537953729459729398887829787173595054238551219797547971175941873299343016827850237675784752411051799285257473587554759771653337247642236803736472689556666249319666822535191331944800524704532337070082706109098381941957931872653576439853648945103050587234508434488600971119405033609179285077134549825985011232015743010495834520596151297993621079138420621250472204957810873845040863837735618313915670250948954257726072815846585917183284585541181466832931175413743828611537017904017521538788420274148212844383514207330711521750540460912500392770736716978865566899386057757420445190254218260997425453260192129083701551326628734009588349498400941175389341442768176487940539267036650689224422739460765931685372683936406002913637000716024050234576205731331954548834130579418629229972801854045967727782715057360705434974654409268482583311300869005347168790277729232382795979045361334362796553502694639486912619519582995911474966962672009010652163314958718166724109889367058570835825647909007093485097559723940686556148269056

def countValue (n : Nat) : Nat := (countData >>> (24*n)) % (1 <<< 24)

/-- Extract consecutive entries directly from the packed count table. -/
def values (start : ℕ) : ℕ → List ℕ
  | 0 => []
  | len + 1 => countValue start :: values (start + 1) len

theorem values_length (start len : ℕ) : (values start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => simp only [values, List.length_cons, ih]

theorem values_getD (start len i : ℕ) (hi : i < len) :
    (values start len).getD i 0 = countValue (start + i) := by
  induction len generalizing start i with
  | zero => omega
  | succ len ih =>
    cases i with
    | zero => simp only [values, List.getD_cons_zero, Nat.add_zero]
    | succ i =>
      rw [values, List.getD_cons_succ, ih (start + 1) i (by omega)]
      congr 1
      omega

/-- Counts below this endpoint are counts of primes at most the square. -/
def f (n : ℕ) : ℕ := n * n + 1

def Prefix (k : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ k → Nat.count Nat.Prime (f n) = countValue n

def checkWindow (j len : ℕ) : Bool :=
  chk f (sieveW (f j) (f (j + len) - f j) (windowPrimes (f (j + len))))
    (f j) (f (j + len) - f j) j (countValue j) (values (j + 1) len)

theorem extendPrefix (j len : ℕ) (hp : Prefix j)
    (hmax : f (j + len) ≤ NMax) (hc : checkWindow j len = true) :
    Prefix (j + len) := by
  have hle : f j ≤ f (j + len) := by
    dsimp only [f]
    nlinarith
  have hend : f j + (f (j + len) - f j) = f (j + len) :=
    Nat.add_sub_of_le hle
  have hB : ∀ i < f (j + len) - f j,
      (sieveW (f j) (f (j + len) - f j) (windowPrimes (f (j + len)))).testBit i = true ↔
        (f j + i).Prime := by
    simpa only [hend] using testBit_sieveW_windowPrimes
      (lo := f j) (S := f (j + len) - f j) (by omega)
  have hg := chk_sound f
    (sieveW (f j) (f (j + len) - f j) (windowPrimes (f (j + len))))
    (f j) (f (j + len) - f j) hB (values (j + 1) len)
    j (countValue j) hc (hp j le_rfl)
  intro n hn
  by_cases hnj : n ≤ j
  · exact hp n hnj
  · have hi : n - (j + 1) < len := by omega
    have hindex : j + 1 + (n - (j + 1)) = n := by omega
    have ht := hg (n - (j + 1)) (by simpa only [values_length] using hi)
    rw [values_getD _ _ _ hi, hindex] at ht
    exact ht

theorem basePrefix0 (hzero : countValue 0 = 0) : Prefix 0 := by
  intro n hn
  have hn0 : n = 0 := by omega
  subst n
  rw [hzero]
  decide

theorem primeCounting_sq_of_prefix (hp : Prefix 15648) (n : ℕ) (hn : n ≤ 15648) :
    (n ^ 2).primeCounting = countValue n := by
  simpa only [Nat.primeCounting, Nat.primeCounting', f, pow_two] using hp n hn

theorem prefixStart : Prefix 0 := basePrefix0 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_000_lifted : PLift (checkWindow 0 724 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_000 : checkWindow 0 724 = true := windowCheck_000_lifted.down

theorem prefix_000 : Prefix 724 :=
  extendPrefix 0 724 prefixStart (by decide) windowCheck_000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_001_lifted : PLift (checkWindow 724 299 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_001 : checkWindow 724 299 = true := windowCheck_001_lifted.down

theorem prefix_001 : Prefix 1023 :=
  extendPrefix 724 299 prefix_000 (by decide) windowCheck_001

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_002_lifted : PLift (checkWindow 1023 230 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_002 : checkWindow 1023 230 = true := windowCheck_002_lifted.down

theorem prefix_002 : Prefix 1253 :=
  extendPrefix 1023 230 prefix_001 (by decide) windowCheck_002

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_003_lifted : PLift (checkWindow 1253 194 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_003 : checkWindow 1253 194 = true := windowCheck_003_lifted.down

theorem prefix_003 : Prefix 1447 :=
  extendPrefix 1253 194 prefix_002 (by decide) windowCheck_003

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_004_lifted : PLift (checkWindow 1447 171 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_004 : checkWindow 1447 171 = true := windowCheck_004_lifted.down

theorem prefix_004 : Prefix 1618 :=
  extendPrefix 1447 171 prefix_003 (by decide) windowCheck_004

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_005_lifted : PLift (checkWindow 1618 154 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_005 : checkWindow 1618 154 = true := windowCheck_005_lifted.down

theorem prefix_005 : Prefix 1772 :=
  extendPrefix 1618 154 prefix_004 (by decide) windowCheck_005

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_006_lifted : PLift (checkWindow 1772 142 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_006 : checkWindow 1772 142 = true := windowCheck_006_lifted.down

theorem prefix_006 : Prefix 1914 :=
  extendPrefix 1772 142 prefix_005 (by decide) windowCheck_006

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_007_lifted : PLift (checkWindow 1914 132 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_007 : checkWindow 1914 132 = true := windowCheck_007_lifted.down

theorem prefix_007 : Prefix 2046 :=
  extendPrefix 1914 132 prefix_006 (by decide) windowCheck_007

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_008_lifted : PLift (checkWindow 2046 124 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_008 : checkWindow 2046 124 = true := windowCheck_008_lifted.down

theorem prefix_008 : Prefix 2170 :=
  extendPrefix 2046 124 prefix_007 (by decide) windowCheck_008

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_009_lifted : PLift (checkWindow 2170 117 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_009 : checkWindow 2170 117 = true := windowCheck_009_lifted.down

theorem prefix_009 : Prefix 2287 :=
  extendPrefix 2170 117 prefix_008 (by decide) windowCheck_009

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_010_lifted : PLift (checkWindow 2287 111 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_010 : checkWindow 2287 111 = true := windowCheck_010_lifted.down

theorem prefix_010 : Prefix 2398 :=
  extendPrefix 2287 111 prefix_009 (by decide) windowCheck_010

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_011_lifted : PLift (checkWindow 2398 106 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_011 : checkWindow 2398 106 = true := windowCheck_011_lifted.down

theorem prefix_011 : Prefix 2504 :=
  extendPrefix 2398 106 prefix_010 (by decide) windowCheck_011

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_012_lifted : PLift (checkWindow 2504 102 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_012 : checkWindow 2504 102 = true := windowCheck_012_lifted.down

theorem prefix_012 : Prefix 2606 :=
  extendPrefix 2504 102 prefix_011 (by decide) windowCheck_012

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_013_lifted : PLift (checkWindow 2606 98 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_013 : checkWindow 2606 98 = true := windowCheck_013_lifted.down

theorem prefix_013 : Prefix 2704 :=
  extendPrefix 2606 98 prefix_012 (by decide) windowCheck_013

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_014_lifted : PLift (checkWindow 2704 95 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_014 : checkWindow 2704 95 = true := windowCheck_014_lifted.down

theorem prefix_014 : Prefix 2799 :=
  extendPrefix 2704 95 prefix_013 (by decide) windowCheck_014

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_015_lifted : PLift (checkWindow 2799 92 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_015 : checkWindow 2799 92 = true := windowCheck_015_lifted.down

theorem prefix_015 : Prefix 2891 :=
  extendPrefix 2799 92 prefix_014 (by decide) windowCheck_015

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_016_lifted : PLift (checkWindow 2891 89 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_016 : checkWindow 2891 89 = true := windowCheck_016_lifted.down

theorem prefix_016 : Prefix 2980 :=
  extendPrefix 2891 89 prefix_015 (by decide) windowCheck_016

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_017_lifted : PLift (checkWindow 2980 86 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_017 : checkWindow 2980 86 = true := windowCheck_017_lifted.down

theorem prefix_017 : Prefix 3066 :=
  extendPrefix 2980 86 prefix_016 (by decide) windowCheck_017

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_018_lifted : PLift (checkWindow 3066 84 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_018 : checkWindow 3066 84 = true := windowCheck_018_lifted.down

theorem prefix_018 : Prefix 3150 :=
  extendPrefix 3066 84 prefix_017 (by decide) windowCheck_018

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_019_lifted : PLift (checkWindow 3150 82 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_019 : checkWindow 3150 82 = true := windowCheck_019_lifted.down

theorem prefix_019 : Prefix 3232 :=
  extendPrefix 3150 82 prefix_018 (by decide) windowCheck_019

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_020_lifted : PLift (checkWindow 3232 80 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_020 : checkWindow 3232 80 = true := windowCheck_020_lifted.down

theorem prefix_020 : Prefix 3312 :=
  extendPrefix 3232 80 prefix_019 (by decide) windowCheck_020

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_021_lifted : PLift (checkWindow 3312 78 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_021 : checkWindow 3312 78 = true := windowCheck_021_lifted.down

theorem prefix_021 : Prefix 3390 :=
  extendPrefix 3312 78 prefix_020 (by decide) windowCheck_021

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_022_lifted : PLift (checkWindow 3390 76 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_022 : checkWindow 3390 76 = true := windowCheck_022_lifted.down

theorem prefix_022 : Prefix 3466 :=
  extendPrefix 3390 76 prefix_021 (by decide) windowCheck_022

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_023_lifted : PLift (checkWindow 3466 74 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_023 : checkWindow 3466 74 = true := windowCheck_023_lifted.down

theorem prefix_023 : Prefix 3540 :=
  extendPrefix 3466 74 prefix_022 (by decide) windowCheck_023

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_024_lifted : PLift (checkWindow 3540 73 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_024 : checkWindow 3540 73 = true := windowCheck_024_lifted.down

theorem prefix_024 : Prefix 3613 :=
  extendPrefix 3540 73 prefix_023 (by decide) windowCheck_024

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_025_lifted : PLift (checkWindow 3613 71 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_025 : checkWindow 3613 71 = true := windowCheck_025_lifted.down

theorem prefix_025 : Prefix 3684 :=
  extendPrefix 3613 71 prefix_024 (by decide) windowCheck_025

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_026_lifted : PLift (checkWindow 3684 70 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_026 : checkWindow 3684 70 = true := windowCheck_026_lifted.down

theorem prefix_026 : Prefix 3754 :=
  extendPrefix 3684 70 prefix_025 (by decide) windowCheck_026

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_027_lifted : PLift (checkWindow 3754 69 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_027 : checkWindow 3754 69 = true := windowCheck_027_lifted.down

theorem prefix_027 : Prefix 3823 :=
  extendPrefix 3754 69 prefix_026 (by decide) windowCheck_027

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_028_lifted : PLift (checkWindow 3823 67 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_028 : checkWindow 3823 67 = true := windowCheck_028_lifted.down

theorem prefix_028 : Prefix 3890 :=
  extendPrefix 3823 67 prefix_027 (by decide) windowCheck_028

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_029_lifted : PLift (checkWindow 3890 66 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_029 : checkWindow 3890 66 = true := windowCheck_029_lifted.down

theorem prefix_029 : Prefix 3956 :=
  extendPrefix 3890 66 prefix_028 (by decide) windowCheck_029

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_030_lifted : PLift (checkWindow 3956 65 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_030 : checkWindow 3956 65 = true := windowCheck_030_lifted.down

theorem prefix_030 : Prefix 4021 :=
  extendPrefix 3956 65 prefix_029 (by decide) windowCheck_030

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_031_lifted : PLift (checkWindow 4021 64 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_031 : checkWindow 4021 64 = true := windowCheck_031_lifted.down

theorem prefix_031 : Prefix 4085 :=
  extendPrefix 4021 64 prefix_030 (by decide) windowCheck_031

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_032_lifted : PLift (checkWindow 4085 63 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_032 : checkWindow 4085 63 = true := windowCheck_032_lifted.down

theorem prefix_032 : Prefix 4148 :=
  extendPrefix 4085 63 prefix_031 (by decide) windowCheck_032

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_033_lifted : PLift (checkWindow 4148 62 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_033 : checkWindow 4148 62 = true := windowCheck_033_lifted.down

theorem prefix_033 : Prefix 4210 :=
  extendPrefix 4148 62 prefix_032 (by decide) windowCheck_033

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_034_lifted : PLift (checkWindow 4210 61 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_034 : checkWindow 4210 61 = true := windowCheck_034_lifted.down

theorem prefix_034 : Prefix 4271 :=
  extendPrefix 4210 61 prefix_033 (by decide) windowCheck_034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_035_lifted : PLift (checkWindow 4271 60 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_035 : checkWindow 4271 60 = true := windowCheck_035_lifted.down

theorem prefix_035 : Prefix 4331 :=
  extendPrefix 4271 60 prefix_034 (by decide) windowCheck_035

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_036_lifted : PLift (checkWindow 4331 60 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_036 : checkWindow 4331 60 = true := windowCheck_036_lifted.down

theorem prefix_036 : Prefix 4391 :=
  extendPrefix 4331 60 prefix_035 (by decide) windowCheck_036

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_037_lifted : PLift (checkWindow 4391 59 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_037 : checkWindow 4391 59 = true := windowCheck_037_lifted.down

theorem prefix_037 : Prefix 4450 :=
  extendPrefix 4391 59 prefix_036 (by decide) windowCheck_037

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_038_lifted : PLift (checkWindow 4450 58 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_038 : checkWindow 4450 58 = true := windowCheck_038_lifted.down

theorem prefix_038 : Prefix 4508 :=
  extendPrefix 4450 58 prefix_037 (by decide) windowCheck_038

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_039_lifted : PLift (checkWindow 4508 57 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_039 : checkWindow 4508 57 = true := windowCheck_039_lifted.down

theorem prefix_039 : Prefix 4565 :=
  extendPrefix 4508 57 prefix_038 (by decide) windowCheck_039

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_040_lifted : PLift (checkWindow 4565 57 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_040 : checkWindow 4565 57 = true := windowCheck_040_lifted.down

theorem prefix_040 : Prefix 4622 :=
  extendPrefix 4565 57 prefix_039 (by decide) windowCheck_040

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_041_lifted : PLift (checkWindow 4622 56 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_041 : checkWindow 4622 56 = true := windowCheck_041_lifted.down

theorem prefix_041 : Prefix 4678 :=
  extendPrefix 4622 56 prefix_040 (by decide) windowCheck_041

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_042_lifted : PLift (checkWindow 4678 55 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_042 : checkWindow 4678 55 = true := windowCheck_042_lifted.down

theorem prefix_042 : Prefix 4733 :=
  extendPrefix 4678 55 prefix_041 (by decide) windowCheck_042

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_043_lifted : PLift (checkWindow 4733 55 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_043 : checkWindow 4733 55 = true := windowCheck_043_lifted.down

theorem prefix_043 : Prefix 4788 :=
  extendPrefix 4733 55 prefix_042 (by decide) windowCheck_043

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_044_lifted : PLift (checkWindow 4788 54 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_044 : checkWindow 4788 54 = true := windowCheck_044_lifted.down

theorem prefix_044 : Prefix 4842 :=
  extendPrefix 4788 54 prefix_043 (by decide) windowCheck_044

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_045_lifted : PLift (checkWindow 4842 53 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_045 : checkWindow 4842 53 = true := windowCheck_045_lifted.down

theorem prefix_045 : Prefix 4895 :=
  extendPrefix 4842 53 prefix_044 (by decide) windowCheck_045

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_046_lifted : PLift (checkWindow 4895 53 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_046 : checkWindow 4895 53 = true := windowCheck_046_lifted.down

theorem prefix_046 : Prefix 4948 :=
  extendPrefix 4895 53 prefix_045 (by decide) windowCheck_046

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_047_lifted : PLift (checkWindow 4948 52 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_047 : checkWindow 4948 52 = true := windowCheck_047_lifted.down

theorem prefix_047 : Prefix 5000 :=
  extendPrefix 4948 52 prefix_046 (by decide) windowCheck_047

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_048_lifted : PLift (checkWindow 5000 52 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_048 : checkWindow 5000 52 = true := windowCheck_048_lifted.down

theorem prefix_048 : Prefix 5052 :=
  extendPrefix 5000 52 prefix_047 (by decide) windowCheck_048

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_049_lifted : PLift (checkWindow 5052 51 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_049 : checkWindow 5052 51 = true := windowCheck_049_lifted.down

theorem prefix_049 : Prefix 5103 :=
  extendPrefix 5052 51 prefix_048 (by decide) windowCheck_049

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_050_lifted : PLift (checkWindow 5103 51 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_050 : checkWindow 5103 51 = true := windowCheck_050_lifted.down

theorem prefix_050 : Prefix 5154 :=
  extendPrefix 5103 51 prefix_049 (by decide) windowCheck_050

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_051_lifted : PLift (checkWindow 5154 50 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_051 : checkWindow 5154 50 = true := windowCheck_051_lifted.down

theorem prefix_051 : Prefix 5204 :=
  extendPrefix 5154 50 prefix_050 (by decide) windowCheck_051

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_052_lifted : PLift (checkWindow 5204 50 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_052 : checkWindow 5204 50 = true := windowCheck_052_lifted.down

theorem prefix_052 : Prefix 5254 :=
  extendPrefix 5204 50 prefix_051 (by decide) windowCheck_052

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_053_lifted : PLift (checkWindow 5254 49 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_053 : checkWindow 5254 49 = true := windowCheck_053_lifted.down

theorem prefix_053 : Prefix 5303 :=
  extendPrefix 5254 49 prefix_052 (by decide) windowCheck_053

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_054_lifted : PLift (checkWindow 5303 49 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_054 : checkWindow 5303 49 = true := windowCheck_054_lifted.down

theorem prefix_054 : Prefix 5352 :=
  extendPrefix 5303 49 prefix_053 (by decide) windowCheck_054

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_055_lifted : PLift (checkWindow 5352 48 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_055 : checkWindow 5352 48 = true := windowCheck_055_lifted.down

theorem prefix_055 : Prefix 5400 :=
  extendPrefix 5352 48 prefix_054 (by decide) windowCheck_055

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_056_lifted : PLift (checkWindow 5400 48 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_056 : checkWindow 5400 48 = true := windowCheck_056_lifted.down

theorem prefix_056 : Prefix 5448 :=
  extendPrefix 5400 48 prefix_055 (by decide) windowCheck_056

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_057_lifted : PLift (checkWindow 5448 47 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_057 : checkWindow 5448 47 = true := windowCheck_057_lifted.down

theorem prefix_057 : Prefix 5495 :=
  extendPrefix 5448 47 prefix_056 (by decide) windowCheck_057

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_058_lifted : PLift (checkWindow 5495 47 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_058 : checkWindow 5495 47 = true := windowCheck_058_lifted.down

theorem prefix_058 : Prefix 5542 :=
  extendPrefix 5495 47 prefix_057 (by decide) windowCheck_058

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_059_lifted : PLift (checkWindow 5542 47 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_059 : checkWindow 5542 47 = true := windowCheck_059_lifted.down

theorem prefix_059 : Prefix 5589 :=
  extendPrefix 5542 47 prefix_058 (by decide) windowCheck_059

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_060_lifted : PLift (checkWindow 5589 46 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_060 : checkWindow 5589 46 = true := windowCheck_060_lifted.down

theorem prefix_060 : Prefix 5635 :=
  extendPrefix 5589 46 prefix_059 (by decide) windowCheck_060

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_061_lifted : PLift (checkWindow 5635 46 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_061 : checkWindow 5635 46 = true := windowCheck_061_lifted.down

theorem prefix_061 : Prefix 5681 :=
  extendPrefix 5635 46 prefix_060 (by decide) windowCheck_061

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_062_lifted : PLift (checkWindow 5681 45 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_062 : checkWindow 5681 45 = true := windowCheck_062_lifted.down

theorem prefix_062 : Prefix 5726 :=
  extendPrefix 5681 45 prefix_061 (by decide) windowCheck_062

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_063_lifted : PLift (checkWindow 5726 45 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_063 : checkWindow 5726 45 = true := windowCheck_063_lifted.down

theorem prefix_063 : Prefix 5771 :=
  extendPrefix 5726 45 prefix_062 (by decide) windowCheck_063

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_064_lifted : PLift (checkWindow 5771 45 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_064 : checkWindow 5771 45 = true := windowCheck_064_lifted.down

theorem prefix_064 : Prefix 5816 :=
  extendPrefix 5771 45 prefix_063 (by decide) windowCheck_064

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_065_lifted : PLift (checkWindow 5816 44 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_065 : checkWindow 5816 44 = true := windowCheck_065_lifted.down

theorem prefix_065 : Prefix 5860 :=
  extendPrefix 5816 44 prefix_064 (by decide) windowCheck_065

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_066_lifted : PLift (checkWindow 5860 44 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_066 : checkWindow 5860 44 = true := windowCheck_066_lifted.down

theorem prefix_066 : Prefix 5904 :=
  extendPrefix 5860 44 prefix_065 (by decide) windowCheck_066

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_067_lifted : PLift (checkWindow 5904 44 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_067 : checkWindow 5904 44 = true := windowCheck_067_lifted.down

theorem prefix_067 : Prefix 5948 :=
  extendPrefix 5904 44 prefix_066 (by decide) windowCheck_067

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_068_lifted : PLift (checkWindow 5948 43 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_068 : checkWindow 5948 43 = true := windowCheck_068_lifted.down

theorem prefix_068 : Prefix 5991 :=
  extendPrefix 5948 43 prefix_067 (by decide) windowCheck_068

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_069_lifted : PLift (checkWindow 5991 43 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_069 : checkWindow 5991 43 = true := windowCheck_069_lifted.down

theorem prefix_069 : Prefix 6034 :=
  extendPrefix 5991 43 prefix_068 (by decide) windowCheck_069

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_070_lifted : PLift (checkWindow 6034 43 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_070 : checkWindow 6034 43 = true := windowCheck_070_lifted.down

theorem prefix_070 : Prefix 6077 :=
  extendPrefix 6034 43 prefix_069 (by decide) windowCheck_070

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_071_lifted : PLift (checkWindow 6077 42 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_071 : checkWindow 6077 42 = true := windowCheck_071_lifted.down

theorem prefix_071 : Prefix 6119 :=
  extendPrefix 6077 42 prefix_070 (by decide) windowCheck_071

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_072_lifted : PLift (checkWindow 6119 42 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_072 : checkWindow 6119 42 = true := windowCheck_072_lifted.down

theorem prefix_072 : Prefix 6161 :=
  extendPrefix 6119 42 prefix_071 (by decide) windowCheck_072

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_073_lifted : PLift (checkWindow 6161 42 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_073 : checkWindow 6161 42 = true := windowCheck_073_lifted.down

theorem prefix_073 : Prefix 6203 :=
  extendPrefix 6161 42 prefix_072 (by decide) windowCheck_073

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_074_lifted : PLift (checkWindow 6203 42 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_074 : checkWindow 6203 42 = true := windowCheck_074_lifted.down

theorem prefix_074 : Prefix 6245 :=
  extendPrefix 6203 42 prefix_073 (by decide) windowCheck_074

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_075_lifted : PLift (checkWindow 6245 41 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_075 : checkWindow 6245 41 = true := windowCheck_075_lifted.down

theorem prefix_075 : Prefix 6286 :=
  extendPrefix 6245 41 prefix_074 (by decide) windowCheck_075

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_076_lifted : PLift (checkWindow 6286 41 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_076 : checkWindow 6286 41 = true := windowCheck_076_lifted.down

theorem prefix_076 : Prefix 6327 :=
  extendPrefix 6286 41 prefix_075 (by decide) windowCheck_076

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_077_lifted : PLift (checkWindow 6327 41 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_077 : checkWindow 6327 41 = true := windowCheck_077_lifted.down

theorem prefix_077 : Prefix 6368 :=
  extendPrefix 6327 41 prefix_076 (by decide) windowCheck_077

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_078_lifted : PLift (checkWindow 6368 41 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_078 : checkWindow 6368 41 = true := windowCheck_078_lifted.down

theorem prefix_078 : Prefix 6409 :=
  extendPrefix 6368 41 prefix_077 (by decide) windowCheck_078

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_079_lifted : PLift (checkWindow 6409 40 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_079 : checkWindow 6409 40 = true := windowCheck_079_lifted.down

theorem prefix_079 : Prefix 6449 :=
  extendPrefix 6409 40 prefix_078 (by decide) windowCheck_079

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_080_lifted : PLift (checkWindow 6449 40 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_080 : checkWindow 6449 40 = true := windowCheck_080_lifted.down

theorem prefix_080 : Prefix 6489 :=
  extendPrefix 6449 40 prefix_079 (by decide) windowCheck_080

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_081_lifted : PLift (checkWindow 6489 40 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_081 : checkWindow 6489 40 = true := windowCheck_081_lifted.down

theorem prefix_081 : Prefix 6529 :=
  extendPrefix 6489 40 prefix_080 (by decide) windowCheck_081

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_082_lifted : PLift (checkWindow 6529 40 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_082 : checkWindow 6529 40 = true := windowCheck_082_lifted.down

theorem prefix_082 : Prefix 6569 :=
  extendPrefix 6529 40 prefix_081 (by decide) windowCheck_082

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_083_lifted : PLift (checkWindow 6569 39 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_083 : checkWindow 6569 39 = true := windowCheck_083_lifted.down

theorem prefix_083 : Prefix 6608 :=
  extendPrefix 6569 39 prefix_082 (by decide) windowCheck_083

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_084_lifted : PLift (checkWindow 6608 39 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_084 : checkWindow 6608 39 = true := windowCheck_084_lifted.down

theorem prefix_084 : Prefix 6647 :=
  extendPrefix 6608 39 prefix_083 (by decide) windowCheck_084

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_085_lifted : PLift (checkWindow 6647 39 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_085 : checkWindow 6647 39 = true := windowCheck_085_lifted.down

theorem prefix_085 : Prefix 6686 :=
  extendPrefix 6647 39 prefix_084 (by decide) windowCheck_085

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_086_lifted : PLift (checkWindow 6686 39 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_086 : checkWindow 6686 39 = true := windowCheck_086_lifted.down

theorem prefix_086 : Prefix 6725 :=
  extendPrefix 6686 39 prefix_085 (by decide) windowCheck_086

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_087_lifted : PLift (checkWindow 6725 38 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_087 : checkWindow 6725 38 = true := windowCheck_087_lifted.down

theorem prefix_087 : Prefix 6763 :=
  extendPrefix 6725 38 prefix_086 (by decide) windowCheck_087

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_088_lifted : PLift (checkWindow 6763 38 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_088 : checkWindow 6763 38 = true := windowCheck_088_lifted.down

theorem prefix_088 : Prefix 6801 :=
  extendPrefix 6763 38 prefix_087 (by decide) windowCheck_088

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_089_lifted : PLift (checkWindow 6801 38 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_089 : checkWindow 6801 38 = true := windowCheck_089_lifted.down

theorem prefix_089 : Prefix 6839 :=
  extendPrefix 6801 38 prefix_088 (by decide) windowCheck_089

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_090_lifted : PLift (checkWindow 6839 38 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_090 : checkWindow 6839 38 = true := windowCheck_090_lifted.down

theorem prefix_090 : Prefix 6877 :=
  extendPrefix 6839 38 prefix_089 (by decide) windowCheck_090

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_091_lifted : PLift (checkWindow 6877 38 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_091 : checkWindow 6877 38 = true := windowCheck_091_lifted.down

theorem prefix_091 : Prefix 6915 :=
  extendPrefix 6877 38 prefix_090 (by decide) windowCheck_091

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_092_lifted : PLift (checkWindow 6915 37 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_092 : checkWindow 6915 37 = true := windowCheck_092_lifted.down

theorem prefix_092 : Prefix 6952 :=
  extendPrefix 6915 37 prefix_091 (by decide) windowCheck_092

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_093_lifted : PLift (checkWindow 6952 37 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_093 : checkWindow 6952 37 = true := windowCheck_093_lifted.down

theorem prefix_093 : Prefix 6989 :=
  extendPrefix 6952 37 prefix_092 (by decide) windowCheck_093

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_094_lifted : PLift (checkWindow 6989 37 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_094 : checkWindow 6989 37 = true := windowCheck_094_lifted.down

theorem prefix_094 : Prefix 7026 :=
  extendPrefix 6989 37 prefix_093 (by decide) windowCheck_094

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_095_lifted : PLift (checkWindow 7026 37 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_095 : checkWindow 7026 37 = true := windowCheck_095_lifted.down

theorem prefix_095 : Prefix 7063 :=
  extendPrefix 7026 37 prefix_094 (by decide) windowCheck_095

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_096_lifted : PLift (checkWindow 7063 37 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_096 : checkWindow 7063 37 = true := windowCheck_096_lifted.down

theorem prefix_096 : Prefix 7100 :=
  extendPrefix 7063 37 prefix_095 (by decide) windowCheck_096

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_097_lifted : PLift (checkWindow 7100 36 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_097 : checkWindow 7100 36 = true := windowCheck_097_lifted.down

theorem prefix_097 : Prefix 7136 :=
  extendPrefix 7100 36 prefix_096 (by decide) windowCheck_097

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_098_lifted : PLift (checkWindow 7136 36 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_098 : checkWindow 7136 36 = true := windowCheck_098_lifted.down

theorem prefix_098 : Prefix 7172 :=
  extendPrefix 7136 36 prefix_097 (by decide) windowCheck_098

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_099_lifted : PLift (checkWindow 7172 36 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_099 : checkWindow 7172 36 = true := windowCheck_099_lifted.down

theorem prefix_099 : Prefix 7208 :=
  extendPrefix 7172 36 prefix_098 (by decide) windowCheck_099

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_100_lifted : PLift (checkWindow 7208 36 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_100 : checkWindow 7208 36 = true := windowCheck_100_lifted.down

theorem prefix_100 : Prefix 7244 :=
  extendPrefix 7208 36 prefix_099 (by decide) windowCheck_100

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_101_lifted : PLift (checkWindow 7244 36 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_101 : checkWindow 7244 36 = true := windowCheck_101_lifted.down

theorem prefix_101 : Prefix 7280 :=
  extendPrefix 7244 36 prefix_100 (by decide) windowCheck_101

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_102_lifted : PLift (checkWindow 7280 35 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_102 : checkWindow 7280 35 = true := windowCheck_102_lifted.down

theorem prefix_102 : Prefix 7315 :=
  extendPrefix 7280 35 prefix_101 (by decide) windowCheck_102

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_103_lifted : PLift (checkWindow 7315 35 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_103 : checkWindow 7315 35 = true := windowCheck_103_lifted.down

theorem prefix_103 : Prefix 7350 :=
  extendPrefix 7315 35 prefix_102 (by decide) windowCheck_103

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_104_lifted : PLift (checkWindow 7350 35 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_104 : checkWindow 7350 35 = true := windowCheck_104_lifted.down

theorem prefix_104 : Prefix 7385 :=
  extendPrefix 7350 35 prefix_103 (by decide) windowCheck_104

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_105_lifted : PLift (checkWindow 7385 35 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_105 : checkWindow 7385 35 = true := windowCheck_105_lifted.down

theorem prefix_105 : Prefix 7420 :=
  extendPrefix 7385 35 prefix_104 (by decide) windowCheck_105

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_106_lifted : PLift (checkWindow 7420 35 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_106 : checkWindow 7420 35 = true := windowCheck_106_lifted.down

theorem prefix_106 : Prefix 7455 :=
  extendPrefix 7420 35 prefix_105 (by decide) windowCheck_106

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_107_lifted : PLift (checkWindow 7455 35 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_107 : checkWindow 7455 35 = true := windowCheck_107_lifted.down

theorem prefix_107 : Prefix 7490 :=
  extendPrefix 7455 35 prefix_106 (by decide) windowCheck_107

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_108_lifted : PLift (checkWindow 7490 34 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_108 : checkWindow 7490 34 = true := windowCheck_108_lifted.down

theorem prefix_108 : Prefix 7524 :=
  extendPrefix 7490 34 prefix_107 (by decide) windowCheck_108

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_109_lifted : PLift (checkWindow 7524 34 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_109 : checkWindow 7524 34 = true := windowCheck_109_lifted.down

theorem prefix_109 : Prefix 7558 :=
  extendPrefix 7524 34 prefix_108 (by decide) windowCheck_109

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_110_lifted : PLift (checkWindow 7558 34 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_110 : checkWindow 7558 34 = true := windowCheck_110_lifted.down

theorem prefix_110 : Prefix 7592 :=
  extendPrefix 7558 34 prefix_109 (by decide) windowCheck_110

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_111_lifted : PLift (checkWindow 7592 34 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_111 : checkWindow 7592 34 = true := windowCheck_111_lifted.down

theorem prefix_111 : Prefix 7626 :=
  extendPrefix 7592 34 prefix_110 (by decide) windowCheck_111

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_112_lifted : PLift (checkWindow 7626 34 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_112 : checkWindow 7626 34 = true := windowCheck_112_lifted.down

theorem prefix_112 : Prefix 7660 :=
  extendPrefix 7626 34 prefix_111 (by decide) windowCheck_112

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_113_lifted : PLift (checkWindow 7660 34 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_113 : checkWindow 7660 34 = true := windowCheck_113_lifted.down

theorem prefix_113 : Prefix 7694 :=
  extendPrefix 7660 34 prefix_112 (by decide) windowCheck_113

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_114_lifted : PLift (checkWindow 7694 33 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_114 : checkWindow 7694 33 = true := windowCheck_114_lifted.down

theorem prefix_114 : Prefix 7727 :=
  extendPrefix 7694 33 prefix_113 (by decide) windowCheck_114

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_115_lifted : PLift (checkWindow 7727 33 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_115 : checkWindow 7727 33 = true := windowCheck_115_lifted.down

theorem prefix_115 : Prefix 7760 :=
  extendPrefix 7727 33 prefix_114 (by decide) windowCheck_115

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_116_lifted : PLift (checkWindow 7760 33 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_116 : checkWindow 7760 33 = true := windowCheck_116_lifted.down

theorem prefix_116 : Prefix 7793 :=
  extendPrefix 7760 33 prefix_115 (by decide) windowCheck_116

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_117_lifted : PLift (checkWindow 7793 33 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_117 : checkWindow 7793 33 = true := windowCheck_117_lifted.down

theorem prefix_117 : Prefix 7826 :=
  extendPrefix 7793 33 prefix_116 (by decide) windowCheck_117

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_118_lifted : PLift (checkWindow 7826 33 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_118 : checkWindow 7826 33 = true := windowCheck_118_lifted.down

theorem prefix_118 : Prefix 7859 :=
  extendPrefix 7826 33 prefix_117 (by decide) windowCheck_118

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_119_lifted : PLift (checkWindow 7859 33 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_119 : checkWindow 7859 33 = true := windowCheck_119_lifted.down

theorem prefix_119 : Prefix 7892 :=
  extendPrefix 7859 33 prefix_118 (by decide) windowCheck_119

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_120_lifted : PLift (checkWindow 7892 33 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_120 : checkWindow 7892 33 = true := windowCheck_120_lifted.down

theorem prefix_120 : Prefix 7925 :=
  extendPrefix 7892 33 prefix_119 (by decide) windowCheck_120

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_121_lifted : PLift (checkWindow 7925 33 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_121 : checkWindow 7925 33 = true := windowCheck_121_lifted.down

theorem prefix_121 : Prefix 7958 :=
  extendPrefix 7925 33 prefix_120 (by decide) windowCheck_121

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_122_lifted : PLift (checkWindow 7958 32 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_122 : checkWindow 7958 32 = true := windowCheck_122_lifted.down

theorem prefix_122 : Prefix 7990 :=
  extendPrefix 7958 32 prefix_121 (by decide) windowCheck_122

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_123_lifted : PLift (checkWindow 7990 32 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_123 : checkWindow 7990 32 = true := windowCheck_123_lifted.down

theorem prefix_123 : Prefix 8022 :=
  extendPrefix 7990 32 prefix_122 (by decide) windowCheck_123

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_124_lifted : PLift (checkWindow 8022 32 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_124 : checkWindow 8022 32 = true := windowCheck_124_lifted.down

theorem prefix_124 : Prefix 8054 :=
  extendPrefix 8022 32 prefix_123 (by decide) windowCheck_124

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_125_lifted : PLift (checkWindow 8054 32 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_125 : checkWindow 8054 32 = true := windowCheck_125_lifted.down

theorem prefix_125 : Prefix 8086 :=
  extendPrefix 8054 32 prefix_124 (by decide) windowCheck_125

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_126_lifted : PLift (checkWindow 8086 32 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_126 : checkWindow 8086 32 = true := windowCheck_126_lifted.down

theorem prefix_126 : Prefix 8118 :=
  extendPrefix 8086 32 prefix_125 (by decide) windowCheck_126

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_127_lifted : PLift (checkWindow 8118 32 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_127 : checkWindow 8118 32 = true := windowCheck_127_lifted.down

theorem prefix_127 : Prefix 8150 :=
  extendPrefix 8118 32 prefix_126 (by decide) windowCheck_127

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_128_lifted : PLift (checkWindow 8150 32 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_128 : checkWindow 8150 32 = true := windowCheck_128_lifted.down

theorem prefix_128 : Prefix 8182 :=
  extendPrefix 8150 32 prefix_127 (by decide) windowCheck_128

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_129_lifted : PLift (checkWindow 8182 31 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_129 : checkWindow 8182 31 = true := windowCheck_129_lifted.down

theorem prefix_129 : Prefix 8213 :=
  extendPrefix 8182 31 prefix_128 (by decide) windowCheck_129

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_130_lifted : PLift (checkWindow 8213 31 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_130 : checkWindow 8213 31 = true := windowCheck_130_lifted.down

theorem prefix_130 : Prefix 8244 :=
  extendPrefix 8213 31 prefix_129 (by decide) windowCheck_130

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_131_lifted : PLift (checkWindow 8244 31 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_131 : checkWindow 8244 31 = true := windowCheck_131_lifted.down

theorem prefix_131 : Prefix 8275 :=
  extendPrefix 8244 31 prefix_130 (by decide) windowCheck_131

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_132_lifted : PLift (checkWindow 8275 31 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_132 : checkWindow 8275 31 = true := windowCheck_132_lifted.down

theorem prefix_132 : Prefix 8306 :=
  extendPrefix 8275 31 prefix_131 (by decide) windowCheck_132

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_133_lifted : PLift (checkWindow 8306 31 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_133 : checkWindow 8306 31 = true := windowCheck_133_lifted.down

theorem prefix_133 : Prefix 8337 :=
  extendPrefix 8306 31 prefix_132 (by decide) windowCheck_133

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_134_lifted : PLift (checkWindow 8337 31 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_134 : checkWindow 8337 31 = true := windowCheck_134_lifted.down

theorem prefix_134 : Prefix 8368 :=
  extendPrefix 8337 31 prefix_133 (by decide) windowCheck_134

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_135_lifted : PLift (checkWindow 8368 31 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_135 : checkWindow 8368 31 = true := windowCheck_135_lifted.down

theorem prefix_135 : Prefix 8399 :=
  extendPrefix 8368 31 prefix_134 (by decide) windowCheck_135

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_136_lifted : PLift (checkWindow 8399 31 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_136 : checkWindow 8399 31 = true := windowCheck_136_lifted.down

theorem prefix_136 : Prefix 8430 :=
  extendPrefix 8399 31 prefix_135 (by decide) windowCheck_136

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_137_lifted : PLift (checkWindow 8430 31 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_137 : checkWindow 8430 31 = true := windowCheck_137_lifted.down

theorem prefix_137 : Prefix 8461 :=
  extendPrefix 8430 31 prefix_136 (by decide) windowCheck_137

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_138_lifted : PLift (checkWindow 8461 30 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_138 : checkWindow 8461 30 = true := windowCheck_138_lifted.down

theorem prefix_138 : Prefix 8491 :=
  extendPrefix 8461 30 prefix_137 (by decide) windowCheck_138

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_139_lifted : PLift (checkWindow 8491 30 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_139 : checkWindow 8491 30 = true := windowCheck_139_lifted.down

theorem prefix_139 : Prefix 8521 :=
  extendPrefix 8491 30 prefix_138 (by decide) windowCheck_139

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_140_lifted : PLift (checkWindow 8521 30 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_140 : checkWindow 8521 30 = true := windowCheck_140_lifted.down

theorem prefix_140 : Prefix 8551 :=
  extendPrefix 8521 30 prefix_139 (by decide) windowCheck_140

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_141_lifted : PLift (checkWindow 8551 30 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_141 : checkWindow 8551 30 = true := windowCheck_141_lifted.down

theorem prefix_141 : Prefix 8581 :=
  extendPrefix 8551 30 prefix_140 (by decide) windowCheck_141

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_142_lifted : PLift (checkWindow 8581 30 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_142 : checkWindow 8581 30 = true := windowCheck_142_lifted.down

theorem prefix_142 : Prefix 8611 :=
  extendPrefix 8581 30 prefix_141 (by decide) windowCheck_142

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_143_lifted : PLift (checkWindow 8611 30 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_143 : checkWindow 8611 30 = true := windowCheck_143_lifted.down

theorem prefix_143 : Prefix 8641 :=
  extendPrefix 8611 30 prefix_142 (by decide) windowCheck_143

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_144_lifted : PLift (checkWindow 8641 30 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_144 : checkWindow 8641 30 = true := windowCheck_144_lifted.down

theorem prefix_144 : Prefix 8671 :=
  extendPrefix 8641 30 prefix_143 (by decide) windowCheck_144

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_145_lifted : PLift (checkWindow 8671 30 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_145 : checkWindow 8671 30 = true := windowCheck_145_lifted.down

theorem prefix_145 : Prefix 8701 :=
  extendPrefix 8671 30 prefix_144 (by decide) windowCheck_145

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_146_lifted : PLift (checkWindow 8701 30 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_146 : checkWindow 8701 30 = true := windowCheck_146_lifted.down

theorem prefix_146 : Prefix 8731 :=
  extendPrefix 8701 30 prefix_145 (by decide) windowCheck_146

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_147_lifted : PLift (checkWindow 8731 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_147 : checkWindow 8731 29 = true := windowCheck_147_lifted.down

theorem prefix_147 : Prefix 8760 :=
  extendPrefix 8731 29 prefix_146 (by decide) windowCheck_147

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_148_lifted : PLift (checkWindow 8760 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_148 : checkWindow 8760 29 = true := windowCheck_148_lifted.down

theorem prefix_148 : Prefix 8789 :=
  extendPrefix 8760 29 prefix_147 (by decide) windowCheck_148

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_149_lifted : PLift (checkWindow 8789 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_149 : checkWindow 8789 29 = true := windowCheck_149_lifted.down

theorem prefix_149 : Prefix 8818 :=
  extendPrefix 8789 29 prefix_148 (by decide) windowCheck_149

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_150_lifted : PLift (checkWindow 8818 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_150 : checkWindow 8818 29 = true := windowCheck_150_lifted.down

theorem prefix_150 : Prefix 8847 :=
  extendPrefix 8818 29 prefix_149 (by decide) windowCheck_150

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_151_lifted : PLift (checkWindow 8847 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_151 : checkWindow 8847 29 = true := windowCheck_151_lifted.down

theorem prefix_151 : Prefix 8876 :=
  extendPrefix 8847 29 prefix_150 (by decide) windowCheck_151

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_152_lifted : PLift (checkWindow 8876 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_152 : checkWindow 8876 29 = true := windowCheck_152_lifted.down

theorem prefix_152 : Prefix 8905 :=
  extendPrefix 8876 29 prefix_151 (by decide) windowCheck_152

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_153_lifted : PLift (checkWindow 8905 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_153 : checkWindow 8905 29 = true := windowCheck_153_lifted.down

theorem prefix_153 : Prefix 8934 :=
  extendPrefix 8905 29 prefix_152 (by decide) windowCheck_153

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_154_lifted : PLift (checkWindow 8934 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_154 : checkWindow 8934 29 = true := windowCheck_154_lifted.down

theorem prefix_154 : Prefix 8963 :=
  extendPrefix 8934 29 prefix_153 (by decide) windowCheck_154

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_155_lifted : PLift (checkWindow 8963 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_155 : checkWindow 8963 29 = true := windowCheck_155_lifted.down

theorem prefix_155 : Prefix 8992 :=
  extendPrefix 8963 29 prefix_154 (by decide) windowCheck_155

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_156_lifted : PLift (checkWindow 8992 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_156 : checkWindow 8992 29 = true := windowCheck_156_lifted.down

theorem prefix_156 : Prefix 9021 :=
  extendPrefix 8992 29 prefix_155 (by decide) windowCheck_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_157_lifted : PLift (checkWindow 9021 29 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_157 : checkWindow 9021 29 = true := windowCheck_157_lifted.down

theorem prefix_157 : Prefix 9050 :=
  extendPrefix 9021 29 prefix_156 (by decide) windowCheck_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_158_lifted : PLift (checkWindow 9050 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_158 : checkWindow 9050 28 = true := windowCheck_158_lifted.down

theorem prefix_158 : Prefix 9078 :=
  extendPrefix 9050 28 prefix_157 (by decide) windowCheck_158

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_159_lifted : PLift (checkWindow 9078 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_159 : checkWindow 9078 28 = true := windowCheck_159_lifted.down

theorem prefix_159 : Prefix 9106 :=
  extendPrefix 9078 28 prefix_158 (by decide) windowCheck_159

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_160_lifted : PLift (checkWindow 9106 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_160 : checkWindow 9106 28 = true := windowCheck_160_lifted.down

theorem prefix_160 : Prefix 9134 :=
  extendPrefix 9106 28 prefix_159 (by decide) windowCheck_160

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_161_lifted : PLift (checkWindow 9134 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_161 : checkWindow 9134 28 = true := windowCheck_161_lifted.down

theorem prefix_161 : Prefix 9162 :=
  extendPrefix 9134 28 prefix_160 (by decide) windowCheck_161

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_162_lifted : PLift (checkWindow 9162 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_162 : checkWindow 9162 28 = true := windowCheck_162_lifted.down

theorem prefix_162 : Prefix 9190 :=
  extendPrefix 9162 28 prefix_161 (by decide) windowCheck_162

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_163_lifted : PLift (checkWindow 9190 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_163 : checkWindow 9190 28 = true := windowCheck_163_lifted.down

theorem prefix_163 : Prefix 9218 :=
  extendPrefix 9190 28 prefix_162 (by decide) windowCheck_163

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_164_lifted : PLift (checkWindow 9218 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_164 : checkWindow 9218 28 = true := windowCheck_164_lifted.down

theorem prefix_164 : Prefix 9246 :=
  extendPrefix 9218 28 prefix_163 (by decide) windowCheck_164

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_165_lifted : PLift (checkWindow 9246 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_165 : checkWindow 9246 28 = true := windowCheck_165_lifted.down

theorem prefix_165 : Prefix 9274 :=
  extendPrefix 9246 28 prefix_164 (by decide) windowCheck_165

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_166_lifted : PLift (checkWindow 9274 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_166 : checkWindow 9274 28 = true := windowCheck_166_lifted.down

theorem prefix_166 : Prefix 9302 :=
  extendPrefix 9274 28 prefix_165 (by decide) windowCheck_166

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_167_lifted : PLift (checkWindow 9302 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_167 : checkWindow 9302 28 = true := windowCheck_167_lifted.down

theorem prefix_167 : Prefix 9330 :=
  extendPrefix 9302 28 prefix_166 (by decide) windowCheck_167

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_168_lifted : PLift (checkWindow 9330 28 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_168 : checkWindow 9330 28 = true := windowCheck_168_lifted.down

theorem prefix_168 : Prefix 9358 :=
  extendPrefix 9330 28 prefix_167 (by decide) windowCheck_168

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_169_lifted : PLift (checkWindow 9358 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_169 : checkWindow 9358 27 = true := windowCheck_169_lifted.down

theorem prefix_169 : Prefix 9385 :=
  extendPrefix 9358 27 prefix_168 (by decide) windowCheck_169

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_170_lifted : PLift (checkWindow 9385 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_170 : checkWindow 9385 27 = true := windowCheck_170_lifted.down

theorem prefix_170 : Prefix 9412 :=
  extendPrefix 9385 27 prefix_169 (by decide) windowCheck_170

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_171_lifted : PLift (checkWindow 9412 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_171 : checkWindow 9412 27 = true := windowCheck_171_lifted.down

theorem prefix_171 : Prefix 9439 :=
  extendPrefix 9412 27 prefix_170 (by decide) windowCheck_171

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_172_lifted : PLift (checkWindow 9439 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_172 : checkWindow 9439 27 = true := windowCheck_172_lifted.down

theorem prefix_172 : Prefix 9466 :=
  extendPrefix 9439 27 prefix_171 (by decide) windowCheck_172

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_173_lifted : PLift (checkWindow 9466 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_173 : checkWindow 9466 27 = true := windowCheck_173_lifted.down

theorem prefix_173 : Prefix 9493 :=
  extendPrefix 9466 27 prefix_172 (by decide) windowCheck_173

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_174_lifted : PLift (checkWindow 9493 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_174 : checkWindow 9493 27 = true := windowCheck_174_lifted.down

theorem prefix_174 : Prefix 9520 :=
  extendPrefix 9493 27 prefix_173 (by decide) windowCheck_174

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_175_lifted : PLift (checkWindow 9520 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_175 : checkWindow 9520 27 = true := windowCheck_175_lifted.down

theorem prefix_175 : Prefix 9547 :=
  extendPrefix 9520 27 prefix_174 (by decide) windowCheck_175

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_176_lifted : PLift (checkWindow 9547 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_176 : checkWindow 9547 27 = true := windowCheck_176_lifted.down

theorem prefix_176 : Prefix 9574 :=
  extendPrefix 9547 27 prefix_175 (by decide) windowCheck_176

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_177_lifted : PLift (checkWindow 9574 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_177 : checkWindow 9574 27 = true := windowCheck_177_lifted.down

theorem prefix_177 : Prefix 9601 :=
  extendPrefix 9574 27 prefix_176 (by decide) windowCheck_177

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_178_lifted : PLift (checkWindow 9601 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_178 : checkWindow 9601 27 = true := windowCheck_178_lifted.down

theorem prefix_178 : Prefix 9628 :=
  extendPrefix 9601 27 prefix_177 (by decide) windowCheck_178

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_179_lifted : PLift (checkWindow 9628 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_179 : checkWindow 9628 27 = true := windowCheck_179_lifted.down

theorem prefix_179 : Prefix 9655 :=
  extendPrefix 9628 27 prefix_178 (by decide) windowCheck_179

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_180_lifted : PLift (checkWindow 9655 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_180 : checkWindow 9655 27 = true := windowCheck_180_lifted.down

theorem prefix_180 : Prefix 9682 :=
  extendPrefix 9655 27 prefix_179 (by decide) windowCheck_180

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_181_lifted : PLift (checkWindow 9682 27 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_181 : checkWindow 9682 27 = true := windowCheck_181_lifted.down

theorem prefix_181 : Prefix 9709 :=
  extendPrefix 9682 27 prefix_180 (by decide) windowCheck_181

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_182_lifted : PLift (checkWindow 9709 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_182 : checkWindow 9709 26 = true := windowCheck_182_lifted.down

theorem prefix_182 : Prefix 9735 :=
  extendPrefix 9709 26 prefix_181 (by decide) windowCheck_182

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_183_lifted : PLift (checkWindow 9735 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_183 : checkWindow 9735 26 = true := windowCheck_183_lifted.down

theorem prefix_183 : Prefix 9761 :=
  extendPrefix 9735 26 prefix_182 (by decide) windowCheck_183

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_184_lifted : PLift (checkWindow 9761 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_184 : checkWindow 9761 26 = true := windowCheck_184_lifted.down

theorem prefix_184 : Prefix 9787 :=
  extendPrefix 9761 26 prefix_183 (by decide) windowCheck_184

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_185_lifted : PLift (checkWindow 9787 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_185 : checkWindow 9787 26 = true := windowCheck_185_lifted.down

theorem prefix_185 : Prefix 9813 :=
  extendPrefix 9787 26 prefix_184 (by decide) windowCheck_185

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_186_lifted : PLift (checkWindow 9813 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_186 : checkWindow 9813 26 = true := windowCheck_186_lifted.down

theorem prefix_186 : Prefix 9839 :=
  extendPrefix 9813 26 prefix_185 (by decide) windowCheck_186

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_187_lifted : PLift (checkWindow 9839 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_187 : checkWindow 9839 26 = true := windowCheck_187_lifted.down

theorem prefix_187 : Prefix 9865 :=
  extendPrefix 9839 26 prefix_186 (by decide) windowCheck_187

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_188_lifted : PLift (checkWindow 9865 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_188 : checkWindow 9865 26 = true := windowCheck_188_lifted.down

theorem prefix_188 : Prefix 9891 :=
  extendPrefix 9865 26 prefix_187 (by decide) windowCheck_188

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_189_lifted : PLift (checkWindow 9891 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_189 : checkWindow 9891 26 = true := windowCheck_189_lifted.down

theorem prefix_189 : Prefix 9917 :=
  extendPrefix 9891 26 prefix_188 (by decide) windowCheck_189

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_190_lifted : PLift (checkWindow 9917 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_190 : checkWindow 9917 26 = true := windowCheck_190_lifted.down

theorem prefix_190 : Prefix 9943 :=
  extendPrefix 9917 26 prefix_189 (by decide) windowCheck_190

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_191_lifted : PLift (checkWindow 9943 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_191 : checkWindow 9943 26 = true := windowCheck_191_lifted.down

theorem prefix_191 : Prefix 9969 :=
  extendPrefix 9943 26 prefix_190 (by decide) windowCheck_191

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_192_lifted : PLift (checkWindow 9969 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_192 : checkWindow 9969 26 = true := windowCheck_192_lifted.down

theorem prefix_192 : Prefix 9995 :=
  extendPrefix 9969 26 prefix_191 (by decide) windowCheck_192

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_193_lifted : PLift (checkWindow 9995 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_193 : checkWindow 9995 26 = true := windowCheck_193_lifted.down

theorem prefix_193 : Prefix 10021 :=
  extendPrefix 9995 26 prefix_192 (by decide) windowCheck_193

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_194_lifted : PLift (checkWindow 10021 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_194 : checkWindow 10021 26 = true := windowCheck_194_lifted.down

theorem prefix_194 : Prefix 10047 :=
  extendPrefix 10021 26 prefix_193 (by decide) windowCheck_194

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_195_lifted : PLift (checkWindow 10047 26 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_195 : checkWindow 10047 26 = true := windowCheck_195_lifted.down

theorem prefix_195 : Prefix 10073 :=
  extendPrefix 10047 26 prefix_194 (by decide) windowCheck_195

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_196_lifted : PLift (checkWindow 10073 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_196 : checkWindow 10073 25 = true := windowCheck_196_lifted.down

theorem prefix_196 : Prefix 10098 :=
  extendPrefix 10073 25 prefix_195 (by decide) windowCheck_196

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_197_lifted : PLift (checkWindow 10098 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_197 : checkWindow 10098 25 = true := windowCheck_197_lifted.down

theorem prefix_197 : Prefix 10123 :=
  extendPrefix 10098 25 prefix_196 (by decide) windowCheck_197

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_198_lifted : PLift (checkWindow 10123 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_198 : checkWindow 10123 25 = true := windowCheck_198_lifted.down

theorem prefix_198 : Prefix 10148 :=
  extendPrefix 10123 25 prefix_197 (by decide) windowCheck_198

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_199_lifted : PLift (checkWindow 10148 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_199 : checkWindow 10148 25 = true := windowCheck_199_lifted.down

theorem prefix_199 : Prefix 10173 :=
  extendPrefix 10148 25 prefix_198 (by decide) windowCheck_199

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_200_lifted : PLift (checkWindow 10173 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_200 : checkWindow 10173 25 = true := windowCheck_200_lifted.down

theorem prefix_200 : Prefix 10198 :=
  extendPrefix 10173 25 prefix_199 (by decide) windowCheck_200

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_201_lifted : PLift (checkWindow 10198 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_201 : checkWindow 10198 25 = true := windowCheck_201_lifted.down

theorem prefix_201 : Prefix 10223 :=
  extendPrefix 10198 25 prefix_200 (by decide) windowCheck_201

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_202_lifted : PLift (checkWindow 10223 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_202 : checkWindow 10223 25 = true := windowCheck_202_lifted.down

theorem prefix_202 : Prefix 10248 :=
  extendPrefix 10223 25 prefix_201 (by decide) windowCheck_202

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_203_lifted : PLift (checkWindow 10248 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_203 : checkWindow 10248 25 = true := windowCheck_203_lifted.down

theorem prefix_203 : Prefix 10273 :=
  extendPrefix 10248 25 prefix_202 (by decide) windowCheck_203

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_204_lifted : PLift (checkWindow 10273 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_204 : checkWindow 10273 25 = true := windowCheck_204_lifted.down

theorem prefix_204 : Prefix 10298 :=
  extendPrefix 10273 25 prefix_203 (by decide) windowCheck_204

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_205_lifted : PLift (checkWindow 10298 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_205 : checkWindow 10298 25 = true := windowCheck_205_lifted.down

theorem prefix_205 : Prefix 10323 :=
  extendPrefix 10298 25 prefix_204 (by decide) windowCheck_205

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_206_lifted : PLift (checkWindow 10323 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_206 : checkWindow 10323 25 = true := windowCheck_206_lifted.down

theorem prefix_206 : Prefix 10348 :=
  extendPrefix 10323 25 prefix_205 (by decide) windowCheck_206

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_207_lifted : PLift (checkWindow 10348 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_207 : checkWindow 10348 25 = true := windowCheck_207_lifted.down

theorem prefix_207 : Prefix 10373 :=
  extendPrefix 10348 25 prefix_206 (by decide) windowCheck_207

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_208_lifted : PLift (checkWindow 10373 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_208 : checkWindow 10373 25 = true := windowCheck_208_lifted.down

theorem prefix_208 : Prefix 10398 :=
  extendPrefix 10373 25 prefix_207 (by decide) windowCheck_208

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_209_lifted : PLift (checkWindow 10398 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_209 : checkWindow 10398 25 = true := windowCheck_209_lifted.down

theorem prefix_209 : Prefix 10423 :=
  extendPrefix 10398 25 prefix_208 (by decide) windowCheck_209

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_210_lifted : PLift (checkWindow 10423 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_210 : checkWindow 10423 25 = true := windowCheck_210_lifted.down

theorem prefix_210 : Prefix 10448 :=
  extendPrefix 10423 25 prefix_209 (by decide) windowCheck_210

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_211_lifted : PLift (checkWindow 10448 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_211 : checkWindow 10448 25 = true := windowCheck_211_lifted.down

theorem prefix_211 : Prefix 10473 :=
  extendPrefix 10448 25 prefix_210 (by decide) windowCheck_211

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_212_lifted : PLift (checkWindow 10473 25 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_212 : checkWindow 10473 25 = true := windowCheck_212_lifted.down

theorem prefix_212 : Prefix 10498 :=
  extendPrefix 10473 25 prefix_211 (by decide) windowCheck_212

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_213_lifted : PLift (checkWindow 10498 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_213 : checkWindow 10498 24 = true := windowCheck_213_lifted.down

theorem prefix_213 : Prefix 10522 :=
  extendPrefix 10498 24 prefix_212 (by decide) windowCheck_213

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_214_lifted : PLift (checkWindow 10522 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_214 : checkWindow 10522 24 = true := windowCheck_214_lifted.down

theorem prefix_214 : Prefix 10546 :=
  extendPrefix 10522 24 prefix_213 (by decide) windowCheck_214

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_215_lifted : PLift (checkWindow 10546 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_215 : checkWindow 10546 24 = true := windowCheck_215_lifted.down

theorem prefix_215 : Prefix 10570 :=
  extendPrefix 10546 24 prefix_214 (by decide) windowCheck_215

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_216_lifted : PLift (checkWindow 10570 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_216 : checkWindow 10570 24 = true := windowCheck_216_lifted.down

theorem prefix_216 : Prefix 10594 :=
  extendPrefix 10570 24 prefix_215 (by decide) windowCheck_216

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_217_lifted : PLift (checkWindow 10594 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_217 : checkWindow 10594 24 = true := windowCheck_217_lifted.down

theorem prefix_217 : Prefix 10618 :=
  extendPrefix 10594 24 prefix_216 (by decide) windowCheck_217

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_218_lifted : PLift (checkWindow 10618 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_218 : checkWindow 10618 24 = true := windowCheck_218_lifted.down

theorem prefix_218 : Prefix 10642 :=
  extendPrefix 10618 24 prefix_217 (by decide) windowCheck_218

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_219_lifted : PLift (checkWindow 10642 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_219 : checkWindow 10642 24 = true := windowCheck_219_lifted.down

theorem prefix_219 : Prefix 10666 :=
  extendPrefix 10642 24 prefix_218 (by decide) windowCheck_219

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_220_lifted : PLift (checkWindow 10666 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_220 : checkWindow 10666 24 = true := windowCheck_220_lifted.down

theorem prefix_220 : Prefix 10690 :=
  extendPrefix 10666 24 prefix_219 (by decide) windowCheck_220

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_221_lifted : PLift (checkWindow 10690 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_221 : checkWindow 10690 24 = true := windowCheck_221_lifted.down

theorem prefix_221 : Prefix 10714 :=
  extendPrefix 10690 24 prefix_220 (by decide) windowCheck_221

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_222_lifted : PLift (checkWindow 10714 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_222 : checkWindow 10714 24 = true := windowCheck_222_lifted.down

theorem prefix_222 : Prefix 10738 :=
  extendPrefix 10714 24 prefix_221 (by decide) windowCheck_222

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_223_lifted : PLift (checkWindow 10738 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_223 : checkWindow 10738 24 = true := windowCheck_223_lifted.down

theorem prefix_223 : Prefix 10762 :=
  extendPrefix 10738 24 prefix_222 (by decide) windowCheck_223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_224_lifted : PLift (checkWindow 10762 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_224 : checkWindow 10762 24 = true := windowCheck_224_lifted.down

theorem prefix_224 : Prefix 10786 :=
  extendPrefix 10762 24 prefix_223 (by decide) windowCheck_224

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_225_lifted : PLift (checkWindow 10786 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_225 : checkWindow 10786 24 = true := windowCheck_225_lifted.down

theorem prefix_225 : Prefix 10810 :=
  extendPrefix 10786 24 prefix_224 (by decide) windowCheck_225

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_226_lifted : PLift (checkWindow 10810 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_226 : checkWindow 10810 24 = true := windowCheck_226_lifted.down

theorem prefix_226 : Prefix 10834 :=
  extendPrefix 10810 24 prefix_225 (by decide) windowCheck_226

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_227_lifted : PLift (checkWindow 10834 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_227 : checkWindow 10834 24 = true := windowCheck_227_lifted.down

theorem prefix_227 : Prefix 10858 :=
  extendPrefix 10834 24 prefix_226 (by decide) windowCheck_227

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_228_lifted : PLift (checkWindow 10858 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_228 : checkWindow 10858 24 = true := windowCheck_228_lifted.down

theorem prefix_228 : Prefix 10882 :=
  extendPrefix 10858 24 prefix_227 (by decide) windowCheck_228

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_229_lifted : PLift (checkWindow 10882 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_229 : checkWindow 10882 24 = true := windowCheck_229_lifted.down

theorem prefix_229 : Prefix 10906 :=
  extendPrefix 10882 24 prefix_228 (by decide) windowCheck_229

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_230_lifted : PLift (checkWindow 10906 24 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_230 : checkWindow 10906 24 = true := windowCheck_230_lifted.down

theorem prefix_230 : Prefix 10930 :=
  extendPrefix 10906 24 prefix_229 (by decide) windowCheck_230

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_231_lifted : PLift (checkWindow 10930 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_231 : checkWindow 10930 23 = true := windowCheck_231_lifted.down

theorem prefix_231 : Prefix 10953 :=
  extendPrefix 10930 23 prefix_230 (by decide) windowCheck_231

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_232_lifted : PLift (checkWindow 10953 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_232 : checkWindow 10953 23 = true := windowCheck_232_lifted.down

theorem prefix_232 : Prefix 10976 :=
  extendPrefix 10953 23 prefix_231 (by decide) windowCheck_232

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_233_lifted : PLift (checkWindow 10976 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_233 : checkWindow 10976 23 = true := windowCheck_233_lifted.down

theorem prefix_233 : Prefix 10999 :=
  extendPrefix 10976 23 prefix_232 (by decide) windowCheck_233

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_234_lifted : PLift (checkWindow 10999 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_234 : checkWindow 10999 23 = true := windowCheck_234_lifted.down

theorem prefix_234 : Prefix 11022 :=
  extendPrefix 10999 23 prefix_233 (by decide) windowCheck_234

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_235_lifted : PLift (checkWindow 11022 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_235 : checkWindow 11022 23 = true := windowCheck_235_lifted.down

theorem prefix_235 : Prefix 11045 :=
  extendPrefix 11022 23 prefix_234 (by decide) windowCheck_235

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_236_lifted : PLift (checkWindow 11045 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_236 : checkWindow 11045 23 = true := windowCheck_236_lifted.down

theorem prefix_236 : Prefix 11068 :=
  extendPrefix 11045 23 prefix_235 (by decide) windowCheck_236

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_237_lifted : PLift (checkWindow 11068 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_237 : checkWindow 11068 23 = true := windowCheck_237_lifted.down

theorem prefix_237 : Prefix 11091 :=
  extendPrefix 11068 23 prefix_236 (by decide) windowCheck_237

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_238_lifted : PLift (checkWindow 11091 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_238 : checkWindow 11091 23 = true := windowCheck_238_lifted.down

theorem prefix_238 : Prefix 11114 :=
  extendPrefix 11091 23 prefix_237 (by decide) windowCheck_238

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_239_lifted : PLift (checkWindow 11114 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_239 : checkWindow 11114 23 = true := windowCheck_239_lifted.down

theorem prefix_239 : Prefix 11137 :=
  extendPrefix 11114 23 prefix_238 (by decide) windowCheck_239

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_240_lifted : PLift (checkWindow 11137 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_240 : checkWindow 11137 23 = true := windowCheck_240_lifted.down

theorem prefix_240 : Prefix 11160 :=
  extendPrefix 11137 23 prefix_239 (by decide) windowCheck_240

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_241_lifted : PLift (checkWindow 11160 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_241 : checkWindow 11160 23 = true := windowCheck_241_lifted.down

theorem prefix_241 : Prefix 11183 :=
  extendPrefix 11160 23 prefix_240 (by decide) windowCheck_241

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_242_lifted : PLift (checkWindow 11183 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_242 : checkWindow 11183 23 = true := windowCheck_242_lifted.down

theorem prefix_242 : Prefix 11206 :=
  extendPrefix 11183 23 prefix_241 (by decide) windowCheck_242

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_243_lifted : PLift (checkWindow 11206 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_243 : checkWindow 11206 23 = true := windowCheck_243_lifted.down

theorem prefix_243 : Prefix 11229 :=
  extendPrefix 11206 23 prefix_242 (by decide) windowCheck_243

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_244_lifted : PLift (checkWindow 11229 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_244 : checkWindow 11229 23 = true := windowCheck_244_lifted.down

theorem prefix_244 : Prefix 11252 :=
  extendPrefix 11229 23 prefix_243 (by decide) windowCheck_244

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_245_lifted : PLift (checkWindow 11252 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_245 : checkWindow 11252 23 = true := windowCheck_245_lifted.down

theorem prefix_245 : Prefix 11275 :=
  extendPrefix 11252 23 prefix_244 (by decide) windowCheck_245

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_246_lifted : PLift (checkWindow 11275 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_246 : checkWindow 11275 23 = true := windowCheck_246_lifted.down

theorem prefix_246 : Prefix 11298 :=
  extendPrefix 11275 23 prefix_245 (by decide) windowCheck_246

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_247_lifted : PLift (checkWindow 11298 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_247 : checkWindow 11298 23 = true := windowCheck_247_lifted.down

theorem prefix_247 : Prefix 11321 :=
  extendPrefix 11298 23 prefix_246 (by decide) windowCheck_247

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_248_lifted : PLift (checkWindow 11321 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_248 : checkWindow 11321 23 = true := windowCheck_248_lifted.down

theorem prefix_248 : Prefix 11344 :=
  extendPrefix 11321 23 prefix_247 (by decide) windowCheck_248

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_249_lifted : PLift (checkWindow 11344 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_249 : checkWindow 11344 23 = true := windowCheck_249_lifted.down

theorem prefix_249 : Prefix 11367 :=
  extendPrefix 11344 23 prefix_248 (by decide) windowCheck_249

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_250_lifted : PLift (checkWindow 11367 23 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_250 : checkWindow 11367 23 = true := windowCheck_250_lifted.down

theorem prefix_250 : Prefix 11390 :=
  extendPrefix 11367 23 prefix_249 (by decide) windowCheck_250

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_251_lifted : PLift (checkWindow 11390 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_251 : checkWindow 11390 22 = true := windowCheck_251_lifted.down

theorem prefix_251 : Prefix 11412 :=
  extendPrefix 11390 22 prefix_250 (by decide) windowCheck_251

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_252_lifted : PLift (checkWindow 11412 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_252 : checkWindow 11412 22 = true := windowCheck_252_lifted.down

theorem prefix_252 : Prefix 11434 :=
  extendPrefix 11412 22 prefix_251 (by decide) windowCheck_252

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_253_lifted : PLift (checkWindow 11434 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_253 : checkWindow 11434 22 = true := windowCheck_253_lifted.down

theorem prefix_253 : Prefix 11456 :=
  extendPrefix 11434 22 prefix_252 (by decide) windowCheck_253

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_254_lifted : PLift (checkWindow 11456 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_254 : checkWindow 11456 22 = true := windowCheck_254_lifted.down

theorem prefix_254 : Prefix 11478 :=
  extendPrefix 11456 22 prefix_253 (by decide) windowCheck_254

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_255_lifted : PLift (checkWindow 11478 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_255 : checkWindow 11478 22 = true := windowCheck_255_lifted.down

theorem prefix_255 : Prefix 11500 :=
  extendPrefix 11478 22 prefix_254 (by decide) windowCheck_255

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_256_lifted : PLift (checkWindow 11500 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_256 : checkWindow 11500 22 = true := windowCheck_256_lifted.down

theorem prefix_256 : Prefix 11522 :=
  extendPrefix 11500 22 prefix_255 (by decide) windowCheck_256

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_257_lifted : PLift (checkWindow 11522 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_257 : checkWindow 11522 22 = true := windowCheck_257_lifted.down

theorem prefix_257 : Prefix 11544 :=
  extendPrefix 11522 22 prefix_256 (by decide) windowCheck_257

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_258_lifted : PLift (checkWindow 11544 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_258 : checkWindow 11544 22 = true := windowCheck_258_lifted.down

theorem prefix_258 : Prefix 11566 :=
  extendPrefix 11544 22 prefix_257 (by decide) windowCheck_258

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_259_lifted : PLift (checkWindow 11566 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_259 : checkWindow 11566 22 = true := windowCheck_259_lifted.down

theorem prefix_259 : Prefix 11588 :=
  extendPrefix 11566 22 prefix_258 (by decide) windowCheck_259

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_260_lifted : PLift (checkWindow 11588 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_260 : checkWindow 11588 22 = true := windowCheck_260_lifted.down

theorem prefix_260 : Prefix 11610 :=
  extendPrefix 11588 22 prefix_259 (by decide) windowCheck_260

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_261_lifted : PLift (checkWindow 11610 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_261 : checkWindow 11610 22 = true := windowCheck_261_lifted.down

theorem prefix_261 : Prefix 11632 :=
  extendPrefix 11610 22 prefix_260 (by decide) windowCheck_261

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_262_lifted : PLift (checkWindow 11632 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_262 : checkWindow 11632 22 = true := windowCheck_262_lifted.down

theorem prefix_262 : Prefix 11654 :=
  extendPrefix 11632 22 prefix_261 (by decide) windowCheck_262

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_263_lifted : PLift (checkWindow 11654 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_263 : checkWindow 11654 22 = true := windowCheck_263_lifted.down

theorem prefix_263 : Prefix 11676 :=
  extendPrefix 11654 22 prefix_262 (by decide) windowCheck_263

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_264_lifted : PLift (checkWindow 11676 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_264 : checkWindow 11676 22 = true := windowCheck_264_lifted.down

theorem prefix_264 : Prefix 11698 :=
  extendPrefix 11676 22 prefix_263 (by decide) windowCheck_264

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_265_lifted : PLift (checkWindow 11698 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_265 : checkWindow 11698 22 = true := windowCheck_265_lifted.down

theorem prefix_265 : Prefix 11720 :=
  extendPrefix 11698 22 prefix_264 (by decide) windowCheck_265

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_266_lifted : PLift (checkWindow 11720 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_266 : checkWindow 11720 22 = true := windowCheck_266_lifted.down

theorem prefix_266 : Prefix 11742 :=
  extendPrefix 11720 22 prefix_265 (by decide) windowCheck_266

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_267_lifted : PLift (checkWindow 11742 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_267 : checkWindow 11742 22 = true := windowCheck_267_lifted.down

theorem prefix_267 : Prefix 11764 :=
  extendPrefix 11742 22 prefix_266 (by decide) windowCheck_267

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_268_lifted : PLift (checkWindow 11764 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_268 : checkWindow 11764 22 = true := windowCheck_268_lifted.down

theorem prefix_268 : Prefix 11786 :=
  extendPrefix 11764 22 prefix_267 (by decide) windowCheck_268

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_269_lifted : PLift (checkWindow 11786 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_269 : checkWindow 11786 22 = true := windowCheck_269_lifted.down

theorem prefix_269 : Prefix 11808 :=
  extendPrefix 11786 22 prefix_268 (by decide) windowCheck_269

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_270_lifted : PLift (checkWindow 11808 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_270 : checkWindow 11808 22 = true := windowCheck_270_lifted.down

theorem prefix_270 : Prefix 11830 :=
  extendPrefix 11808 22 prefix_269 (by decide) windowCheck_270

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_271_lifted : PLift (checkWindow 11830 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_271 : checkWindow 11830 22 = true := windowCheck_271_lifted.down

theorem prefix_271 : Prefix 11852 :=
  extendPrefix 11830 22 prefix_270 (by decide) windowCheck_271

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_272_lifted : PLift (checkWindow 11852 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_272 : checkWindow 11852 22 = true := windowCheck_272_lifted.down

theorem prefix_272 : Prefix 11874 :=
  extendPrefix 11852 22 prefix_271 (by decide) windowCheck_272

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_273_lifted : PLift (checkWindow 11874 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_273 : checkWindow 11874 22 = true := windowCheck_273_lifted.down

theorem prefix_273 : Prefix 11896 :=
  extendPrefix 11874 22 prefix_272 (by decide) windowCheck_273

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_274_lifted : PLift (checkWindow 11896 22 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_274 : checkWindow 11896 22 = true := windowCheck_274_lifted.down

theorem prefix_274 : Prefix 11918 :=
  extendPrefix 11896 22 prefix_273 (by decide) windowCheck_274

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_275_lifted : PLift (checkWindow 11918 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_275 : checkWindow 11918 21 = true := windowCheck_275_lifted.down

theorem prefix_275 : Prefix 11939 :=
  extendPrefix 11918 21 prefix_274 (by decide) windowCheck_275

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_276_lifted : PLift (checkWindow 11939 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_276 : checkWindow 11939 21 = true := windowCheck_276_lifted.down

theorem prefix_276 : Prefix 11960 :=
  extendPrefix 11939 21 prefix_275 (by decide) windowCheck_276

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_277_lifted : PLift (checkWindow 11960 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_277 : checkWindow 11960 21 = true := windowCheck_277_lifted.down

theorem prefix_277 : Prefix 11981 :=
  extendPrefix 11960 21 prefix_276 (by decide) windowCheck_277

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_278_lifted : PLift (checkWindow 11981 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_278 : checkWindow 11981 21 = true := windowCheck_278_lifted.down

theorem prefix_278 : Prefix 12002 :=
  extendPrefix 11981 21 prefix_277 (by decide) windowCheck_278

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_279_lifted : PLift (checkWindow 12002 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_279 : checkWindow 12002 21 = true := windowCheck_279_lifted.down

theorem prefix_279 : Prefix 12023 :=
  extendPrefix 12002 21 prefix_278 (by decide) windowCheck_279

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_280_lifted : PLift (checkWindow 12023 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_280 : checkWindow 12023 21 = true := windowCheck_280_lifted.down

theorem prefix_280 : Prefix 12044 :=
  extendPrefix 12023 21 prefix_279 (by decide) windowCheck_280

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_281_lifted : PLift (checkWindow 12044 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_281 : checkWindow 12044 21 = true := windowCheck_281_lifted.down

theorem prefix_281 : Prefix 12065 :=
  extendPrefix 12044 21 prefix_280 (by decide) windowCheck_281

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_282_lifted : PLift (checkWindow 12065 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_282 : checkWindow 12065 21 = true := windowCheck_282_lifted.down

theorem prefix_282 : Prefix 12086 :=
  extendPrefix 12065 21 prefix_281 (by decide) windowCheck_282

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_283_lifted : PLift (checkWindow 12086 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_283 : checkWindow 12086 21 = true := windowCheck_283_lifted.down

theorem prefix_283 : Prefix 12107 :=
  extendPrefix 12086 21 prefix_282 (by decide) windowCheck_283

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_284_lifted : PLift (checkWindow 12107 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_284 : checkWindow 12107 21 = true := windowCheck_284_lifted.down

theorem prefix_284 : Prefix 12128 :=
  extendPrefix 12107 21 prefix_283 (by decide) windowCheck_284

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_285_lifted : PLift (checkWindow 12128 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_285 : checkWindow 12128 21 = true := windowCheck_285_lifted.down

theorem prefix_285 : Prefix 12149 :=
  extendPrefix 12128 21 prefix_284 (by decide) windowCheck_285

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_286_lifted : PLift (checkWindow 12149 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_286 : checkWindow 12149 21 = true := windowCheck_286_lifted.down

theorem prefix_286 : Prefix 12170 :=
  extendPrefix 12149 21 prefix_285 (by decide) windowCheck_286

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_287_lifted : PLift (checkWindow 12170 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_287 : checkWindow 12170 21 = true := windowCheck_287_lifted.down

theorem prefix_287 : Prefix 12191 :=
  extendPrefix 12170 21 prefix_286 (by decide) windowCheck_287

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_288_lifted : PLift (checkWindow 12191 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_288 : checkWindow 12191 21 = true := windowCheck_288_lifted.down

theorem prefix_288 : Prefix 12212 :=
  extendPrefix 12191 21 prefix_287 (by decide) windowCheck_288

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_289_lifted : PLift (checkWindow 12212 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_289 : checkWindow 12212 21 = true := windowCheck_289_lifted.down

theorem prefix_289 : Prefix 12233 :=
  extendPrefix 12212 21 prefix_288 (by decide) windowCheck_289

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_290_lifted : PLift (checkWindow 12233 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_290 : checkWindow 12233 21 = true := windowCheck_290_lifted.down

theorem prefix_290 : Prefix 12254 :=
  extendPrefix 12233 21 prefix_289 (by decide) windowCheck_290

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_291_lifted : PLift (checkWindow 12254 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_291 : checkWindow 12254 21 = true := windowCheck_291_lifted.down

theorem prefix_291 : Prefix 12275 :=
  extendPrefix 12254 21 prefix_290 (by decide) windowCheck_291

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_292_lifted : PLift (checkWindow 12275 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_292 : checkWindow 12275 21 = true := windowCheck_292_lifted.down

theorem prefix_292 : Prefix 12296 :=
  extendPrefix 12275 21 prefix_291 (by decide) windowCheck_292

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_293_lifted : PLift (checkWindow 12296 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_293 : checkWindow 12296 21 = true := windowCheck_293_lifted.down

theorem prefix_293 : Prefix 12317 :=
  extendPrefix 12296 21 prefix_292 (by decide) windowCheck_293

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_294_lifted : PLift (checkWindow 12317 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_294 : checkWindow 12317 21 = true := windowCheck_294_lifted.down

theorem prefix_294 : Prefix 12338 :=
  extendPrefix 12317 21 prefix_293 (by decide) windowCheck_294

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_295_lifted : PLift (checkWindow 12338 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_295 : checkWindow 12338 21 = true := windowCheck_295_lifted.down

theorem prefix_295 : Prefix 12359 :=
  extendPrefix 12338 21 prefix_294 (by decide) windowCheck_295

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_296_lifted : PLift (checkWindow 12359 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_296 : checkWindow 12359 21 = true := windowCheck_296_lifted.down

theorem prefix_296 : Prefix 12380 :=
  extendPrefix 12359 21 prefix_295 (by decide) windowCheck_296

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_297_lifted : PLift (checkWindow 12380 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_297 : checkWindow 12380 21 = true := windowCheck_297_lifted.down

theorem prefix_297 : Prefix 12401 :=
  extendPrefix 12380 21 prefix_296 (by decide) windowCheck_297

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_298_lifted : PLift (checkWindow 12401 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_298 : checkWindow 12401 21 = true := windowCheck_298_lifted.down

theorem prefix_298 : Prefix 12422 :=
  extendPrefix 12401 21 prefix_297 (by decide) windowCheck_298

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_299_lifted : PLift (checkWindow 12422 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_299 : checkWindow 12422 21 = true := windowCheck_299_lifted.down

theorem prefix_299 : Prefix 12443 :=
  extendPrefix 12422 21 prefix_298 (by decide) windowCheck_299

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_300_lifted : PLift (checkWindow 12443 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_300 : checkWindow 12443 21 = true := windowCheck_300_lifted.down

theorem prefix_300 : Prefix 12464 :=
  extendPrefix 12443 21 prefix_299 (by decide) windowCheck_300

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_301_lifted : PLift (checkWindow 12464 21 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_301 : checkWindow 12464 21 = true := windowCheck_301_lifted.down

theorem prefix_301 : Prefix 12485 :=
  extendPrefix 12464 21 prefix_300 (by decide) windowCheck_301

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_302_lifted : PLift (checkWindow 12485 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_302 : checkWindow 12485 20 = true := windowCheck_302_lifted.down

theorem prefix_302 : Prefix 12505 :=
  extendPrefix 12485 20 prefix_301 (by decide) windowCheck_302

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_303_lifted : PLift (checkWindow 12505 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_303 : checkWindow 12505 20 = true := windowCheck_303_lifted.down

theorem prefix_303 : Prefix 12525 :=
  extendPrefix 12505 20 prefix_302 (by decide) windowCheck_303

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_304_lifted : PLift (checkWindow 12525 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_304 : checkWindow 12525 20 = true := windowCheck_304_lifted.down

theorem prefix_304 : Prefix 12545 :=
  extendPrefix 12525 20 prefix_303 (by decide) windowCheck_304

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_305_lifted : PLift (checkWindow 12545 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_305 : checkWindow 12545 20 = true := windowCheck_305_lifted.down

theorem prefix_305 : Prefix 12565 :=
  extendPrefix 12545 20 prefix_304 (by decide) windowCheck_305

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_306_lifted : PLift (checkWindow 12565 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_306 : checkWindow 12565 20 = true := windowCheck_306_lifted.down

theorem prefix_306 : Prefix 12585 :=
  extendPrefix 12565 20 prefix_305 (by decide) windowCheck_306

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_307_lifted : PLift (checkWindow 12585 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_307 : checkWindow 12585 20 = true := windowCheck_307_lifted.down

theorem prefix_307 : Prefix 12605 :=
  extendPrefix 12585 20 prefix_306 (by decide) windowCheck_307

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_308_lifted : PLift (checkWindow 12605 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_308 : checkWindow 12605 20 = true := windowCheck_308_lifted.down

theorem prefix_308 : Prefix 12625 :=
  extendPrefix 12605 20 prefix_307 (by decide) windowCheck_308

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_309_lifted : PLift (checkWindow 12625 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_309 : checkWindow 12625 20 = true := windowCheck_309_lifted.down

theorem prefix_309 : Prefix 12645 :=
  extendPrefix 12625 20 prefix_308 (by decide) windowCheck_309

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_310_lifted : PLift (checkWindow 12645 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_310 : checkWindow 12645 20 = true := windowCheck_310_lifted.down

theorem prefix_310 : Prefix 12665 :=
  extendPrefix 12645 20 prefix_309 (by decide) windowCheck_310

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_311_lifted : PLift (checkWindow 12665 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_311 : checkWindow 12665 20 = true := windowCheck_311_lifted.down

theorem prefix_311 : Prefix 12685 :=
  extendPrefix 12665 20 prefix_310 (by decide) windowCheck_311

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_312_lifted : PLift (checkWindow 12685 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_312 : checkWindow 12685 20 = true := windowCheck_312_lifted.down

theorem prefix_312 : Prefix 12705 :=
  extendPrefix 12685 20 prefix_311 (by decide) windowCheck_312

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_313_lifted : PLift (checkWindow 12705 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_313 : checkWindow 12705 20 = true := windowCheck_313_lifted.down

theorem prefix_313 : Prefix 12725 :=
  extendPrefix 12705 20 prefix_312 (by decide) windowCheck_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_314_lifted : PLift (checkWindow 12725 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_314 : checkWindow 12725 20 = true := windowCheck_314_lifted.down

theorem prefix_314 : Prefix 12745 :=
  extendPrefix 12725 20 prefix_313 (by decide) windowCheck_314

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_315_lifted : PLift (checkWindow 12745 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_315 : checkWindow 12745 20 = true := windowCheck_315_lifted.down

theorem prefix_315 : Prefix 12765 :=
  extendPrefix 12745 20 prefix_314 (by decide) windowCheck_315

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_316_lifted : PLift (checkWindow 12765 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_316 : checkWindow 12765 20 = true := windowCheck_316_lifted.down

theorem prefix_316 : Prefix 12785 :=
  extendPrefix 12765 20 prefix_315 (by decide) windowCheck_316

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_317_lifted : PLift (checkWindow 12785 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_317 : checkWindow 12785 20 = true := windowCheck_317_lifted.down

theorem prefix_317 : Prefix 12805 :=
  extendPrefix 12785 20 prefix_316 (by decide) windowCheck_317

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_318_lifted : PLift (checkWindow 12805 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_318 : checkWindow 12805 20 = true := windowCheck_318_lifted.down

theorem prefix_318 : Prefix 12825 :=
  extendPrefix 12805 20 prefix_317 (by decide) windowCheck_318

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_319_lifted : PLift (checkWindow 12825 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_319 : checkWindow 12825 20 = true := windowCheck_319_lifted.down

theorem prefix_319 : Prefix 12845 :=
  extendPrefix 12825 20 prefix_318 (by decide) windowCheck_319

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_320_lifted : PLift (checkWindow 12845 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_320 : checkWindow 12845 20 = true := windowCheck_320_lifted.down

theorem prefix_320 : Prefix 12865 :=
  extendPrefix 12845 20 prefix_319 (by decide) windowCheck_320

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_321_lifted : PLift (checkWindow 12865 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_321 : checkWindow 12865 20 = true := windowCheck_321_lifted.down

theorem prefix_321 : Prefix 12885 :=
  extendPrefix 12865 20 prefix_320 (by decide) windowCheck_321

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_322_lifted : PLift (checkWindow 12885 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_322 : checkWindow 12885 20 = true := windowCheck_322_lifted.down

theorem prefix_322 : Prefix 12905 :=
  extendPrefix 12885 20 prefix_321 (by decide) windowCheck_322

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_323_lifted : PLift (checkWindow 12905 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_323 : checkWindow 12905 20 = true := windowCheck_323_lifted.down

theorem prefix_323 : Prefix 12925 :=
  extendPrefix 12905 20 prefix_322 (by decide) windowCheck_323

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_324_lifted : PLift (checkWindow 12925 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_324 : checkWindow 12925 20 = true := windowCheck_324_lifted.down

theorem prefix_324 : Prefix 12945 :=
  extendPrefix 12925 20 prefix_323 (by decide) windowCheck_324

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_325_lifted : PLift (checkWindow 12945 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_325 : checkWindow 12945 20 = true := windowCheck_325_lifted.down

theorem prefix_325 : Prefix 12965 :=
  extendPrefix 12945 20 prefix_324 (by decide) windowCheck_325

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_326_lifted : PLift (checkWindow 12965 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_326 : checkWindow 12965 20 = true := windowCheck_326_lifted.down

theorem prefix_326 : Prefix 12985 :=
  extendPrefix 12965 20 prefix_325 (by decide) windowCheck_326

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_327_lifted : PLift (checkWindow 12985 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_327 : checkWindow 12985 20 = true := windowCheck_327_lifted.down

theorem prefix_327 : Prefix 13005 :=
  extendPrefix 12985 20 prefix_326 (by decide) windowCheck_327

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_328_lifted : PLift (checkWindow 13005 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_328 : checkWindow 13005 20 = true := windowCheck_328_lifted.down

theorem prefix_328 : Prefix 13025 :=
  extendPrefix 13005 20 prefix_327 (by decide) windowCheck_328

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_329_lifted : PLift (checkWindow 13025 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_329 : checkWindow 13025 20 = true := windowCheck_329_lifted.down

theorem prefix_329 : Prefix 13045 :=
  extendPrefix 13025 20 prefix_328 (by decide) windowCheck_329

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_330_lifted : PLift (checkWindow 13045 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_330 : checkWindow 13045 20 = true := windowCheck_330_lifted.down

theorem prefix_330 : Prefix 13065 :=
  extendPrefix 13045 20 prefix_329 (by decide) windowCheck_330

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_331_lifted : PLift (checkWindow 13065 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_331 : checkWindow 13065 20 = true := windowCheck_331_lifted.down

theorem prefix_331 : Prefix 13085 :=
  extendPrefix 13065 20 prefix_330 (by decide) windowCheck_331

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_332_lifted : PLift (checkWindow 13085 20 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_332 : checkWindow 13085 20 = true := windowCheck_332_lifted.down

theorem prefix_332 : Prefix 13105 :=
  extendPrefix 13085 20 prefix_331 (by decide) windowCheck_332

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_333_lifted : PLift (checkWindow 13105 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_333 : checkWindow 13105 19 = true := windowCheck_333_lifted.down

theorem prefix_333 : Prefix 13124 :=
  extendPrefix 13105 19 prefix_332 (by decide) windowCheck_333

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_334_lifted : PLift (checkWindow 13124 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_334 : checkWindow 13124 19 = true := windowCheck_334_lifted.down

theorem prefix_334 : Prefix 13143 :=
  extendPrefix 13124 19 prefix_333 (by decide) windowCheck_334

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_335_lifted : PLift (checkWindow 13143 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_335 : checkWindow 13143 19 = true := windowCheck_335_lifted.down

theorem prefix_335 : Prefix 13162 :=
  extendPrefix 13143 19 prefix_334 (by decide) windowCheck_335

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_336_lifted : PLift (checkWindow 13162 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_336 : checkWindow 13162 19 = true := windowCheck_336_lifted.down

theorem prefix_336 : Prefix 13181 :=
  extendPrefix 13162 19 prefix_335 (by decide) windowCheck_336

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_337_lifted : PLift (checkWindow 13181 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_337 : checkWindow 13181 19 = true := windowCheck_337_lifted.down

theorem prefix_337 : Prefix 13200 :=
  extendPrefix 13181 19 prefix_336 (by decide) windowCheck_337

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_338_lifted : PLift (checkWindow 13200 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_338 : checkWindow 13200 19 = true := windowCheck_338_lifted.down

theorem prefix_338 : Prefix 13219 :=
  extendPrefix 13200 19 prefix_337 (by decide) windowCheck_338

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_339_lifted : PLift (checkWindow 13219 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_339 : checkWindow 13219 19 = true := windowCheck_339_lifted.down

theorem prefix_339 : Prefix 13238 :=
  extendPrefix 13219 19 prefix_338 (by decide) windowCheck_339

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_340_lifted : PLift (checkWindow 13238 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_340 : checkWindow 13238 19 = true := windowCheck_340_lifted.down

theorem prefix_340 : Prefix 13257 :=
  extendPrefix 13238 19 prefix_339 (by decide) windowCheck_340

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_341_lifted : PLift (checkWindow 13257 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_341 : checkWindow 13257 19 = true := windowCheck_341_lifted.down

theorem prefix_341 : Prefix 13276 :=
  extendPrefix 13257 19 prefix_340 (by decide) windowCheck_341

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_342_lifted : PLift (checkWindow 13276 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_342 : checkWindow 13276 19 = true := windowCheck_342_lifted.down

theorem prefix_342 : Prefix 13295 :=
  extendPrefix 13276 19 prefix_341 (by decide) windowCheck_342

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_343_lifted : PLift (checkWindow 13295 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_343 : checkWindow 13295 19 = true := windowCheck_343_lifted.down

theorem prefix_343 : Prefix 13314 :=
  extendPrefix 13295 19 prefix_342 (by decide) windowCheck_343

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_344_lifted : PLift (checkWindow 13314 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_344 : checkWindow 13314 19 = true := windowCheck_344_lifted.down

theorem prefix_344 : Prefix 13333 :=
  extendPrefix 13314 19 prefix_343 (by decide) windowCheck_344

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_345_lifted : PLift (checkWindow 13333 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_345 : checkWindow 13333 19 = true := windowCheck_345_lifted.down

theorem prefix_345 : Prefix 13352 :=
  extendPrefix 13333 19 prefix_344 (by decide) windowCheck_345

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_346_lifted : PLift (checkWindow 13352 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_346 : checkWindow 13352 19 = true := windowCheck_346_lifted.down

theorem prefix_346 : Prefix 13371 :=
  extendPrefix 13352 19 prefix_345 (by decide) windowCheck_346

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_347_lifted : PLift (checkWindow 13371 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_347 : checkWindow 13371 19 = true := windowCheck_347_lifted.down

theorem prefix_347 : Prefix 13390 :=
  extendPrefix 13371 19 prefix_346 (by decide) windowCheck_347

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_348_lifted : PLift (checkWindow 13390 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_348 : checkWindow 13390 19 = true := windowCheck_348_lifted.down

theorem prefix_348 : Prefix 13409 :=
  extendPrefix 13390 19 prefix_347 (by decide) windowCheck_348

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_349_lifted : PLift (checkWindow 13409 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_349 : checkWindow 13409 19 = true := windowCheck_349_lifted.down

theorem prefix_349 : Prefix 13428 :=
  extendPrefix 13409 19 prefix_348 (by decide) windowCheck_349

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_350_lifted : PLift (checkWindow 13428 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_350 : checkWindow 13428 19 = true := windowCheck_350_lifted.down

theorem prefix_350 : Prefix 13447 :=
  extendPrefix 13428 19 prefix_349 (by decide) windowCheck_350

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_351_lifted : PLift (checkWindow 13447 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_351 : checkWindow 13447 19 = true := windowCheck_351_lifted.down

theorem prefix_351 : Prefix 13466 :=
  extendPrefix 13447 19 prefix_350 (by decide) windowCheck_351

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_352_lifted : PLift (checkWindow 13466 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_352 : checkWindow 13466 19 = true := windowCheck_352_lifted.down

theorem prefix_352 : Prefix 13485 :=
  extendPrefix 13466 19 prefix_351 (by decide) windowCheck_352

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_353_lifted : PLift (checkWindow 13485 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_353 : checkWindow 13485 19 = true := windowCheck_353_lifted.down

theorem prefix_353 : Prefix 13504 :=
  extendPrefix 13485 19 prefix_352 (by decide) windowCheck_353

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_354_lifted : PLift (checkWindow 13504 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_354 : checkWindow 13504 19 = true := windowCheck_354_lifted.down

theorem prefix_354 : Prefix 13523 :=
  extendPrefix 13504 19 prefix_353 (by decide) windowCheck_354

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_355_lifted : PLift (checkWindow 13523 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_355 : checkWindow 13523 19 = true := windowCheck_355_lifted.down

theorem prefix_355 : Prefix 13542 :=
  extendPrefix 13523 19 prefix_354 (by decide) windowCheck_355

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_356_lifted : PLift (checkWindow 13542 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_356 : checkWindow 13542 19 = true := windowCheck_356_lifted.down

theorem prefix_356 : Prefix 13561 :=
  extendPrefix 13542 19 prefix_355 (by decide) windowCheck_356

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_357_lifted : PLift (checkWindow 13561 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_357 : checkWindow 13561 19 = true := windowCheck_357_lifted.down

theorem prefix_357 : Prefix 13580 :=
  extendPrefix 13561 19 prefix_356 (by decide) windowCheck_357

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_358_lifted : PLift (checkWindow 13580 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_358 : checkWindow 13580 19 = true := windowCheck_358_lifted.down

theorem prefix_358 : Prefix 13599 :=
  extendPrefix 13580 19 prefix_357 (by decide) windowCheck_358

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_359_lifted : PLift (checkWindow 13599 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_359 : checkWindow 13599 19 = true := windowCheck_359_lifted.down

theorem prefix_359 : Prefix 13618 :=
  extendPrefix 13599 19 prefix_358 (by decide) windowCheck_359

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_360_lifted : PLift (checkWindow 13618 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_360 : checkWindow 13618 19 = true := windowCheck_360_lifted.down

theorem prefix_360 : Prefix 13637 :=
  extendPrefix 13618 19 prefix_359 (by decide) windowCheck_360

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_361_lifted : PLift (checkWindow 13637 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_361 : checkWindow 13637 19 = true := windowCheck_361_lifted.down

theorem prefix_361 : Prefix 13656 :=
  extendPrefix 13637 19 prefix_360 (by decide) windowCheck_361

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_362_lifted : PLift (checkWindow 13656 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_362 : checkWindow 13656 19 = true := windowCheck_362_lifted.down

theorem prefix_362 : Prefix 13675 :=
  extendPrefix 13656 19 prefix_361 (by decide) windowCheck_362

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_363_lifted : PLift (checkWindow 13675 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_363 : checkWindow 13675 19 = true := windowCheck_363_lifted.down

theorem prefix_363 : Prefix 13694 :=
  extendPrefix 13675 19 prefix_362 (by decide) windowCheck_363

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_364_lifted : PLift (checkWindow 13694 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_364 : checkWindow 13694 19 = true := windowCheck_364_lifted.down

theorem prefix_364 : Prefix 13713 :=
  extendPrefix 13694 19 prefix_363 (by decide) windowCheck_364

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_365_lifted : PLift (checkWindow 13713 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_365 : checkWindow 13713 19 = true := windowCheck_365_lifted.down

theorem prefix_365 : Prefix 13732 :=
  extendPrefix 13713 19 prefix_364 (by decide) windowCheck_365

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_366_lifted : PLift (checkWindow 13732 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_366 : checkWindow 13732 19 = true := windowCheck_366_lifted.down

theorem prefix_366 : Prefix 13751 :=
  extendPrefix 13732 19 prefix_365 (by decide) windowCheck_366

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_367_lifted : PLift (checkWindow 13751 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_367 : checkWindow 13751 19 = true := windowCheck_367_lifted.down

theorem prefix_367 : Prefix 13770 :=
  extendPrefix 13751 19 prefix_366 (by decide) windowCheck_367

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_368_lifted : PLift (checkWindow 13770 19 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_368 : checkWindow 13770 19 = true := windowCheck_368_lifted.down

theorem prefix_368 : Prefix 13789 :=
  extendPrefix 13770 19 prefix_367 (by decide) windowCheck_368

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_369_lifted : PLift (checkWindow 13789 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_369 : checkWindow 13789 18 = true := windowCheck_369_lifted.down

theorem prefix_369 : Prefix 13807 :=
  extendPrefix 13789 18 prefix_368 (by decide) windowCheck_369

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_370_lifted : PLift (checkWindow 13807 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_370 : checkWindow 13807 18 = true := windowCheck_370_lifted.down

theorem prefix_370 : Prefix 13825 :=
  extendPrefix 13807 18 prefix_369 (by decide) windowCheck_370

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_371_lifted : PLift (checkWindow 13825 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_371 : checkWindow 13825 18 = true := windowCheck_371_lifted.down

theorem prefix_371 : Prefix 13843 :=
  extendPrefix 13825 18 prefix_370 (by decide) windowCheck_371

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_372_lifted : PLift (checkWindow 13843 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_372 : checkWindow 13843 18 = true := windowCheck_372_lifted.down

theorem prefix_372 : Prefix 13861 :=
  extendPrefix 13843 18 prefix_371 (by decide) windowCheck_372

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_373_lifted : PLift (checkWindow 13861 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_373 : checkWindow 13861 18 = true := windowCheck_373_lifted.down

theorem prefix_373 : Prefix 13879 :=
  extendPrefix 13861 18 prefix_372 (by decide) windowCheck_373

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_374_lifted : PLift (checkWindow 13879 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_374 : checkWindow 13879 18 = true := windowCheck_374_lifted.down

theorem prefix_374 : Prefix 13897 :=
  extendPrefix 13879 18 prefix_373 (by decide) windowCheck_374

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_375_lifted : PLift (checkWindow 13897 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_375 : checkWindow 13897 18 = true := windowCheck_375_lifted.down

theorem prefix_375 : Prefix 13915 :=
  extendPrefix 13897 18 prefix_374 (by decide) windowCheck_375

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_376_lifted : PLift (checkWindow 13915 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_376 : checkWindow 13915 18 = true := windowCheck_376_lifted.down

theorem prefix_376 : Prefix 13933 :=
  extendPrefix 13915 18 prefix_375 (by decide) windowCheck_376

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_377_lifted : PLift (checkWindow 13933 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_377 : checkWindow 13933 18 = true := windowCheck_377_lifted.down

theorem prefix_377 : Prefix 13951 :=
  extendPrefix 13933 18 prefix_376 (by decide) windowCheck_377

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_378_lifted : PLift (checkWindow 13951 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_378 : checkWindow 13951 18 = true := windowCheck_378_lifted.down

theorem prefix_378 : Prefix 13969 :=
  extendPrefix 13951 18 prefix_377 (by decide) windowCheck_378

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_379_lifted : PLift (checkWindow 13969 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_379 : checkWindow 13969 18 = true := windowCheck_379_lifted.down

theorem prefix_379 : Prefix 13987 :=
  extendPrefix 13969 18 prefix_378 (by decide) windowCheck_379

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_380_lifted : PLift (checkWindow 13987 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_380 : checkWindow 13987 18 = true := windowCheck_380_lifted.down

theorem prefix_380 : Prefix 14005 :=
  extendPrefix 13987 18 prefix_379 (by decide) windowCheck_380

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_381_lifted : PLift (checkWindow 14005 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_381 : checkWindow 14005 18 = true := windowCheck_381_lifted.down

theorem prefix_381 : Prefix 14023 :=
  extendPrefix 14005 18 prefix_380 (by decide) windowCheck_381

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_382_lifted : PLift (checkWindow 14023 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_382 : checkWindow 14023 18 = true := windowCheck_382_lifted.down

theorem prefix_382 : Prefix 14041 :=
  extendPrefix 14023 18 prefix_381 (by decide) windowCheck_382

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_383_lifted : PLift (checkWindow 14041 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_383 : checkWindow 14041 18 = true := windowCheck_383_lifted.down

theorem prefix_383 : Prefix 14059 :=
  extendPrefix 14041 18 prefix_382 (by decide) windowCheck_383

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_384_lifted : PLift (checkWindow 14059 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_384 : checkWindow 14059 18 = true := windowCheck_384_lifted.down

theorem prefix_384 : Prefix 14077 :=
  extendPrefix 14059 18 prefix_383 (by decide) windowCheck_384

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_385_lifted : PLift (checkWindow 14077 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_385 : checkWindow 14077 18 = true := windowCheck_385_lifted.down

theorem prefix_385 : Prefix 14095 :=
  extendPrefix 14077 18 prefix_384 (by decide) windowCheck_385

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_386_lifted : PLift (checkWindow 14095 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_386 : checkWindow 14095 18 = true := windowCheck_386_lifted.down

theorem prefix_386 : Prefix 14113 :=
  extendPrefix 14095 18 prefix_385 (by decide) windowCheck_386

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_387_lifted : PLift (checkWindow 14113 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_387 : checkWindow 14113 18 = true := windowCheck_387_lifted.down

theorem prefix_387 : Prefix 14131 :=
  extendPrefix 14113 18 prefix_386 (by decide) windowCheck_387

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_388_lifted : PLift (checkWindow 14131 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_388 : checkWindow 14131 18 = true := windowCheck_388_lifted.down

theorem prefix_388 : Prefix 14149 :=
  extendPrefix 14131 18 prefix_387 (by decide) windowCheck_388

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_389_lifted : PLift (checkWindow 14149 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_389 : checkWindow 14149 18 = true := windowCheck_389_lifted.down

theorem prefix_389 : Prefix 14167 :=
  extendPrefix 14149 18 prefix_388 (by decide) windowCheck_389

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_390_lifted : PLift (checkWindow 14167 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_390 : checkWindow 14167 18 = true := windowCheck_390_lifted.down

theorem prefix_390 : Prefix 14185 :=
  extendPrefix 14167 18 prefix_389 (by decide) windowCheck_390

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_391_lifted : PLift (checkWindow 14185 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_391 : checkWindow 14185 18 = true := windowCheck_391_lifted.down

theorem prefix_391 : Prefix 14203 :=
  extendPrefix 14185 18 prefix_390 (by decide) windowCheck_391

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_392_lifted : PLift (checkWindow 14203 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_392 : checkWindow 14203 18 = true := windowCheck_392_lifted.down

theorem prefix_392 : Prefix 14221 :=
  extendPrefix 14203 18 prefix_391 (by decide) windowCheck_392

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_393_lifted : PLift (checkWindow 14221 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_393 : checkWindow 14221 18 = true := windowCheck_393_lifted.down

theorem prefix_393 : Prefix 14239 :=
  extendPrefix 14221 18 prefix_392 (by decide) windowCheck_393

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_394_lifted : PLift (checkWindow 14239 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_394 : checkWindow 14239 18 = true := windowCheck_394_lifted.down

theorem prefix_394 : Prefix 14257 :=
  extendPrefix 14239 18 prefix_393 (by decide) windowCheck_394

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_395_lifted : PLift (checkWindow 14257 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_395 : checkWindow 14257 18 = true := windowCheck_395_lifted.down

theorem prefix_395 : Prefix 14275 :=
  extendPrefix 14257 18 prefix_394 (by decide) windowCheck_395

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_396_lifted : PLift (checkWindow 14275 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_396 : checkWindow 14275 18 = true := windowCheck_396_lifted.down

theorem prefix_396 : Prefix 14293 :=
  extendPrefix 14275 18 prefix_395 (by decide) windowCheck_396

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_397_lifted : PLift (checkWindow 14293 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_397 : checkWindow 14293 18 = true := windowCheck_397_lifted.down

theorem prefix_397 : Prefix 14311 :=
  extendPrefix 14293 18 prefix_396 (by decide) windowCheck_397

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_398_lifted : PLift (checkWindow 14311 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_398 : checkWindow 14311 18 = true := windowCheck_398_lifted.down

theorem prefix_398 : Prefix 14329 :=
  extendPrefix 14311 18 prefix_397 (by decide) windowCheck_398

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_399_lifted : PLift (checkWindow 14329 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_399 : checkWindow 14329 18 = true := windowCheck_399_lifted.down

theorem prefix_399 : Prefix 14347 :=
  extendPrefix 14329 18 prefix_398 (by decide) windowCheck_399

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_400_lifted : PLift (checkWindow 14347 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_400 : checkWindow 14347 18 = true := windowCheck_400_lifted.down

theorem prefix_400 : Prefix 14365 :=
  extendPrefix 14347 18 prefix_399 (by decide) windowCheck_400

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_401_lifted : PLift (checkWindow 14365 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_401 : checkWindow 14365 18 = true := windowCheck_401_lifted.down

theorem prefix_401 : Prefix 14383 :=
  extendPrefix 14365 18 prefix_400 (by decide) windowCheck_401

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_402_lifted : PLift (checkWindow 14383 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_402 : checkWindow 14383 18 = true := windowCheck_402_lifted.down

theorem prefix_402 : Prefix 14401 :=
  extendPrefix 14383 18 prefix_401 (by decide) windowCheck_402

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_403_lifted : PLift (checkWindow 14401 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_403 : checkWindow 14401 18 = true := windowCheck_403_lifted.down

theorem prefix_403 : Prefix 14419 :=
  extendPrefix 14401 18 prefix_402 (by decide) windowCheck_403

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_404_lifted : PLift (checkWindow 14419 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_404 : checkWindow 14419 18 = true := windowCheck_404_lifted.down

theorem prefix_404 : Prefix 14437 :=
  extendPrefix 14419 18 prefix_403 (by decide) windowCheck_404

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_405_lifted : PLift (checkWindow 14437 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_405 : checkWindow 14437 18 = true := windowCheck_405_lifted.down

theorem prefix_405 : Prefix 14455 :=
  extendPrefix 14437 18 prefix_404 (by decide) windowCheck_405

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_406_lifted : PLift (checkWindow 14455 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_406 : checkWindow 14455 18 = true := windowCheck_406_lifted.down

theorem prefix_406 : Prefix 14473 :=
  extendPrefix 14455 18 prefix_405 (by decide) windowCheck_406

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_407_lifted : PLift (checkWindow 14473 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_407 : checkWindow 14473 18 = true := windowCheck_407_lifted.down

theorem prefix_407 : Prefix 14491 :=
  extendPrefix 14473 18 prefix_406 (by decide) windowCheck_407

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_408_lifted : PLift (checkWindow 14491 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_408 : checkWindow 14491 18 = true := windowCheck_408_lifted.down

theorem prefix_408 : Prefix 14509 :=
  extendPrefix 14491 18 prefix_407 (by decide) windowCheck_408

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_409_lifted : PLift (checkWindow 14509 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_409 : checkWindow 14509 18 = true := windowCheck_409_lifted.down

theorem prefix_409 : Prefix 14527 :=
  extendPrefix 14509 18 prefix_408 (by decide) windowCheck_409

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_410_lifted : PLift (checkWindow 14527 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_410 : checkWindow 14527 18 = true := windowCheck_410_lifted.down

theorem prefix_410 : Prefix 14545 :=
  extendPrefix 14527 18 prefix_409 (by decide) windowCheck_410

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_411_lifted : PLift (checkWindow 14545 18 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_411 : checkWindow 14545 18 = true := windowCheck_411_lifted.down

theorem prefix_411 : Prefix 14563 :=
  extendPrefix 14545 18 prefix_410 (by decide) windowCheck_411

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_412_lifted : PLift (checkWindow 14563 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_412 : checkWindow 14563 17 = true := windowCheck_412_lifted.down

theorem prefix_412 : Prefix 14580 :=
  extendPrefix 14563 17 prefix_411 (by decide) windowCheck_412

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_413_lifted : PLift (checkWindow 14580 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_413 : checkWindow 14580 17 = true := windowCheck_413_lifted.down

theorem prefix_413 : Prefix 14597 :=
  extendPrefix 14580 17 prefix_412 (by decide) windowCheck_413

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_414_lifted : PLift (checkWindow 14597 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_414 : checkWindow 14597 17 = true := windowCheck_414_lifted.down

theorem prefix_414 : Prefix 14614 :=
  extendPrefix 14597 17 prefix_413 (by decide) windowCheck_414

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_415_lifted : PLift (checkWindow 14614 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_415 : checkWindow 14614 17 = true := windowCheck_415_lifted.down

theorem prefix_415 : Prefix 14631 :=
  extendPrefix 14614 17 prefix_414 (by decide) windowCheck_415

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_416_lifted : PLift (checkWindow 14631 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_416 : checkWindow 14631 17 = true := windowCheck_416_lifted.down

theorem prefix_416 : Prefix 14648 :=
  extendPrefix 14631 17 prefix_415 (by decide) windowCheck_416

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_417_lifted : PLift (checkWindow 14648 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_417 : checkWindow 14648 17 = true := windowCheck_417_lifted.down

theorem prefix_417 : Prefix 14665 :=
  extendPrefix 14648 17 prefix_416 (by decide) windowCheck_417

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_418_lifted : PLift (checkWindow 14665 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_418 : checkWindow 14665 17 = true := windowCheck_418_lifted.down

theorem prefix_418 : Prefix 14682 :=
  extendPrefix 14665 17 prefix_417 (by decide) windowCheck_418

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_419_lifted : PLift (checkWindow 14682 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_419 : checkWindow 14682 17 = true := windowCheck_419_lifted.down

theorem prefix_419 : Prefix 14699 :=
  extendPrefix 14682 17 prefix_418 (by decide) windowCheck_419

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_420_lifted : PLift (checkWindow 14699 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_420 : checkWindow 14699 17 = true := windowCheck_420_lifted.down

theorem prefix_420 : Prefix 14716 :=
  extendPrefix 14699 17 prefix_419 (by decide) windowCheck_420

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_421_lifted : PLift (checkWindow 14716 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_421 : checkWindow 14716 17 = true := windowCheck_421_lifted.down

theorem prefix_421 : Prefix 14733 :=
  extendPrefix 14716 17 prefix_420 (by decide) windowCheck_421

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_422_lifted : PLift (checkWindow 14733 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_422 : checkWindow 14733 17 = true := windowCheck_422_lifted.down

theorem prefix_422 : Prefix 14750 :=
  extendPrefix 14733 17 prefix_421 (by decide) windowCheck_422

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_423_lifted : PLift (checkWindow 14750 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_423 : checkWindow 14750 17 = true := windowCheck_423_lifted.down

theorem prefix_423 : Prefix 14767 :=
  extendPrefix 14750 17 prefix_422 (by decide) windowCheck_423

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_424_lifted : PLift (checkWindow 14767 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_424 : checkWindow 14767 17 = true := windowCheck_424_lifted.down

theorem prefix_424 : Prefix 14784 :=
  extendPrefix 14767 17 prefix_423 (by decide) windowCheck_424

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_425_lifted : PLift (checkWindow 14784 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_425 : checkWindow 14784 17 = true := windowCheck_425_lifted.down

theorem prefix_425 : Prefix 14801 :=
  extendPrefix 14784 17 prefix_424 (by decide) windowCheck_425

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_426_lifted : PLift (checkWindow 14801 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_426 : checkWindow 14801 17 = true := windowCheck_426_lifted.down

theorem prefix_426 : Prefix 14818 :=
  extendPrefix 14801 17 prefix_425 (by decide) windowCheck_426

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_427_lifted : PLift (checkWindow 14818 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_427 : checkWindow 14818 17 = true := windowCheck_427_lifted.down

theorem prefix_427 : Prefix 14835 :=
  extendPrefix 14818 17 prefix_426 (by decide) windowCheck_427

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_428_lifted : PLift (checkWindow 14835 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_428 : checkWindow 14835 17 = true := windowCheck_428_lifted.down

theorem prefix_428 : Prefix 14852 :=
  extendPrefix 14835 17 prefix_427 (by decide) windowCheck_428

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_429_lifted : PLift (checkWindow 14852 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_429 : checkWindow 14852 17 = true := windowCheck_429_lifted.down

theorem prefix_429 : Prefix 14869 :=
  extendPrefix 14852 17 prefix_428 (by decide) windowCheck_429

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_430_lifted : PLift (checkWindow 14869 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_430 : checkWindow 14869 17 = true := windowCheck_430_lifted.down

theorem prefix_430 : Prefix 14886 :=
  extendPrefix 14869 17 prefix_429 (by decide) windowCheck_430

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_431_lifted : PLift (checkWindow 14886 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_431 : checkWindow 14886 17 = true := windowCheck_431_lifted.down

theorem prefix_431 : Prefix 14903 :=
  extendPrefix 14886 17 prefix_430 (by decide) windowCheck_431

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_432_lifted : PLift (checkWindow 14903 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_432 : checkWindow 14903 17 = true := windowCheck_432_lifted.down

theorem prefix_432 : Prefix 14920 :=
  extendPrefix 14903 17 prefix_431 (by decide) windowCheck_432

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_433_lifted : PLift (checkWindow 14920 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_433 : checkWindow 14920 17 = true := windowCheck_433_lifted.down

theorem prefix_433 : Prefix 14937 :=
  extendPrefix 14920 17 prefix_432 (by decide) windowCheck_433

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_434_lifted : PLift (checkWindow 14937 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_434 : checkWindow 14937 17 = true := windowCheck_434_lifted.down

theorem prefix_434 : Prefix 14954 :=
  extendPrefix 14937 17 prefix_433 (by decide) windowCheck_434

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_435_lifted : PLift (checkWindow 14954 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_435 : checkWindow 14954 17 = true := windowCheck_435_lifted.down

theorem prefix_435 : Prefix 14971 :=
  extendPrefix 14954 17 prefix_434 (by decide) windowCheck_435

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_436_lifted : PLift (checkWindow 14971 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_436 : checkWindow 14971 17 = true := windowCheck_436_lifted.down

theorem prefix_436 : Prefix 14988 :=
  extendPrefix 14971 17 prefix_435 (by decide) windowCheck_436

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_437_lifted : PLift (checkWindow 14988 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_437 : checkWindow 14988 17 = true := windowCheck_437_lifted.down

theorem prefix_437 : Prefix 15005 :=
  extendPrefix 14988 17 prefix_436 (by decide) windowCheck_437

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_438_lifted : PLift (checkWindow 15005 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_438 : checkWindow 15005 17 = true := windowCheck_438_lifted.down

theorem prefix_438 : Prefix 15022 :=
  extendPrefix 15005 17 prefix_437 (by decide) windowCheck_438

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_439_lifted : PLift (checkWindow 15022 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_439 : checkWindow 15022 17 = true := windowCheck_439_lifted.down

theorem prefix_439 : Prefix 15039 :=
  extendPrefix 15022 17 prefix_438 (by decide) windowCheck_439

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_440_lifted : PLift (checkWindow 15039 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_440 : checkWindow 15039 17 = true := windowCheck_440_lifted.down

theorem prefix_440 : Prefix 15056 :=
  extendPrefix 15039 17 prefix_439 (by decide) windowCheck_440

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_441_lifted : PLift (checkWindow 15056 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_441 : checkWindow 15056 17 = true := windowCheck_441_lifted.down

theorem prefix_441 : Prefix 15073 :=
  extendPrefix 15056 17 prefix_440 (by decide) windowCheck_441

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_442_lifted : PLift (checkWindow 15073 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_442 : checkWindow 15073 17 = true := windowCheck_442_lifted.down

theorem prefix_442 : Prefix 15090 :=
  extendPrefix 15073 17 prefix_441 (by decide) windowCheck_442

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_443_lifted : PLift (checkWindow 15090 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_443 : checkWindow 15090 17 = true := windowCheck_443_lifted.down

theorem prefix_443 : Prefix 15107 :=
  extendPrefix 15090 17 prefix_442 (by decide) windowCheck_443

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_444_lifted : PLift (checkWindow 15107 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_444 : checkWindow 15107 17 = true := windowCheck_444_lifted.down

theorem prefix_444 : Prefix 15124 :=
  extendPrefix 15107 17 prefix_443 (by decide) windowCheck_444

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_445_lifted : PLift (checkWindow 15124 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_445 : checkWindow 15124 17 = true := windowCheck_445_lifted.down

theorem prefix_445 : Prefix 15141 :=
  extendPrefix 15124 17 prefix_444 (by decide) windowCheck_445

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_446_lifted : PLift (checkWindow 15141 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_446 : checkWindow 15141 17 = true := windowCheck_446_lifted.down

theorem prefix_446 : Prefix 15158 :=
  extendPrefix 15141 17 prefix_445 (by decide) windowCheck_446

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_447_lifted : PLift (checkWindow 15158 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_447 : checkWindow 15158 17 = true := windowCheck_447_lifted.down

theorem prefix_447 : Prefix 15175 :=
  extendPrefix 15158 17 prefix_446 (by decide) windowCheck_447

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_448_lifted : PLift (checkWindow 15175 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_448 : checkWindow 15175 17 = true := windowCheck_448_lifted.down

theorem prefix_448 : Prefix 15192 :=
  extendPrefix 15175 17 prefix_447 (by decide) windowCheck_448

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_449_lifted : PLift (checkWindow 15192 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_449 : checkWindow 15192 17 = true := windowCheck_449_lifted.down

theorem prefix_449 : Prefix 15209 :=
  extendPrefix 15192 17 prefix_448 (by decide) windowCheck_449

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_450_lifted : PLift (checkWindow 15209 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_450 : checkWindow 15209 17 = true := windowCheck_450_lifted.down

theorem prefix_450 : Prefix 15226 :=
  extendPrefix 15209 17 prefix_449 (by decide) windowCheck_450

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_451_lifted : PLift (checkWindow 15226 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_451 : checkWindow 15226 17 = true := windowCheck_451_lifted.down

theorem prefix_451 : Prefix 15243 :=
  extendPrefix 15226 17 prefix_450 (by decide) windowCheck_451

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_452_lifted : PLift (checkWindow 15243 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_452 : checkWindow 15243 17 = true := windowCheck_452_lifted.down

theorem prefix_452 : Prefix 15260 :=
  extendPrefix 15243 17 prefix_451 (by decide) windowCheck_452

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_453_lifted : PLift (checkWindow 15260 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_453 : checkWindow 15260 17 = true := windowCheck_453_lifted.down

theorem prefix_453 : Prefix 15277 :=
  extendPrefix 15260 17 prefix_452 (by decide) windowCheck_453

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_454_lifted : PLift (checkWindow 15277 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_454 : checkWindow 15277 17 = true := windowCheck_454_lifted.down

theorem prefix_454 : Prefix 15294 :=
  extendPrefix 15277 17 prefix_453 (by decide) windowCheck_454

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_455_lifted : PLift (checkWindow 15294 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_455 : checkWindow 15294 17 = true := windowCheck_455_lifted.down

theorem prefix_455 : Prefix 15311 :=
  extendPrefix 15294 17 prefix_454 (by decide) windowCheck_455

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_456_lifted : PLift (checkWindow 15311 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_456 : checkWindow 15311 17 = true := windowCheck_456_lifted.down

theorem prefix_456 : Prefix 15328 :=
  extendPrefix 15311 17 prefix_455 (by decide) windowCheck_456

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_457_lifted : PLift (checkWindow 15328 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_457 : checkWindow 15328 17 = true := windowCheck_457_lifted.down

theorem prefix_457 : Prefix 15345 :=
  extendPrefix 15328 17 prefix_456 (by decide) windowCheck_457

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_458_lifted : PLift (checkWindow 15345 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_458 : checkWindow 15345 17 = true := windowCheck_458_lifted.down

theorem prefix_458 : Prefix 15362 :=
  extendPrefix 15345 17 prefix_457 (by decide) windowCheck_458

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_459_lifted : PLift (checkWindow 15362 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_459 : checkWindow 15362 17 = true := windowCheck_459_lifted.down

theorem prefix_459 : Prefix 15379 :=
  extendPrefix 15362 17 prefix_458 (by decide) windowCheck_459

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_460_lifted : PLift (checkWindow 15379 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_460 : checkWindow 15379 17 = true := windowCheck_460_lifted.down

theorem prefix_460 : Prefix 15396 :=
  extendPrefix 15379 17 prefix_459 (by decide) windowCheck_460

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_461_lifted : PLift (checkWindow 15396 17 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_461 : checkWindow 15396 17 = true := windowCheck_461_lifted.down

theorem prefix_461 : Prefix 15413 :=
  extendPrefix 15396 17 prefix_460 (by decide) windowCheck_461

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_462_lifted : PLift (checkWindow 15413 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_462 : checkWindow 15413 16 = true := windowCheck_462_lifted.down

theorem prefix_462 : Prefix 15429 :=
  extendPrefix 15413 16 prefix_461 (by decide) windowCheck_462

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_463_lifted : PLift (checkWindow 15429 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_463 : checkWindow 15429 16 = true := windowCheck_463_lifted.down

theorem prefix_463 : Prefix 15445 :=
  extendPrefix 15429 16 prefix_462 (by decide) windowCheck_463

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_464_lifted : PLift (checkWindow 15445 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_464 : checkWindow 15445 16 = true := windowCheck_464_lifted.down

theorem prefix_464 : Prefix 15461 :=
  extendPrefix 15445 16 prefix_463 (by decide) windowCheck_464

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_465_lifted : PLift (checkWindow 15461 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_465 : checkWindow 15461 16 = true := windowCheck_465_lifted.down

theorem prefix_465 : Prefix 15477 :=
  extendPrefix 15461 16 prefix_464 (by decide) windowCheck_465

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_466_lifted : PLift (checkWindow 15477 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_466 : checkWindow 15477 16 = true := windowCheck_466_lifted.down

theorem prefix_466 : Prefix 15493 :=
  extendPrefix 15477 16 prefix_465 (by decide) windowCheck_466

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_467_lifted : PLift (checkWindow 15493 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_467 : checkWindow 15493 16 = true := windowCheck_467_lifted.down

theorem prefix_467 : Prefix 15509 :=
  extendPrefix 15493 16 prefix_466 (by decide) windowCheck_467

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_468_lifted : PLift (checkWindow 15509 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_468 : checkWindow 15509 16 = true := windowCheck_468_lifted.down

theorem prefix_468 : Prefix 15525 :=
  extendPrefix 15509 16 prefix_467 (by decide) windowCheck_468

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_469_lifted : PLift (checkWindow 15525 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_469 : checkWindow 15525 16 = true := windowCheck_469_lifted.down

theorem prefix_469 : Prefix 15541 :=
  extendPrefix 15525 16 prefix_468 (by decide) windowCheck_469

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_470_lifted : PLift (checkWindow 15541 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_470 : checkWindow 15541 16 = true := windowCheck_470_lifted.down

theorem prefix_470 : Prefix 15557 :=
  extendPrefix 15541 16 prefix_469 (by decide) windowCheck_470

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_471_lifted : PLift (checkWindow 15557 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_471 : checkWindow 15557 16 = true := windowCheck_471_lifted.down

theorem prefix_471 : Prefix 15573 :=
  extendPrefix 15557 16 prefix_470 (by decide) windowCheck_471

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_472_lifted : PLift (checkWindow 15573 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_472 : checkWindow 15573 16 = true := windowCheck_472_lifted.down

theorem prefix_472 : Prefix 15589 :=
  extendPrefix 15573 16 prefix_471 (by decide) windowCheck_472

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_473_lifted : PLift (checkWindow 15589 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_473 : checkWindow 15589 16 = true := windowCheck_473_lifted.down

theorem prefix_473 : Prefix 15605 :=
  extendPrefix 15589 16 prefix_472 (by decide) windowCheck_473

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_474_lifted : PLift (checkWindow 15605 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_474 : checkWindow 15605 16 = true := windowCheck_474_lifted.down

theorem prefix_474 : Prefix 15621 :=
  extendPrefix 15605 16 prefix_473 (by decide) windowCheck_474

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_475_lifted : PLift (checkWindow 15621 16 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_475 : checkWindow 15621 16 = true := windowCheck_475_lifted.down

theorem prefix_475 : Prefix 15637 :=
  extendPrefix 15621 16 prefix_474 (by decide) windowCheck_475

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
def windowCheck_476_lifted : PLift (checkWindow 15637 11 = true) := by
  refine ⟨?_⟩
  unfold checkWindow
  decide +kernel

theorem windowCheck_476 : checkWindow 15637 11 = true := windowCheck_476_lifted.down

theorem prefix_476 : Prefix 15648 :=
  extendPrefix 15637 11 prefix_475 (by decide) windowCheck_476

theorem primeCounting_sq (n : ℕ) (hn : n ≤ 15648) :
    (n ^ 2).primeCounting = countValue n :=
  primeCounting_sq_of_prefix prefix_476 n hn

end OMA.A38098SquareRatioH1

namespace OMA.A38098SquareRatioH1.FiniteRatios

def orderValue (i : ℕ) : ℕ :=
  if i < 14749 then
    if i < 13448 then
      if i < 11795 then
        if i < 9948 then
          if i < 8935 then
            if i < 5666 then
              if i < 4940 then
                if i < 1 then
                  if i == 0 then 15646 else 15647 - i
                else
                  if i == 1 then 15647 else 15647 - i
              else
                if i < 4941 then
                  if i == 4940 then 10706 else 15647 - i
                else
                  if i == 4941 then 10707 else 15647 - i
            else
              if i < 7504 then
                if i < 5667 then
                  if i == 5666 then 9980 else 15647 - i
                else
                  if i == 5667 then 9981 else 15647 - i
              else
                if i < 7505 then
                  if i == 7504 then 8142 else 15647 - i
                else
                  if i < 8934 then
                    if i == 7505 then 8143 else 15647 - i
                  else
                    if i == 8934 then 6712 else 15647 - i
          else
            if i < 9302 then
              if i < 9148 then
                if i < 9147 then
                  if i == 8935 then 6713 else 15647 - i
                else
                  if i == 9147 then 6499 else 15647 - i
              else
                if i < 9301 then
                  if i == 9148 then 6500 else 15647 - i
                else
                  if i == 9301 then 6345 else 15647 - i
            else
              if i < 9380 then
                if i < 9379 then
                  if i == 9302 then 6346 else 15647 - i
                else
                  if i == 9379 then 6267 else 15647 - i
              else
                if i < 9831 then
                  if i == 9380 then 6268 else 15647 - i
                else
                  if i < 9832 then
                    if i == 9831 then 5815 else 15647 - i
                  else
                    if i == 9832 then 5816 else 15647 - i
        else
          if i < 10393 then
            if i < 10308 then
              if i < 9980 then
                if i < 9949 then
                  if i == 9948 then 5698 else 15647 - i
                else
                  if i == 9949 then 5699 else 15647 - i
              else
                if i < 9981 then
                  if i == 9980 then 5666 else 15647 - i
                else
                  if i == 9981 then 5667 else 15647 - i
            else
              if i < 10380 then
                if i < 10309 then
                  if i == 10308 then 5338 else 15647 - i
                else
                  if i == 10309 then 5339 else 15647 - i
              else
                if i < 10381 then
                  if i == 10380 then 5266 else 15647 - i
                else
                  if i < 10382 then
                    if i == 10381 then 5265 else 15647 - i
                  else
                    if i == 10382 then 5267 else 15647 - i
          else
            if i < 11420 then
              if i < 11376 then
                if i < 10394 then
                  if i == 10393 then 5253 else 15647 - i
                else
                  if i == 10394 then 5254 else 15647 - i
              else
                if i < 11377 then
                  if i == 11376 then 4270 else 15647 - i
                else
                  if i == 11377 then 4271 else 15647 - i
            else
              if i < 11529 then
                if i < 11421 then
                  if i == 11420 then 4226 else 15647 - i
                else
                  if i == 11421 then 4227 else 15647 - i
              else
                if i < 11530 then
                  if i == 11529 then 4117 else 15647 - i
                else
                  if i < 11794 then
                    if i == 11530 then 4118 else 15647 - i
                  else
                    if i == 11794 then 3852 else 15647 - i
      else
        if i < 12683 then
          if i < 12139 then
            if i < 11859 then
              if i < 11804 then
                if i < 11803 then
                  if i == 11795 then 3853 else 15647 - i
                else
                  if i == 11803 then 3843 else 15647 - i
              else
                if i < 11858 then
                  if i == 11804 then 3844 else 15647 - i
                else
                  if i == 11858 then 3788 else 15647 - i
            else
              if i < 12131 then
                if i < 12130 then
                  if i == 11859 then 3789 else 15647 - i
                else
                  if i == 12130 then 3516 else 15647 - i
              else
                if i < 12132 then
                  if i == 12131 then 3515 else 15647 - i
                else
                  if i < 12138 then
                    if i == 12132 then 3517 else 15647 - i
                  else
                    if i == 12138 then 3508 else 15647 - i
          else
            if i < 12215 then
              if i < 12194 then
                if i < 12193 then
                  if i == 12139 then 3509 else 15647 - i
                else
                  if i == 12193 then 3453 else 15647 - i
              else
                if i < 12214 then
                  if i == 12194 then 3454 else 15647 - i
                else
                  if i == 12214 then 3432 else 15647 - i
            else
              if i < 12463 then
                if i < 12462 then
                  if i == 12215 then 3433 else 15647 - i
                else
                  if i == 12462 then 3184 else 15647 - i
              else
                if i < 12551 then
                  if i == 12463 then 3185 else 15647 - i
                else
                  if i < 12552 then
                    if i == 12551 then 3095 else 15647 - i
                  else
                    if i == 12552 then 3096 else 15647 - i
        else
          if i < 13193 then
            if i < 12885 then
              if i < 12796 then
                if i < 12684 then
                  if i == 12683 then 2963 else 15647 - i
                else
                  if i == 12684 then 2964 else 15647 - i
              else
                if i < 12797 then
                  if i == 12796 then 2850 else 15647 - i
                else
                  if i == 12797 then 2851 else 15647 - i
            else
              if i < 13081 then
                if i < 12886 then
                  if i == 12885 then 2761 else 15647 - i
                else
                  if i == 12886 then 2762 else 15647 - i
              else
                if i < 13082 then
                  if i == 13081 then 2565 else 15647 - i
                else
                  if i < 13192 then
                    if i == 13082 then 2566 else 15647 - i
                  else
                    if i == 13192 then 2454 else 15647 - i
          else
            if i < 13294 then
              if i < 13201 then
                if i < 13200 then
                  if i == 13193 then 2455 else 15647 - i
                else
                  if i == 13200 then 2446 else 15647 - i
              else
                if i < 13221 then
                  if i == 13201 then 2447 else 15647 - i
                else
                  if i < 13222 then
                    if i == 13221 then 2425 else 15647 - i
                  else
                    if i == 13222 then 2426 else 15647 - i
            else
              if i < 13433 then
                if i < 13295 then
                  if i == 13294 then 2352 else 15647 - i
                else
                  if i == 13295 then 2353 else 15647 - i
              else
                if i < 13434 then
                  if i == 13433 then 2213 else 15647 - i
                else
                  if i < 13447 then
                    if i == 13434 then 2214 else 15647 - i
                  else
                    if i == 13447 then 2199 else 15647 - i
    else
      if i < 14145 then
        if i < 13813 then
          if i < 13710 then
            if i < 13607 then
              if i < 13472 then
                if i < 13471 then
                  if i == 13448 then 2200 else 15647 - i
                else
                  if i == 13471 then 2175 else 15647 - i
              else
                if i < 13606 then
                  if i == 13472 then 2176 else 15647 - i
                else
                  if i == 13606 then 2040 else 15647 - i
            else
              if i < 13674 then
                if i < 13673 then
                  if i == 13607 then 2041 else 15647 - i
                else
                  if i == 13673 then 1973 else 15647 - i
              else
                if i < 13693 then
                  if i == 13674 then 1974 else 15647 - i
                else
                  if i < 13694 then
                    if i == 13693 then 1953 else 15647 - i
                  else
                    if i == 13694 then 1954 else 15647 - i
          else
            if i < 13743 then
              if i < 13729 then
                if i < 13711 then
                  if i == 13710 then 1936 else 15647 - i
                else
                  if i == 13711 then 1937 else 15647 - i
              else
                if i < 13730 then
                  if i == 13729 then 1917 else 15647 - i
                else
                  if i == 13730 then 1918 else 15647 - i
            else
              if i < 13747 then
                if i < 13744 then
                  if i == 13743 then 1903 else 15647 - i
                else
                  if i == 13744 then 1904 else 15647 - i
              else
                if i < 13748 then
                  if i == 13747 then 1899 else 15647 - i
                else
                  if i < 13812 then
                    if i == 13748 then 1900 else 15647 - i
                  else
                    if i == 13812 then 1834 else 15647 - i
        else
          if i < 13998 then
            if i < 13890 then
              if i < 13882 then
                if i < 13881 then
                  if i == 13813 then 1835 else 15647 - i
                else
                  if i == 13881 then 1765 else 15647 - i
              else
                if i < 13889 then
                  if i == 13882 then 1766 else 15647 - i
                else
                  if i == 13889 then 1757 else 15647 - i
            else
              if i < 13964 then
                if i < 13963 then
                  if i == 13890 then 1758 else 15647 - i
                else
                  if i == 13963 then 1683 else 15647 - i
              else
                if i < 13970 then
                  if i == 13964 then 1684 else 15647 - i
                else
                  if i < 13971 then
                    if i == 13970 then 1676 else 15647 - i
                  else
                    if i == 13971 then 1677 else 15647 - i
          else
            if i < 14058 then
              if i < 14056 then
                if i < 13999 then
                  if i == 13998 then 1648 else 15647 - i
                else
                  if i == 13999 then 1649 else 15647 - i
              else
                if i < 14057 then
                  if i == 14056 then 1590 else 15647 - i
                else
                  if i == 14057 then 1591 else 15647 - i
            else
              if i < 14098 then
                if i < 14059 then
                  if i == 14058 then 1588 else 15647 - i
                else
                  if i == 14059 then 1589 else 15647 - i
              else
                if i < 14099 then
                  if i == 14098 then 1548 else 15647 - i
                else
                  if i < 14144 then
                    if i == 14099 then 1549 else 15647 - i
                  else
                    if i == 14144 then 1502 else 15647 - i
      else
        if i < 14466 then
          if i < 14386 then
            if i < 14356 then
              if i < 14297 then
                if i < 14296 then
                  if i == 14145 then 1503 else 15647 - i
                else
                  if i == 14296 then 1350 else 15647 - i
              else
                if i < 14355 then
                  if i == 14297 then 1351 else 15647 - i
                else
                  if i == 14355 then 1291 else 15647 - i
            else
              if i < 14372 then
                if i < 14371 then
                  if i == 14356 then 1292 else 15647 - i
                else
                  if i == 14371 then 1275 else 15647 - i
              else
                if i < 14380 then
                  if i == 14372 then 1276 else 15647 - i
                else
                  if i < 14381 then
                    if i == 14380 then 1266 else 15647 - i
                  else
                    if i == 14381 then 1267 else 15647 - i
          else
            if i < 14420 then
              if i < 14399 then
                if i < 14387 then
                  if i == 14386 then 1260 else 15647 - i
                else
                  if i == 14387 then 1261 else 15647 - i
              else
                if i < 14400 then
                  if i == 14399 then 1247 else 15647 - i
                else
                  if i == 14400 then 1248 else 15647 - i
            else
              if i < 14426 then
                if i < 14421 then
                  if i == 14420 then 1226 else 15647 - i
                else
                  if i == 14421 then 1227 else 15647 - i
              else
                if i < 14427 then
                  if i == 14426 then 1220 else 15647 - i
                else
                  if i < 14465 then
                    if i == 14427 then 1221 else 15647 - i
                  else
                    if i == 14465 then 1181 else 15647 - i
        else
          if i < 14592 then
            if i < 14526 then
              if i < 14520 then
                if i < 14519 then
                  if i == 14466 then 1182 else 15647 - i
                else
                  if i == 14519 then 1127 else 15647 - i
              else
                if i < 14525 then
                  if i == 14520 then 1128 else 15647 - i
                else
                  if i == 14525 then 1121 else 15647 - i
            else
              if i < 14569 then
                if i < 14568 then
                  if i == 14526 then 1122 else 15647 - i
                else
                  if i == 14568 then 1078 else 15647 - i
              else
                if i < 14571 then
                  if i == 14569 then 1079 else 15647 - i
                else
                  if i < 14572 then
                    if i == 14571 then 1075 else 15647 - i
                  else
                    if i == 14572 then 1076 else 15647 - i
          else
            if i < 14644 then
              if i < 14601 then
                if i < 14593 then
                  if i == 14592 then 1054 else 15647 - i
                else
                  if i == 14593 then 1055 else 15647 - i
              else
                if i < 14602 then
                  if i == 14601 then 1045 else 15647 - i
                else
                  if i < 14643 then
                    if i == 14602 then 1046 else 15647 - i
                  else
                    if i == 14643 then 1003 else 15647 - i
            else
              if i < 14686 then
                if i < 14685 then
                  if i == 14644 then 1004 else 15647 - i
                else
                  if i == 14685 then 961 else 15647 - i
              else
                if i < 14693 then
                  if i == 14686 then 962 else 15647 - i
                else
                  if i < 14695 then
                    if i == 14693 then 952 else 15647 - i
                  else
                    if i == 14695 then 954 else 15647 - i
  else
    if i < 15310 then
      if i < 15083 then
        if i < 14959 then
          if i < 14881 then
            if i < 14822 then
              if i < 14752 then
                if i < 14750 then
                  if i == 14749 then 897 else 15647 - i
                else
                  if i == 14750 then 898 else 15647 - i
              else
                if i < 14753 then
                  if i == 14752 then 894 else 15647 - i
                else
                  if i == 14753 then 895 else 15647 - i
            else
              if i < 14861 then
                if i < 14823 then
                  if i == 14822 then 824 else 15647 - i
                else
                  if i == 14823 then 825 else 15647 - i
              else
                if i < 14862 then
                  if i == 14861 then 785 else 15647 - i
                else
                  if i < 14880 then
                    if i == 14862 then 786 else 15647 - i
                  else
                    if i == 14880 then 766 else 15647 - i
          else
            if i < 14915 then
              if i < 14899 then
                if i < 14898 then
                  if i == 14881 then 767 else 15647 - i
                else
                  if i == 14898 then 748 else 15647 - i
              else
                if i < 14914 then
                  if i == 14899 then 749 else 15647 - i
                else
                  if i == 14914 then 732 else 15647 - i
            else
              if i < 14944 then
                if i < 14943 then
                  if i == 14915 then 733 else 15647 - i
                else
                  if i == 14943 then 703 else 15647 - i
              else
                if i < 14957 then
                  if i == 14944 then 704 else 15647 - i
                else
                  if i < 14958 then
                    if i == 14957 then 689 else 15647 - i
                  else
                    if i == 14958 then 688 else 15647 - i
        else
          if i < 15020 then
            if i < 14982 then
              if i < 14966 then
                if i < 14965 then
                  if i == 14959 then 690 else 15647 - i
                else
                  if i == 14965 then 681 else 15647 - i
              else
                if i < 14980 then
                  if i == 14966 then 682 else 15647 - i
                else
                  if i == 14980 then 665 else 15647 - i
            else
              if i < 14988 then
                if i < 14987 then
                  if i == 14982 then 667 else 15647 - i
                else
                  if i == 14987 then 659 else 15647 - i
              else
                if i < 14989 then
                  if i == 14988 then 660 else 15647 - i
                else
                  if i < 14990 then
                    if i == 14989 then 657 else 15647 - i
                  else
                    if i == 14990 then 658 else 15647 - i
          else
            if i < 15045 then
              if i < 15034 then
                if i < 15021 then
                  if i == 15020 then 626 else 15647 - i
                else
                  if i == 15021 then 627 else 15647 - i
              else
                if i < 15035 then
                  if i == 15034 then 612 else 15647 - i
                else
                  if i == 15035 then 613 else 15647 - i
            else
              if i < 15051 then
                if i < 15046 then
                  if i == 15045 then 601 else 15647 - i
                else
                  if i == 15046 then 602 else 15647 - i
              else
                if i < 15052 then
                  if i == 15051 then 595 else 15647 - i
                else
                  if i < 15081 then
                    if i == 15052 then 596 else 15647 - i
                  else
                    if i == 15081 then 564 else 15647 - i
      else
        if i < 15178 then
          if i < 15129 then
            if i < 15097 then
              if i < 15095 then
                if i < 15094 then
                  if i == 15083 then 566 else 15647 - i
                else
                  if i == 15094 then 552 else 15647 - i
              else
                if i < 15096 then
                  if i == 15095 then 553 else 15647 - i
                else
                  if i == 15096 then 550 else 15647 - i
            else
              if i < 15114 then
                if i < 15113 then
                  if i == 15097 then 551 else 15647 - i
                else
                  if i == 15113 then 533 else 15647 - i
              else
                if i < 15116 then
                  if i == 15114 then 534 else 15647 - i
                else
                  if i < 15117 then
                    if i == 15116 then 530 else 15647 - i
                  else
                    if i == 15117 then 531 else 15647 - i
          else
            if i < 15148 then
              if i < 15145 then
                if i < 15130 then
                  if i == 15129 then 517 else 15647 - i
                else
                  if i == 15130 then 518 else 15647 - i
              else
                if i < 15146 then
                  if i == 15145 then 501 else 15647 - i
                else
                  if i == 15146 then 502 else 15647 - i
            else
              if i < 15167 then
                if i < 15149 then
                  if i == 15148 then 498 else 15647 - i
                else
                  if i == 15149 then 499 else 15647 - i
              else
                if i < 15168 then
                  if i == 15167 then 479 else 15647 - i
                else
                  if i < 15169 then
                    if i == 15168 then 478 else 15647 - i
                  else
                    if i == 15169 then 480 else 15647 - i
        else
          if i < 15244 then
            if i < 15224 then
              if i < 15216 then
                if i < 15179 then
                  if i == 15178 then 468 else 15647 - i
                else
                  if i == 15179 then 469 else 15647 - i
              else
                if i < 15217 then
                  if i == 15216 then 430 else 15647 - i
                else
                  if i == 15217 then 431 else 15647 - i
            else
              if i < 15227 then
                if i < 15225 then
                  if i == 15224 then 422 else 15647 - i
                else
                  if i == 15225 then 423 else 15647 - i
              else
                if i < 15228 then
                  if i == 15227 then 419 else 15647 - i
                else
                  if i < 15243 then
                    if i == 15228 then 420 else 15647 - i
                  else
                    if i == 15243 then 403 else 15647 - i
          else
            if i < 15277 then
              if i < 15258 then
                if i < 15257 then
                  if i == 15244 then 404 else 15647 - i
                else
                  if i == 15257 then 389 else 15647 - i
              else
                if i < 15260 then
                  if i == 15258 then 390 else 15647 - i
                else
                  if i < 15261 then
                    if i == 15260 then 386 else 15647 - i
                  else
                    if i == 15261 then 387 else 15647 - i
            else
              if i < 15279 then
                if i < 15278 then
                  if i == 15277 then 369 else 15647 - i
                else
                  if i == 15278 then 368 else 15647 - i
              else
                if i < 15306 then
                  if i == 15279 then 370 else 15647 - i
                else
                  if i < 15307 then
                    if i == 15306 then 340 else 15647 - i
                  else
                    if i == 15307 then 341 else 15647 - i
    else
      if i < 15493 then
        if i < 15440 then
          if i < 15391 then
            if i < 15362 then
              if i < 15320 then
                if i < 15311 then
                  if i == 15310 then 336 else 15647 - i
                else
                  if i == 15311 then 337 else 15647 - i
              else
                if i < 15321 then
                  if i == 15320 then 326 else 15647 - i
                else
                  if i == 15321 then 327 else 15647 - i
            else
              if i < 15368 then
                if i < 15363 then
                  if i == 15362 then 284 else 15647 - i
                else
                  if i == 15363 then 285 else 15647 - i
              else
                if i < 15369 then
                  if i == 15368 then 278 else 15647 - i
                else
                  if i < 15390 then
                    if i == 15369 then 279 else 15647 - i
                  else
                    if i == 15390 then 256 else 15647 - i
          else
            if i < 15409 then
              if i < 15404 then
                if i < 15403 then
                  if i == 15391 then 257 else 15647 - i
                else
                  if i == 15403 then 243 else 15647 - i
              else
                if i < 15408 then
                  if i == 15404 then 244 else 15647 - i
                else
                  if i == 15408 then 238 else 15647 - i
            else
              if i < 15414 then
                if i < 15413 then
                  if i == 15409 then 239 else 15647 - i
                else
                  if i == 15413 then 233 else 15647 - i
              else
                if i < 15423 then
                  if i == 15414 then 234 else 15647 - i
                else
                  if i < 15424 then
                    if i == 15423 then 223 else 15647 - i
                  else
                    if i == 15424 then 224 else 15647 - i
        else
          if i < 15466 then
            if i < 15453 then
              if i < 15442 then
                if i < 15441 then
                  if i == 15440 then 206 else 15647 - i
                else
                  if i == 15441 then 207 else 15647 - i
              else
                if i < 15443 then
                  if i == 15442 then 204 else 15647 - i
                else
                  if i == 15443 then 205 else 15647 - i
            else
              if i < 15463 then
                if i < 15454 then
                  if i == 15453 then 193 else 15647 - i
                else
                  if i == 15454 then 194 else 15647 - i
              else
                if i < 15464 then
                  if i == 15463 then 183 else 15647 - i
                else
                  if i < 15465 then
                    if i == 15464 then 184 else 15647 - i
                  else
                    if i == 15465 then 181 else 15647 - i
          else
            if i < 15477 then
              if i < 15468 then
                if i < 15467 then
                  if i == 15466 then 182 else 15647 - i
                else
                  if i == 15467 then 179 else 15647 - i
              else
                if i < 15470 then
                  if i == 15468 then 180 else 15647 - i
                else
                  if i < 15471 then
                    if i == 15470 then 176 else 15647 - i
                  else
                    if i == 15471 then 177 else 15647 - i
            else
              if i < 15483 then
                if i < 15478 then
                  if i == 15477 then 169 else 15647 - i
                else
                  if i == 15478 then 170 else 15647 - i
              else
                if i < 15484 then
                  if i == 15483 then 163 else 15647 - i
                else
                  if i < 15492 then
                    if i == 15484 then 164 else 15647 - i
                  else
                    if i == 15492 then 154 else 15647 - i
      else
        if i < 15567 then
          if i < 15523 then
            if i < 15506 then
              if i < 15501 then
                if i < 15500 then
                  if i == 15493 then 155 else 15647 - i
                else
                  if i == 15500 then 146 else 15647 - i
              else
                if i < 15505 then
                  if i == 15501 then 147 else 15647 - i
                else
                  if i == 15505 then 141 else 15647 - i
            else
              if i < 15508 then
                if i < 15507 then
                  if i == 15506 then 142 else 15647 - i
                else
                  if i == 15507 then 139 else 15647 - i
              else
                if i < 15512 then
                  if i == 15508 then 140 else 15647 - i
                else
                  if i < 15513 then
                    if i == 15512 then 134 else 15647 - i
                  else
                    if i == 15513 then 135 else 15647 - i
          else
            if i < 15527 then
              if i < 15525 then
                if i < 15524 then
                  if i == 15523 then 123 else 15647 - i
                else
                  if i == 15524 then 124 else 15647 - i
              else
                if i < 15526 then
                  if i == 15525 then 120 else 15647 - i
                else
                  if i == 15526 then 122 else 15647 - i
            else
              if i < 15530 then
                if i < 15529 then
                  if i == 15527 then 121 else 15647 - i
                else
                  if i == 15529 then 117 else 15647 - i
              else
                if i < 15535 then
                  if i == 15530 then 118 else 15647 - i
                else
                  if i < 15536 then
                    if i == 15535 then 111 else 15647 - i
                  else
                    if i == 15536 then 112 else 15647 - i
        else
          if i < 15594 then
            if i < 15572 then
              if i < 15570 then
                if i < 15568 then
                  if i == 15567 then 79 else 15647 - i
                else
                  if i == 15568 then 80 else 15647 - i
              else
                if i < 15571 then
                  if i == 15570 then 76 else 15647 - i
                else
                  if i == 15571 then 75 else 15647 - i
            else
              if i < 15577 then
                if i < 15576 then
                  if i == 15572 then 77 else 15647 - i
                else
                  if i == 15576 then 70 else 15647 - i
              else
                if i < 15589 then
                  if i == 15577 then 71 else 15647 - i
                else
                  if i < 15590 then
                    if i == 15589 then 57 else 15647 - i
                  else
                    if i == 15590 then 58 else 15647 - i
          else
            if i < 15623 then
              if i < 15598 then
                if i < 15596 then
                  if i == 15594 then 51 else 15647 - i
                else
                  if i == 15596 then 53 else 15647 - i
              else
                if i < 15599 then
                  if i == 15598 then 48 else 15647 - i
                else
                  if i < 15622 then
                    if i == 15599 then 49 else 15647 - i
                  else
                    if i == 15622 then 24 else 15647 - i
            else
              if i < 15631 then
                if i < 15630 then
                  if i == 15623 then 25 else 15647 - i
                else
                  if i == 15630 then 16 else 15647 - i
              else
                if i < 15640 then
                  if i == 15631 then 17 else 15647 - i
                else
                  if i < 15641 then
                    if i == 15640 then 6 else 15647 - i
                  else
                    if i == 15641 then 7 else 15647 - i

def rankValue (m : ℕ) : ℕ :=
  if m < 898 then
    if m < 337 then
      if m < 154 then
        if m < 80 then
          if m < 53 then
            if m < 24 then
              if m < 16 then
                if m < 7 then
                  if m == 6 then 15640 else 15647 - m
                else
                  if m == 7 then 15641 else 15647 - m
              else
                if m < 17 then
                  if m == 16 then 15630 else 15647 - m
                else
                  if m == 17 then 15631 else 15647 - m
            else
              if m < 48 then
                if m < 25 then
                  if m == 24 then 15622 else 15647 - m
                else
                  if m == 25 then 15623 else 15647 - m
              else
                if m < 49 then
                  if m == 48 then 15598 else 15647 - m
                else
                  if m < 51 then
                    if m == 49 then 15599 else 15647 - m
                  else
                    if m == 51 then 15594 else 15647 - m
          else
            if m < 71 then
              if m < 58 then
                if m < 57 then
                  if m == 53 then 15596 else 15647 - m
                else
                  if m == 57 then 15589 else 15647 - m
              else
                if m < 70 then
                  if m == 58 then 15590 else 15647 - m
                else
                  if m == 70 then 15576 else 15647 - m
            else
              if m < 76 then
                if m < 75 then
                  if m == 71 then 15577 else 15647 - m
                else
                  if m == 75 then 15571 else 15647 - m
              else
                if m < 77 then
                  if m == 76 then 15570 else 15647 - m
                else
                  if m < 79 then
                    if m == 77 then 15572 else 15647 - m
                  else
                    if m == 79 then 15567 else 15647 - m
        else
          if m < 124 then
            if m < 118 then
              if m < 112 then
                if m < 111 then
                  if m == 80 then 15568 else 15647 - m
                else
                  if m == 111 then 15535 else 15647 - m
              else
                if m < 117 then
                  if m == 112 then 15536 else 15647 - m
                else
                  if m == 117 then 15529 else 15647 - m
            else
              if m < 121 then
                if m < 120 then
                  if m == 118 then 15530 else 15647 - m
                else
                  if m == 120 then 15525 else 15647 - m
              else
                if m < 122 then
                  if m == 121 then 15527 else 15647 - m
                else
                  if m < 123 then
                    if m == 122 then 15526 else 15647 - m
                  else
                    if m == 123 then 15523 else 15647 - m
          else
            if m < 140 then
              if m < 135 then
                if m < 134 then
                  if m == 124 then 15524 else 15647 - m
                else
                  if m == 134 then 15512 else 15647 - m
              else
                if m < 139 then
                  if m == 135 then 15513 else 15647 - m
                else
                  if m == 139 then 15507 else 15647 - m
            else
              if m < 142 then
                if m < 141 then
                  if m == 140 then 15508 else 15647 - m
                else
                  if m == 141 then 15505 else 15647 - m
              else
                if m < 146 then
                  if m == 142 then 15506 else 15647 - m
                else
                  if m < 147 then
                    if m == 146 then 15500 else 15647 - m
                  else
                    if m == 147 then 15501 else 15647 - m
      else
        if m < 206 then
          if m < 180 then
            if m < 169 then
              if m < 163 then
                if m < 155 then
                  if m == 154 then 15492 else 15647 - m
                else
                  if m == 155 then 15493 else 15647 - m
              else
                if m < 164 then
                  if m == 163 then 15483 else 15647 - m
                else
                  if m == 164 then 15484 else 15647 - m
            else
              if m < 176 then
                if m < 170 then
                  if m == 169 then 15477 else 15647 - m
                else
                  if m == 170 then 15478 else 15647 - m
              else
                if m < 177 then
                  if m == 176 then 15470 else 15647 - m
                else
                  if m < 179 then
                    if m == 177 then 15471 else 15647 - m
                  else
                    if m == 179 then 15467 else 15647 - m
          else
            if m < 184 then
              if m < 182 then
                if m < 181 then
                  if m == 180 then 15468 else 15647 - m
                else
                  if m == 181 then 15465 else 15647 - m
              else
                if m < 183 then
                  if m == 182 then 15466 else 15647 - m
                else
                  if m == 183 then 15463 else 15647 - m
            else
              if m < 194 then
                if m < 193 then
                  if m == 184 then 15464 else 15647 - m
                else
                  if m == 193 then 15453 else 15647 - m
              else
                if m < 204 then
                  if m == 194 then 15454 else 15647 - m
                else
                  if m < 205 then
                    if m == 204 then 15442 else 15647 - m
                  else
                    if m == 205 then 15443 else 15647 - m
        else
          if m < 244 then
            if m < 233 then
              if m < 223 then
                if m < 207 then
                  if m == 206 then 15440 else 15647 - m
                else
                  if m == 207 then 15441 else 15647 - m
              else
                if m < 224 then
                  if m == 223 then 15423 else 15647 - m
                else
                  if m == 224 then 15424 else 15647 - m
            else
              if m < 238 then
                if m < 234 then
                  if m == 233 then 15413 else 15647 - m
                else
                  if m == 234 then 15414 else 15647 - m
              else
                if m < 239 then
                  if m == 238 then 15408 else 15647 - m
                else
                  if m < 243 then
                    if m == 239 then 15409 else 15647 - m
                  else
                    if m == 243 then 15403 else 15647 - m
          else
            if m < 284 then
              if m < 257 then
                if m < 256 then
                  if m == 244 then 15404 else 15647 - m
                else
                  if m == 256 then 15390 else 15647 - m
              else
                if m < 278 then
                  if m == 257 then 15391 else 15647 - m
                else
                  if m < 279 then
                    if m == 278 then 15368 else 15647 - m
                  else
                    if m == 279 then 15369 else 15647 - m
            else
              if m < 326 then
                if m < 285 then
                  if m == 284 then 15362 else 15647 - m
                else
                  if m == 285 then 15363 else 15647 - m
              else
                if m < 327 then
                  if m == 326 then 15320 else 15647 - m
                else
                  if m < 336 then
                    if m == 327 then 15321 else 15647 - m
                  else
                    if m == 336 then 15310 else 15647 - m
    else
      if m < 553 then
        if m < 468 then
          if m < 390 then
            if m < 369 then
              if m < 341 then
                if m < 340 then
                  if m == 337 then 15311 else 15647 - m
                else
                  if m == 340 then 15306 else 15647 - m
              else
                if m < 368 then
                  if m == 341 then 15307 else 15647 - m
                else
                  if m == 368 then 15278 else 15647 - m
            else
              if m < 386 then
                if m < 370 then
                  if m == 369 then 15277 else 15647 - m
                else
                  if m == 370 then 15279 else 15647 - m
              else
                if m < 387 then
                  if m == 386 then 15260 else 15647 - m
                else
                  if m < 389 then
                    if m == 387 then 15261 else 15647 - m
                  else
                    if m == 389 then 15257 else 15647 - m
          else
            if m < 420 then
              if m < 404 then
                if m < 403 then
                  if m == 390 then 15258 else 15647 - m
                else
                  if m == 403 then 15243 else 15647 - m
              else
                if m < 419 then
                  if m == 404 then 15244 else 15647 - m
                else
                  if m == 419 then 15227 else 15647 - m
            else
              if m < 423 then
                if m < 422 then
                  if m == 420 then 15228 else 15647 - m
                else
                  if m == 422 then 15224 else 15647 - m
              else
                if m < 430 then
                  if m == 423 then 15225 else 15647 - m
                else
                  if m < 431 then
                    if m == 430 then 15216 else 15647 - m
                  else
                    if m == 431 then 15217 else 15647 - m
        else
          if m < 517 then
            if m < 480 then
              if m < 478 then
                if m < 469 then
                  if m == 468 then 15178 else 15647 - m
                else
                  if m == 469 then 15179 else 15647 - m
              else
                if m < 479 then
                  if m == 478 then 15168 else 15647 - m
                else
                  if m == 479 then 15167 else 15647 - m
            else
              if m < 499 then
                if m < 498 then
                  if m == 480 then 15169 else 15647 - m
                else
                  if m == 498 then 15148 else 15647 - m
              else
                if m < 501 then
                  if m == 499 then 15149 else 15647 - m
                else
                  if m < 502 then
                    if m == 501 then 15145 else 15647 - m
                  else
                    if m == 502 then 15146 else 15647 - m
          else
            if m < 533 then
              if m < 530 then
                if m < 518 then
                  if m == 517 then 15129 else 15647 - m
                else
                  if m == 518 then 15130 else 15647 - m
              else
                if m < 531 then
                  if m == 530 then 15116 else 15647 - m
                else
                  if m == 531 then 15117 else 15647 - m
            else
              if m < 550 then
                if m < 534 then
                  if m == 533 then 15113 else 15647 - m
                else
                  if m == 534 then 15114 else 15647 - m
              else
                if m < 551 then
                  if m == 550 then 15096 else 15647 - m
                else
                  if m < 552 then
                    if m == 551 then 15097 else 15647 - m
                  else
                    if m == 552 then 15094 else 15647 - m
      else
        if m < 682 then
          if m < 626 then
            if m < 596 then
              if m < 566 then
                if m < 564 then
                  if m == 553 then 15095 else 15647 - m
                else
                  if m == 564 then 15081 else 15647 - m
              else
                if m < 595 then
                  if m == 566 then 15083 else 15647 - m
                else
                  if m == 595 then 15051 else 15647 - m
            else
              if m < 602 then
                if m < 601 then
                  if m == 596 then 15052 else 15647 - m
                else
                  if m == 601 then 15045 else 15647 - m
              else
                if m < 612 then
                  if m == 602 then 15046 else 15647 - m
                else
                  if m < 613 then
                    if m == 612 then 15034 else 15647 - m
                  else
                    if m == 613 then 15035 else 15647 - m
          else
            if m < 659 then
              if m < 657 then
                if m < 627 then
                  if m == 626 then 15020 else 15647 - m
                else
                  if m == 627 then 15021 else 15647 - m
              else
                if m < 658 then
                  if m == 657 then 14989 else 15647 - m
                else
                  if m == 658 then 14990 else 15647 - m
            else
              if m < 665 then
                if m < 660 then
                  if m == 659 then 14987 else 15647 - m
                else
                  if m == 660 then 14988 else 15647 - m
              else
                if m < 667 then
                  if m == 665 then 14980 else 15647 - m
                else
                  if m < 681 then
                    if m == 667 then 14982 else 15647 - m
                  else
                    if m == 681 then 14965 else 15647 - m
        else
          if m < 749 then
            if m < 703 then
              if m < 689 then
                if m < 688 then
                  if m == 682 then 14966 else 15647 - m
                else
                  if m == 688 then 14958 else 15647 - m
              else
                if m < 690 then
                  if m == 689 then 14957 else 15647 - m
                else
                  if m == 690 then 14959 else 15647 - m
            else
              if m < 732 then
                if m < 704 then
                  if m == 703 then 14943 else 15647 - m
                else
                  if m == 704 then 14944 else 15647 - m
              else
                if m < 733 then
                  if m == 732 then 14914 else 15647 - m
                else
                  if m < 748 then
                    if m == 733 then 14915 else 15647 - m
                  else
                    if m == 748 then 14898 else 15647 - m
          else
            if m < 824 then
              if m < 767 then
                if m < 766 then
                  if m == 749 then 14899 else 15647 - m
                else
                  if m == 766 then 14880 else 15647 - m
              else
                if m < 785 then
                  if m == 767 then 14881 else 15647 - m
                else
                  if m < 786 then
                    if m == 785 then 14861 else 15647 - m
                  else
                    if m == 786 then 14862 else 15647 - m
            else
              if m < 894 then
                if m < 825 then
                  if m == 824 then 14822 else 15647 - m
                else
                  if m == 825 then 14823 else 15647 - m
              else
                if m < 895 then
                  if m == 894 then 14752 else 15647 - m
                else
                  if m < 897 then
                    if m == 895 then 14753 else 15647 - m
                  else
                    if m == 897 then 14749 else 15647 - m
  else
    if m < 2199 then
      if m < 1351 then
        if m < 1128 then
          if m < 1054 then
            if m < 962 then
              if m < 954 then
                if m < 952 then
                  if m == 898 then 14750 else 15647 - m
                else
                  if m == 952 then 14693 else 15647 - m
              else
                if m < 961 then
                  if m == 954 then 14695 else 15647 - m
                else
                  if m == 961 then 14685 else 15647 - m
            else
              if m < 1004 then
                if m < 1003 then
                  if m == 962 then 14686 else 15647 - m
                else
                  if m == 1003 then 14643 else 15647 - m
              else
                if m < 1045 then
                  if m == 1004 then 14644 else 15647 - m
                else
                  if m < 1046 then
                    if m == 1045 then 14601 else 15647 - m
                  else
                    if m == 1046 then 14602 else 15647 - m
          else
            if m < 1078 then
              if m < 1075 then
                if m < 1055 then
                  if m == 1054 then 14592 else 15647 - m
                else
                  if m == 1055 then 14593 else 15647 - m
              else
                if m < 1076 then
                  if m == 1075 then 14571 else 15647 - m
                else
                  if m == 1076 then 14572 else 15647 - m
            else
              if m < 1121 then
                if m < 1079 then
                  if m == 1078 then 14568 else 15647 - m
                else
                  if m == 1079 then 14569 else 15647 - m
              else
                if m < 1122 then
                  if m == 1121 then 14525 else 15647 - m
                else
                  if m < 1127 then
                    if m == 1122 then 14526 else 15647 - m
                  else
                    if m == 1127 then 14519 else 15647 - m
        else
          if m < 1260 then
            if m < 1221 then
              if m < 1182 then
                if m < 1181 then
                  if m == 1128 then 14520 else 15647 - m
                else
                  if m == 1181 then 14465 else 15647 - m
              else
                if m < 1220 then
                  if m == 1182 then 14466 else 15647 - m
                else
                  if m == 1220 then 14426 else 15647 - m
            else
              if m < 1227 then
                if m < 1226 then
                  if m == 1221 then 14427 else 15647 - m
                else
                  if m == 1226 then 14420 else 15647 - m
              else
                if m < 1247 then
                  if m == 1227 then 14421 else 15647 - m
                else
                  if m < 1248 then
                    if m == 1247 then 14399 else 15647 - m
                  else
                    if m == 1248 then 14400 else 15647 - m
          else
            if m < 1275 then
              if m < 1266 then
                if m < 1261 then
                  if m == 1260 then 14386 else 15647 - m
                else
                  if m == 1261 then 14387 else 15647 - m
              else
                if m < 1267 then
                  if m == 1266 then 14380 else 15647 - m
                else
                  if m == 1267 then 14381 else 15647 - m
            else
              if m < 1291 then
                if m < 1276 then
                  if m == 1275 then 14371 else 15647 - m
                else
                  if m == 1276 then 14372 else 15647 - m
              else
                if m < 1292 then
                  if m == 1291 then 14355 else 15647 - m
                else
                  if m < 1350 then
                    if m == 1292 then 14356 else 15647 - m
                  else
                    if m == 1350 then 14296 else 15647 - m
      else
        if m < 1766 then
          if m < 1648 then
            if m < 1549 then
              if m < 1503 then
                if m < 1502 then
                  if m == 1351 then 14297 else 15647 - m
                else
                  if m == 1502 then 14144 else 15647 - m
              else
                if m < 1548 then
                  if m == 1503 then 14145 else 15647 - m
                else
                  if m == 1548 then 14098 else 15647 - m
            else
              if m < 1589 then
                if m < 1588 then
                  if m == 1549 then 14099 else 15647 - m
                else
                  if m == 1588 then 14058 else 15647 - m
              else
                if m < 1590 then
                  if m == 1589 then 14059 else 15647 - m
                else
                  if m < 1591 then
                    if m == 1590 then 14056 else 15647 - m
                  else
                    if m == 1591 then 14057 else 15647 - m
          else
            if m < 1683 then
              if m < 1676 then
                if m < 1649 then
                  if m == 1648 then 13998 else 15647 - m
                else
                  if m == 1649 then 13999 else 15647 - m
              else
                if m < 1677 then
                  if m == 1676 then 13970 else 15647 - m
                else
                  if m == 1677 then 13971 else 15647 - m
            else
              if m < 1757 then
                if m < 1684 then
                  if m == 1683 then 13963 else 15647 - m
                else
                  if m == 1684 then 13964 else 15647 - m
              else
                if m < 1758 then
                  if m == 1757 then 13889 else 15647 - m
                else
                  if m < 1765 then
                    if m == 1758 then 13890 else 15647 - m
                  else
                    if m == 1765 then 13881 else 15647 - m
        else
          if m < 1936 then
            if m < 1900 then
              if m < 1835 then
                if m < 1834 then
                  if m == 1766 then 13882 else 15647 - m
                else
                  if m == 1834 then 13812 else 15647 - m
              else
                if m < 1899 then
                  if m == 1835 then 13813 else 15647 - m
                else
                  if m == 1899 then 13747 else 15647 - m
            else
              if m < 1904 then
                if m < 1903 then
                  if m == 1900 then 13748 else 15647 - m
                else
                  if m == 1903 then 13743 else 15647 - m
              else
                if m < 1917 then
                  if m == 1904 then 13744 else 15647 - m
                else
                  if m < 1918 then
                    if m == 1917 then 13729 else 15647 - m
                  else
                    if m == 1918 then 13730 else 15647 - m
          else
            if m < 1974 then
              if m < 1953 then
                if m < 1937 then
                  if m == 1936 then 13710 else 15647 - m
                else
                  if m == 1937 then 13711 else 15647 - m
              else
                if m < 1954 then
                  if m == 1953 then 13693 else 15647 - m
                else
                  if m < 1973 then
                    if m == 1954 then 13694 else 15647 - m
                  else
                    if m == 1973 then 13673 else 15647 - m
            else
              if m < 2041 then
                if m < 2040 then
                  if m == 1974 then 13674 else 15647 - m
                else
                  if m == 2040 then 13606 else 15647 - m
              else
                if m < 2175 then
                  if m == 2041 then 13607 else 15647 - m
                else
                  if m < 2176 then
                    if m == 2175 then 13471 else 15647 - m
                  else
                    if m == 2176 then 13472 else 15647 - m
    else
      if m < 3852 then
        if m < 2963 then
          if m < 2447 then
            if m < 2352 then
              if m < 2213 then
                if m < 2200 then
                  if m == 2199 then 13447 else 15647 - m
                else
                  if m == 2200 then 13448 else 15647 - m
              else
                if m < 2214 then
                  if m == 2213 then 13433 else 15647 - m
                else
                  if m == 2214 then 13434 else 15647 - m
            else
              if m < 2425 then
                if m < 2353 then
                  if m == 2352 then 13294 else 15647 - m
                else
                  if m == 2353 then 13295 else 15647 - m
              else
                if m < 2426 then
                  if m == 2425 then 13221 else 15647 - m
                else
                  if m < 2446 then
                    if m == 2426 then 13222 else 15647 - m
                  else
                    if m == 2446 then 13200 else 15647 - m
          else
            if m < 2566 then
              if m < 2455 then
                if m < 2454 then
                  if m == 2447 then 13201 else 15647 - m
                else
                  if m == 2454 then 13192 else 15647 - m
              else
                if m < 2565 then
                  if m == 2455 then 13193 else 15647 - m
                else
                  if m == 2565 then 13081 else 15647 - m
            else
              if m < 2762 then
                if m < 2761 then
                  if m == 2566 then 13082 else 15647 - m
                else
                  if m == 2761 then 12885 else 15647 - m
              else
                if m < 2850 then
                  if m == 2762 then 12886 else 15647 - m
                else
                  if m < 2851 then
                    if m == 2850 then 12796 else 15647 - m
                  else
                    if m == 2851 then 12797 else 15647 - m
        else
          if m < 3454 then
            if m < 3184 then
              if m < 3095 then
                if m < 2964 then
                  if m == 2963 then 12683 else 15647 - m
                else
                  if m == 2964 then 12684 else 15647 - m
              else
                if m < 3096 then
                  if m == 3095 then 12551 else 15647 - m
                else
                  if m == 3096 then 12552 else 15647 - m
            else
              if m < 3432 then
                if m < 3185 then
                  if m == 3184 then 12462 else 15647 - m
                else
                  if m == 3185 then 12463 else 15647 - m
              else
                if m < 3433 then
                  if m == 3432 then 12214 else 15647 - m
                else
                  if m < 3453 then
                    if m == 3433 then 12215 else 15647 - m
                  else
                    if m == 3453 then 12193 else 15647 - m
          else
            if m < 3517 then
              if m < 3509 then
                if m < 3508 then
                  if m == 3454 then 12194 else 15647 - m
                else
                  if m == 3508 then 12138 else 15647 - m
              else
                if m < 3515 then
                  if m == 3509 then 12139 else 15647 - m
                else
                  if m < 3516 then
                    if m == 3515 then 12131 else 15647 - m
                  else
                    if m == 3516 then 12130 else 15647 - m
            else
              if m < 3789 then
                if m < 3788 then
                  if m == 3517 then 12132 else 15647 - m
                else
                  if m == 3788 then 11858 else 15647 - m
              else
                if m < 3843 then
                  if m == 3789 then 11859 else 15647 - m
                else
                  if m < 3844 then
                    if m == 3843 then 11803 else 15647 - m
                  else
                    if m == 3844 then 11804 else 15647 - m
      else
        if m < 5699 then
          if m < 5254 then
            if m < 4226 then
              if m < 4117 then
                if m < 3853 then
                  if m == 3852 then 11794 else 15647 - m
                else
                  if m == 3853 then 11795 else 15647 - m
              else
                if m < 4118 then
                  if m == 4117 then 11529 else 15647 - m
                else
                  if m == 4118 then 11530 else 15647 - m
            else
              if m < 4270 then
                if m < 4227 then
                  if m == 4226 then 11420 else 15647 - m
                else
                  if m == 4227 then 11421 else 15647 - m
              else
                if m < 4271 then
                  if m == 4270 then 11376 else 15647 - m
                else
                  if m < 5253 then
                    if m == 4271 then 11377 else 15647 - m
                  else
                    if m == 5253 then 10393 else 15647 - m
          else
            if m < 5338 then
              if m < 5266 then
                if m < 5265 then
                  if m == 5254 then 10394 else 15647 - m
                else
                  if m == 5265 then 10381 else 15647 - m
              else
                if m < 5267 then
                  if m == 5266 then 10380 else 15647 - m
                else
                  if m == 5267 then 10382 else 15647 - m
            else
              if m < 5666 then
                if m < 5339 then
                  if m == 5338 then 10308 else 15647 - m
                else
                  if m == 5339 then 10309 else 15647 - m
              else
                if m < 5667 then
                  if m == 5666 then 9980 else 15647 - m
                else
                  if m < 5698 then
                    if m == 5667 then 9981 else 15647 - m
                  else
                    if m == 5698 then 9948 else 15647 - m
        else
          if m < 6712 then
            if m < 6268 then
              if m < 5816 then
                if m < 5815 then
                  if m == 5699 then 9949 else 15647 - m
                else
                  if m == 5815 then 9831 else 15647 - m
              else
                if m < 6267 then
                  if m == 5816 then 9832 else 15647 - m
                else
                  if m == 6267 then 9379 else 15647 - m
            else
              if m < 6346 then
                if m < 6345 then
                  if m == 6268 then 9380 else 15647 - m
                else
                  if m == 6345 then 9301 else 15647 - m
              else
                if m < 6499 then
                  if m == 6346 then 9302 else 15647 - m
                else
                  if m < 6500 then
                    if m == 6499 then 9147 else 15647 - m
                  else
                    if m == 6500 then 9148 else 15647 - m
          else
            if m < 9981 then
              if m < 8142 then
                if m < 6713 then
                  if m == 6712 then 8934 else 15647 - m
                else
                  if m == 6713 then 8935 else 15647 - m
              else
                if m < 8143 then
                  if m == 8142 then 7504 else 15647 - m
                else
                  if m < 9980 then
                    if m == 8143 then 7505 else 15647 - m
                  else
                    if m == 9980 then 5666 else 15647 - m
            else
              if m < 10707 then
                if m < 10706 then
                  if m == 9981 then 5667 else 15647 - m
                else
                  if m == 10706 then 4940 else 15647 - m
              else
                if m < 15646 then
                  if m == 10707 then 4941 else 15647 - m
                else
                  if m < 15647 then
                    if m == 15646 then 0 else 15647 - m
                  else
                    if m == 15647 then 1 else 15647 - m

end OMA.A38098SquareRatioH1.FiniteRatios

namespace OMA.A38098SquareRatioH1.FiniteRatios

structure Witness (cv : ℕ → ℕ) : Prop where
  bounds : ∀ i : ℕ, i < 15646 → 2 ≤ orderValue i ∧ orderValue i ≤ 15647
  adjacent : ∀ i : ℕ, i < 15645 →
    cv (orderValue i) * (orderValue (i+1))^2 < cv (orderValue (i+1)) * (orderValue i)^2
  covered : ∀ m : ℕ, 2 ≤ m → m < 15648 →
    rankValue m < 15646 ∧ orderValue (rankValue m) = m

def ratio (cv : ℕ → ℕ) (m : ℕ) : ℚ := (cv m : ℚ) / (m : ℚ)^2

theorem ratio_strictMono (cv : ℕ → ℕ) (h : Witness cv) :
    StrictMono (fun i : Fin 15646 => ratio cv (orderValue i.val)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hp : 0 < (orderValue i.val : ℚ)^2 :=
    pow_pos (Nat.cast_pos.mpr (by have := (h.bounds i.val (by omega)).1; omega)) 2
  have hq : 0 < (orderValue (i.val+1) : ℚ)^2 :=
    pow_pos (Nat.cast_pos.mpr (by have := (h.bounds (i.val+1) (by omega)).1; omega)) 2
  change (cv (orderValue i.val) : ℚ) / (orderValue i.val : ℚ)^2 <
    (cv (orderValue (i.val+1)) : ℚ) / (orderValue (i.val+1) : ℚ)^2
  apply (div_lt_div_iff₀ hp hq).mpr
  exact_mod_cast h.adjacent i.val i.isLt

theorem cross_ne (cv : ℕ → ℕ) (h : Witness cv) (m n : ℕ)
    (hm : 2 ≤ m) (hmn : m < n) (hn : n < 15648) :
    cv m * n^2 ≠ cv n * m^2 := by
  intro heq
  obtain ⟨hrm, hom⟩ := h.covered m hm (by omega)
  obtain ⟨hrn, hon⟩ := h.covered n (by omega) hn
  let im : Fin 15646 := ⟨rankValue m, hrm⟩
  let jn : Fin 15646 := ⟨rankValue n, hrn⟩
  have he : ratio cv (orderValue im.val) = ratio cv (orderValue jn.val) := by
    change ratio cv (orderValue (rankValue m)) = ratio cv (orderValue (rankValue n))
    rw [hom, hon]
    unfold ratio
    have hmp : 0 < (m : ℚ)^2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
    have hnp : 0 < (n : ℚ)^2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
    apply (div_eq_div_iff hmp.ne' hnp.ne').mpr
    exact_mod_cast heq
  have hij := (ratio_strictMono cv h).injective he
  have hmn' := congrArg (fun z : Fin 15646 => orderValue z.val) hij
  change orderValue (rankValue m) = orderValue (rankValue n) at hmn'
  rw [hom, hon] at hmn'
  omega

theorem orderValue_zero : orderValue 0 = 15646 := by decide +kernel

theorem ratio_min (cv : ℕ → ℕ) (h : Witness cv) (m : ℕ)
    (hm : 2 ≤ m) (hm' : m < 15648) :
    ratio cv 15646 ≤ ratio cv m := by
  obtain ⟨hrm, hom⟩ := h.covered m hm hm'
  have hle := (ratio_strictMono cv h).monotone
    (Fin.zero_le (⟨rankValue m, hrm⟩ : Fin 15646))
  simpa only [Fin.val_zero, orderValue_zero, hom] using hle

end OMA.A38098SquareRatioH1.FiniteRatios

namespace OMA.A38098SquareRatioH1.FiniteRatios

def indexCorrect (cv : ℕ → ℕ) (i : ℕ) : Prop :=
  i < 15646 →
    (2 ≤ orderValue i ∧ orderValue i ≤ 15647) ∧
    (i < 15645 → cv (orderValue i) * (orderValue (i+1))^2 <
      cv (orderValue (i+1)) * (orderValue i)^2) ∧
    (rankValue (i+2) < 15646 ∧ orderValue (rankValue (i+2)) = i+2)

def blockCorrect (cv : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ i : Fin 256, indexCorrect cv (256*b+i.val)

theorem witness_of_blocks (cv : ℕ → ℕ) (h : ∀ b : ℕ, b < 62 → blockCorrect cv b) :
    Witness cv := by
  have hi (i : ℕ) (hi : i < 15646) : indexCorrect cv i := by
    have hb := h (i / 256) (by omega) (⟨i % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256)
    have heq : 256*(i/256)+i%256 = i := by omega
    simpa only [heq] using hb
  refine ⟨fun i hlt => (hi i hlt hlt).1, fun i hlt => (hi i (by omega) (by omega)).2.1 hlt, ?_⟩
  intro m hm hn
  have h := (hi (m-2) (by omega) (by omega)).2.2
  simpa only [Nat.sub_add_cancel hm] using h

end OMA.A38098SquareRatioH1.FiniteRatios

namespace OMA.A38098SquareRatioH1.FiniteRatios

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock0_lifted : PLift (blockCorrect countValue 0) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock0 : blockCorrect countValue 0 := ratioBlock0_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock1_lifted : PLift (blockCorrect countValue 1) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock1 : blockCorrect countValue 1 := ratioBlock1_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock2_lifted : PLift (blockCorrect countValue 2) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock2 : blockCorrect countValue 2 := ratioBlock2_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock3_lifted : PLift (blockCorrect countValue 3) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock3 : blockCorrect countValue 3 := ratioBlock3_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock4_lifted : PLift (blockCorrect countValue 4) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock4 : blockCorrect countValue 4 := ratioBlock4_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock5_lifted : PLift (blockCorrect countValue 5) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock5 : blockCorrect countValue 5 := ratioBlock5_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock6_lifted : PLift (blockCorrect countValue 6) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock6 : blockCorrect countValue 6 := ratioBlock6_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock7_lifted : PLift (blockCorrect countValue 7) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock7 : blockCorrect countValue 7 := ratioBlock7_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock8_lifted : PLift (blockCorrect countValue 8) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock8 : blockCorrect countValue 8 := ratioBlock8_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock9_lifted : PLift (blockCorrect countValue 9) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock9 : blockCorrect countValue 9 := ratioBlock9_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock10_lifted : PLift (blockCorrect countValue 10) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock10 : blockCorrect countValue 10 := ratioBlock10_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock11_lifted : PLift (blockCorrect countValue 11) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock11 : blockCorrect countValue 11 := ratioBlock11_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock12_lifted : PLift (blockCorrect countValue 12) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock12 : blockCorrect countValue 12 := ratioBlock12_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock13_lifted : PLift (blockCorrect countValue 13) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock13 : blockCorrect countValue 13 := ratioBlock13_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock14_lifted : PLift (blockCorrect countValue 14) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock14 : blockCorrect countValue 14 := ratioBlock14_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock15_lifted : PLift (blockCorrect countValue 15) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock15 : blockCorrect countValue 15 := ratioBlock15_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock16_lifted : PLift (blockCorrect countValue 16) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock16 : blockCorrect countValue 16 := ratioBlock16_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock17_lifted : PLift (blockCorrect countValue 17) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock17 : blockCorrect countValue 17 := ratioBlock17_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock18_lifted : PLift (blockCorrect countValue 18) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock18 : blockCorrect countValue 18 := ratioBlock18_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock19_lifted : PLift (blockCorrect countValue 19) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock19 : blockCorrect countValue 19 := ratioBlock19_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock20_lifted : PLift (blockCorrect countValue 20) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock20 : blockCorrect countValue 20 := ratioBlock20_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock21_lifted : PLift (blockCorrect countValue 21) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock21 : blockCorrect countValue 21 := ratioBlock21_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock22_lifted : PLift (blockCorrect countValue 22) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock22 : blockCorrect countValue 22 := ratioBlock22_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock23_lifted : PLift (blockCorrect countValue 23) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock23 : blockCorrect countValue 23 := ratioBlock23_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock24_lifted : PLift (blockCorrect countValue 24) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock24 : blockCorrect countValue 24 := ratioBlock24_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock25_lifted : PLift (blockCorrect countValue 25) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock25 : blockCorrect countValue 25 := ratioBlock25_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock26_lifted : PLift (blockCorrect countValue 26) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock26 : blockCorrect countValue 26 := ratioBlock26_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock27_lifted : PLift (blockCorrect countValue 27) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock27 : blockCorrect countValue 27 := ratioBlock27_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock28_lifted : PLift (blockCorrect countValue 28) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock28 : blockCorrect countValue 28 := ratioBlock28_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock29_lifted : PLift (blockCorrect countValue 29) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock29 : blockCorrect countValue 29 := ratioBlock29_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock30_lifted : PLift (blockCorrect countValue 30) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock30 : blockCorrect countValue 30 := ratioBlock30_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock31_lifted : PLift (blockCorrect countValue 31) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock31 : blockCorrect countValue 31 := ratioBlock31_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock32_lifted : PLift (blockCorrect countValue 32) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock32 : blockCorrect countValue 32 := ratioBlock32_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock33_lifted : PLift (blockCorrect countValue 33) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock33 : blockCorrect countValue 33 := ratioBlock33_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock34_lifted : PLift (blockCorrect countValue 34) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock34 : blockCorrect countValue 34 := ratioBlock34_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock35_lifted : PLift (blockCorrect countValue 35) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock35 : blockCorrect countValue 35 := ratioBlock35_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock36_lifted : PLift (blockCorrect countValue 36) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock36 : blockCorrect countValue 36 := ratioBlock36_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock37_lifted : PLift (blockCorrect countValue 37) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock37 : blockCorrect countValue 37 := ratioBlock37_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock38_lifted : PLift (blockCorrect countValue 38) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock38 : blockCorrect countValue 38 := ratioBlock38_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock39_lifted : PLift (blockCorrect countValue 39) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock39 : blockCorrect countValue 39 := ratioBlock39_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock40_lifted : PLift (blockCorrect countValue 40) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock40 : blockCorrect countValue 40 := ratioBlock40_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock41_lifted : PLift (blockCorrect countValue 41) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock41 : blockCorrect countValue 41 := ratioBlock41_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock42_lifted : PLift (blockCorrect countValue 42) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock42 : blockCorrect countValue 42 := ratioBlock42_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock43_lifted : PLift (blockCorrect countValue 43) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock43 : blockCorrect countValue 43 := ratioBlock43_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock44_lifted : PLift (blockCorrect countValue 44) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock44 : blockCorrect countValue 44 := ratioBlock44_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock45_lifted : PLift (blockCorrect countValue 45) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock45 : blockCorrect countValue 45 := ratioBlock45_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock46_lifted : PLift (blockCorrect countValue 46) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock46 : blockCorrect countValue 46 := ratioBlock46_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock47_lifted : PLift (blockCorrect countValue 47) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock47 : blockCorrect countValue 47 := ratioBlock47_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock48_lifted : PLift (blockCorrect countValue 48) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock48 : blockCorrect countValue 48 := ratioBlock48_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock49_lifted : PLift (blockCorrect countValue 49) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock49 : blockCorrect countValue 49 := ratioBlock49_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock50_lifted : PLift (blockCorrect countValue 50) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock50 : blockCorrect countValue 50 := ratioBlock50_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock51_lifted : PLift (blockCorrect countValue 51) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock51 : blockCorrect countValue 51 := ratioBlock51_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock52_lifted : PLift (blockCorrect countValue 52) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock52 : blockCorrect countValue 52 := ratioBlock52_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock53_lifted : PLift (blockCorrect countValue 53) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock53 : blockCorrect countValue 53 := ratioBlock53_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock54_lifted : PLift (blockCorrect countValue 54) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock54 : blockCorrect countValue 54 := ratioBlock54_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock55_lifted : PLift (blockCorrect countValue 55) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock55 : blockCorrect countValue 55 := ratioBlock55_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock56_lifted : PLift (blockCorrect countValue 56) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock56 : blockCorrect countValue 56 := ratioBlock56_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock57_lifted : PLift (blockCorrect countValue 57) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock57 : blockCorrect countValue 57 := ratioBlock57_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock58_lifted : PLift (blockCorrect countValue 58) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock58 : blockCorrect countValue 58 := ratioBlock58_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock59_lifted : PLift (blockCorrect countValue 59) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock59 : blockCorrect countValue 59 := ratioBlock59_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock60_lifted : PLift (blockCorrect countValue 60) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock60 : blockCorrect countValue 60 := ratioBlock60_lifted.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
def ratioBlock61_lifted : PLift (blockCorrect countValue 61) := by
  refine ⟨?_⟩
  unfold blockCorrect indexCorrect
  decide +kernel

theorem ratioBlock61 : blockCorrect countValue 61 := ratioBlock61_lifted.down

theorem ratioBlocks : ∀ b : Fin 62, blockCorrect countValue b.val :=
  Fin.cases ratioBlock0 (Fin.cases ratioBlock1 (Fin.cases ratioBlock2 (Fin.cases ratioBlock3 (Fin.cases ratioBlock4 (Fin.cases ratioBlock5 (Fin.cases ratioBlock6 (Fin.cases ratioBlock7 (Fin.cases ratioBlock8 (Fin.cases ratioBlock9 (Fin.cases ratioBlock10 (Fin.cases ratioBlock11 (Fin.cases ratioBlock12 (Fin.cases ratioBlock13 (Fin.cases ratioBlock14 (Fin.cases ratioBlock15 (Fin.cases ratioBlock16 (Fin.cases ratioBlock17 (Fin.cases ratioBlock18 (Fin.cases ratioBlock19 (Fin.cases ratioBlock20 (Fin.cases ratioBlock21 (Fin.cases ratioBlock22 (Fin.cases ratioBlock23 (Fin.cases ratioBlock24 (Fin.cases ratioBlock25 (Fin.cases ratioBlock26 (Fin.cases ratioBlock27 (Fin.cases ratioBlock28 (Fin.cases ratioBlock29 (Fin.cases ratioBlock30 (Fin.cases ratioBlock31 (Fin.cases ratioBlock32 (Fin.cases ratioBlock33 (Fin.cases ratioBlock34 (Fin.cases ratioBlock35 (Fin.cases ratioBlock36 (Fin.cases ratioBlock37 (Fin.cases ratioBlock38 (Fin.cases ratioBlock39 (Fin.cases ratioBlock40 (Fin.cases ratioBlock41 (Fin.cases ratioBlock42 (Fin.cases ratioBlock43 (Fin.cases ratioBlock44 (Fin.cases ratioBlock45 (Fin.cases ratioBlock46 (Fin.cases ratioBlock47 (Fin.cases ratioBlock48 (Fin.cases ratioBlock49 (Fin.cases ratioBlock50 (Fin.cases ratioBlock51 (Fin.cases ratioBlock52 (Fin.cases ratioBlock53 (Fin.cases ratioBlock54 (Fin.cases ratioBlock55 (Fin.cases ratioBlock56 (Fin.cases ratioBlock57 (Fin.cases ratioBlock58 (Fin.cases ratioBlock59 (Fin.cases ratioBlock60 (Fin.cases ratioBlock61 (fun i => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem finiteWitness : Witness countValue :=
  witness_of_blocks countValue (fun b hb => ratioBlocks ⟨b,hb⟩)

theorem numeric_cross_ne (m n : ℕ) (hm : 2 ≤ m) (hmn : m < n) (hn : n < 15648) :
    countValue m * n^2 ≠ countValue n * m^2 :=
  cross_ne countValue finiteWitness m n hm hmn hn

end OMA.A38098SquareRatioH1.FiniteRatios


theorem OMA.solution : OMA.R_OeisA38098_conjecture2_R2.H1 := by
  intro m n hm hm' hmn hn _hc
  rw [OMA.A38098SquareRatioH1.primeCounting_sq m (by omega),
    OMA.A38098SquareRatioH1.primeCounting_sq n (by omega)]
  exact OMA.A38098SquareRatioH1.FiniteRatios.numeric_cross_ne m n hm hmn hn
