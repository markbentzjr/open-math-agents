import OMAStatements.S_oeis_a367342
import Mathlib

/-! Proof. Let `s = k + 10 (k % 10)` and `D = msd s`, with `D·P ≤ s < (D+1)·P`, `P = 10^e ≥ 10`.
* If `s + D < (D+1) P` then `y = D` is a successor digit; if `D ≤ 8` then `y = D + 1` is one
  (`s + D + 1` stays below `(D+2) P`); if `s + 1 = 10 P` then `y = 1` is one. Otherwise
  `10 P - 9 ≤ s ≤ 10 P - 2`, and reading off the last digit gives `k = 10 P - 10 - 9 d` with
  `1 ≤ d ≤ 8`.
* Conversely, for `k = 10^L - 10 - 9 d` the numbers `s + y` have most significant digit `9`
  (when `d + y ≤ 9`) or `1` (when `d + y ≥ 10`), never `y`.
So the positive integers without a comma-successor are `f k = 10^(k/8 + 2) - 82 + 9 (k % 8)`,
`k = 0, 1, …`, in increasing order, and `9 a(n) = f (n - 1)` by induction on the definition. -/

namespace OMA.P367342

open OMA.S_oeis_a367342

lemma msd_eq {m c e : ℕ} (hc1 : 1 ≤ c) (hc9 : c ≤ 9) (h1 : c * 10 ^ e ≤ m)
    (h2 : m < (c + 1) * 10 ^ e) : msd m = c := by
  have hpos : 0 < 10 ^ e := by positivity
  have hm : m ≠ 0 := by intro h; subst h; nlinarith
  have hlog : Nat.log 10 m = e := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hm⟩)]
    constructor
    · nlinarith
    · calc m < (c + 1) * 10 ^ e := h2
        _ ≤ 10 * 10 ^ e := Nat.mul_le_mul_right _ (by omega)
        _ = 10 ^ (e + 1) := by ring
  unfold msd
  rw [hlog]
  exact Nat.div_eq_of_lt_le h1 h2

lemma msd_spec {m : ℕ} (hm : 0 < m) :
    1 ≤ msd m ∧ msd m ≤ 9 ∧ msd m * 10 ^ Nat.log 10 m ≤ m ∧
      m < (msd m + 1) * 10 ^ Nat.log 10 m := by
  set e := Nat.log 10 m with he
  have hlo : 10 ^ e ≤ m := Nat.pow_log_le_self 10 (by omega)
  have hhi : m < 10 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hpos : 0 < 10 ^ e := by positivity
  have hdm := Nat.div_add_mod m (10 ^ e)
  have hmod := Nat.mod_lt m hpos
  have hpow : 10 ^ (e + 1) = 10 * 10 ^ e := by ring
  unfold msd
  rw [← he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  · have : m / 10 ^ e < 10 := by
      rw [Nat.div_lt_iff_lt_mul hpos]; omega
    omega
  · exact Nat.div_mul_le_self m (10 ^ e)
  · nlinarith

/-- The positive integers without a comma-successor are exactly the `10^L - 10 - 9d`. -/
lemma char (k : ℕ) (hk : 0 < k) :
    ¬ HasCommaSuccessor k ↔ ∃ L d : ℕ, 2 ≤ L ∧ 1 ≤ d ∧ d ≤ 8 ∧ k = 10 ^ L - 10 - 9 * d := by
  constructor
  · intro hno
    have hsucc : ∀ y, 1 ≤ y → y ≤ 9 → msd (k + 10 * (k % 10) + y) ≠ y :=
      fun y h1 h9 h => hno ⟨y, h1, h9, h⟩
    set s := k + 10 * (k % 10) with hs
    have hs11 : 10 ≤ s := by omega
    obtain ⟨hD1, hD9, hDlo, hDhi⟩ := msd_spec (show 0 < s by omega)
    set e := Nat.log 10 s with he
    set D := msd s with hD
    have hPpos : 0 < 10 ^ e := by positivity
    have hPhi : s < 10 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
    have hpow : 10 ^ (e + 1) = 10 * 10 ^ e := by ring
    have he1 : 1 ≤ e := by
      by_contra h0
      have h00 : e = 0 := by omega
      rw [h00] at hPhi; norm_num at hPhi; omega
    have hP10 : 10 ≤ 10 ^ e := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ e := Nat.pow_le_pow_right (by norm_num) he1
    -- step 1: s + D reaches the next leading-digit boundary
    have h1 : (D + 1) * 10 ^ e ≤ s + D := by
      by_contra hlt
      exact hsucc D hD1 hD9 (msd_eq (e := e) hD1 hD9 (by linarith) (not_le.mp hlt))
    -- step 2: the leading digit is 9
    have h2 : D = 9 := by
      by_contra hne
      have hD8 : D ≤ 8 := by omega
      exact hsucc (D + 1) (by omega) (by omega)
        (msd_eq (e := e) (by omega) (by omega) (by linarith) (by nlinarith))
    rw [h2] at h1 hDhi
    -- step 3: s + 1 is not a power of 10
    have h3 : s + 2 ≤ 10 * 10 ^ e := by
      by_contra hlt
      have hs1 : s + 1 = 10 ^ (e + 1) := by omega
      have hne1 := hsucc 1 le_rfl (by norm_num)
      rw [hs1] at hne1
      have hpos1 : 0 < 10 ^ (e + 1) := by positivity
      exact hne1 (msd_eq (e := e + 1) le_rfl (by norm_num) (by omega) (by omega))
    refine ⟨e + 1, k % 10, by omega, ?_, ?_, ?_⟩
    · omega
    · omega
    · rw [hpow]; omega
  · rintro ⟨L, d, hL, hd1, hd8, rfl⟩ ⟨y, hy1, hy9, hy⟩
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hQ : 10 ≤ 10 ^ L' := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ L' := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 10 ^ (L' + 1) = 10 * 10 ^ L' := by ring
    rw [hpow] at hy
    generalize hQdef : 10 ^ L' = Q at hy hQ
    have hmod : (10 * Q - 10 - 9 * d) % 10 = d := by omega
    rw [hmod] at hy
    by_cases hdy : d + y ≤ 9
    · have := msd_eq (m := 10 * Q - 10 - 9 * d + 10 * d + y) (c := 9) (e := L') (by norm_num)
        le_rfl (by rw [hQdef]; omega) (by rw [hQdef]; omega)
      omega
    · have := msd_eq (m := 10 * Q - 10 - 9 * d + 10 * d + y) (c := 1) (e := L' + 1) le_rfl
        (by norm_num) (by rw [hpow, hQdef]; omega) (by rw [hpow, hQdef]; omega)
      omega

/-- The positive integers without a comma-successor, in increasing order. -/
def f (k : ℕ) : ℕ := 10 ^ (k / 8 + 2) - 82 + 9 * (k % 8)

lemma f_mono : StrictMono f := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold f
  have h100 : 100 ≤ 10 ^ (k / 8 + 2) := by
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ (k / 8 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases h7 : k % 8 = 7
  · have hq : (k + 1) / 8 = k / 8 + 1 := by omega
    have hr : (k + 1) % 8 = 0 := by omega
    rw [hq, hr, h7, show k / 8 + 1 + 2 = (k / 8 + 2) + 1 by ring, pow_succ 10 (k / 8 + 2)]
    omega
  · have hq : (k + 1) / 8 = k / 8 := by omega
    have hr : (k + 1) % 8 = k % 8 + 1 := by omega
    rw [hq, hr]
    omega

lemma S_iff (m : ℕ) : (0 < m ∧ ¬ HasCommaSuccessor m) ↔ ∃ k, f k = m := by
  constructor
  · rintro ⟨hm, hno⟩
    obtain ⟨L, d, hL, hd1, hd8, rfl⟩ := (char m hm).mp hno
    refine ⟨8 * (L - 2) + (8 - d), ?_⟩
    unfold f
    have hq : (8 * (L - 2) + (8 - d)) / 8 + 2 = L := by omega
    have hr : (8 * (L - 2) + (8 - d)) % 8 = 8 - d := by omega
    rw [hq, hr]
    have h100 : 100 ≤ 10 ^ L := by
      calc 100 = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    omega
  · rintro ⟨k, rfl⟩
    have h100 : 100 ≤ 10 ^ (k / 8 + 2) := by
      calc 100 = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ (k / 8 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < f k := by unfold f; omega
    refine ⟨hpos, (char (f k) hpos).mpr ⟨k / 8 + 2, 8 - k % 8, by omega, by omega, by omega, ?_⟩⟩
    unfold f
    omega

open Classical in
lemma nth_eq_f (k : ℕ) : Nat.nth (fun m => 0 < m ∧ ¬ HasCommaSuccessor m) k = f k := by
  have hp : 0 < f k ∧ ¬ HasCommaSuccessor (f k) := (S_iff (f k)).mpr ⟨k, rfl⟩
  have hcount : Nat.count (fun m => 0 < m ∧ ¬ HasCommaSuccessor m) (f k) = k := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (f k)).filter (fun m => 0 < m ∧ ¬ HasCommaSuccessor m) =
        (Finset.range k).image f := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hm, hpm⟩
        obtain ⟨j, rfl⟩ := (S_iff m).mp hpm
        exact ⟨j, f_mono.lt_iff_lt.mp hm, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨f_mono hj, (S_iff _).mpr ⟨j, rfl⟩⟩
    rw [hset, Finset.card_image_of_injective _ f_mono.injective, Finset.card_range]
  have := Nat.nth_count (p := fun m => 0 < m ∧ ¬ HasCommaSuccessor m) hp
  rw [hcount] at this
  exact this

lemma a_closed : ∀ n : ℕ, 1 ≤ n → 9 * a n = f (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [a]
    by_cases h8 : n ≤ 8
    · rw [dif_pos h8]
      unfold f
      have hq : (n - 1) / 8 = 0 := by omega
      have hr : (n - 1) % 8 = n - 1 := by omega
      have h100 : 10 ^ (0 + 2) = 100 := by norm_num
      rw [hq, hr, h100]
      omega
    · rw [dif_neg h8]
      have hih := ih (n - 8) (by omega) (by omega)
      unfold f at hih ⊢
      have hq : (n - 8 - 1) / 8 + 2 = (n - 1) / 8 + 1 := by omega
      have hr : (n - 8 - 1) % 8 = (n - 1) % 8 := by omega
      rw [hq, hr] at hih
      have hq' : (n - 1) / 8 + 2 = ((n - 1) / 8 + 1) + 1 := by ring
      rw [hq', pow_succ 10 ((n - 1) / 8 + 1)]
      have h100 : 100 ≤ 10 ^ ((n - 1) / 8 + 1) := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ 10 ^ ((n - 1) / 8 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

end OMA.P367342

open OMA.S_oeis_a367342 OMA.P367342 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367342.main := by
  intro n hn
  rw [a_closed n hn]
  unfold A367341
  rw [nth_eq_f]
