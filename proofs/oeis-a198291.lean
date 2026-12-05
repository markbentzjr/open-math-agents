import OMAStatements.S_oeis_a198291
import Mathlib

/-!
Proof of Greathouse's remark: under Dickson's conjecture, a(n) exists.

Take a prime `r > 2^(n+1)`, let `F` be the product of the odd numbers `≤ n`, and choose `B`
(Chinese remainder theorem) with `B ≡ F (mod 2F)`, `B ≡ 2^(n+1) (mod r)` and `B ≥ 2^(n+1) + 2r`.
Put `A = r * n!` and apply Dickson to the forms `A m + (B - 2^x)`, `x = 1..n`. They are admissible:
for `q = 2` take `m = 0` (`B` is odd); for `q = r` take `m = 0`, since `r ∣ B - 2^x` would give
`r ∣ 2^(n+1-x) - 1 < r`; for any other odd prime `q` pick `m` with `q ∣ A m + B` (if `q ∣ A` then
`q ≤ n`, so `q ∣ F ∣ B` and `m = 0`; otherwise `A` is invertible mod `q`), and then `q ∣ A m + B - 2^x`
would give `q ∣ 2^x`. With `k = A m + B`, each `|2^x - k| = A m + B - 2^x` is prime, while
`|2^(n+1) - k| = r (n! m + t)` with `B - 2^(n+1) = r t`, `t ≥ 2`, is composite.
-/

namespace OMA.A198291Proof

open OMA.S_oeis_a198291

theorem key : Dickson → ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, Good n k := by
  intro hD n hn
  obtain ⟨r, hr1, hrp⟩ := Nat.exists_infinite_primes (2 ^ (n + 1) + 1)
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hr2 : r ≠ 2 := by intro h; omega
  -- F = product of the odd numbers ≤ n
  obtain ⟨F, hFdef⟩ : ∃ F, F = ∏ i ∈ (Finset.range (n + 1)).filter Odd, i := ⟨_, rfl⟩
  have hFodd : Odd F := by
    rw [hFdef]
    exact Finset.prod_induction _ (fun x => Odd x) (fun a b ha hb => ha.mul hb) odd_one
      (fun i hi => (Finset.mem_filter.1 hi).2)
  have hFpos : 0 < F := hFodd.pos
  have hrF : ¬ r ∣ 2 * F := by
    intro h
    rcases (Nat.Prime.dvd_mul hrp).1 h with h2 | h2
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
    · rw [hFdef] at h2
      obtain ⟨i, hi, hri⟩ := hrp.prime.exists_mem_finset_dvd h2
      have hi' := Finset.mem_filter.1 hi
      have hipos : 0 < i := hi'.2.pos
      have := Nat.le_of_dvd hipos hri
      have := Finset.mem_range.1 hi'.1
      omega
  have hco : Nat.Coprime (2 * F) r :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hrp).2 hrF)
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hco F (2 ^ (n + 1))
  obtain ⟨B, hBdef⟩ : ∃ B, B = c + 2 * F * (r * (2 ^ (n + 1) + 2 * r)) := ⟨_, rfl⟩
  have hB1 : B ≡ F [MOD 2 * F] := by
    show B % (2 * F) = F % (2 * F)
    rw [hBdef, Nat.add_mul_mod_self_left]; exact hc1
  have hBr : B ≡ 2 ^ (n + 1) [MOD r] := by
    show B % r = 2 ^ (n + 1) % r
    have : B = c + r * (2 * F * (2 ^ (n + 1) + 2 * r)) := by rw [hBdef]; ring
    rw [this, Nat.add_mul_mod_self_left]; exact hc2
  have hBodd : B % 2 = 1 := by
    have h : B % 2 = F % 2 := Nat.ModEq.of_dvd (dvd_mul_right 2 F) hB1
    rw [h]; exact Nat.odd_iff.1 hFodd
  have hBlarge : 2 ^ (n + 1) + 2 * r ≤ B := by
    have h1 : 0 < 2 * F * r := Nat.mul_pos (Nat.mul_pos (by norm_num) hFpos) hrp.pos
    have h2 : 2 * F * (r * (2 ^ (n + 1) + 2 * r)) = (2 * F * r) * (2 ^ (n + 1) + 2 * r) := by ring
    have h3 : 2 ^ (n + 1) + 2 * r ≤ (2 * F * r) * (2 ^ (n + 1) + 2 * r) :=
      Nat.le_mul_of_pos_left _ h1
    omega
  have hrB : r ∣ B - 2 ^ (n + 1) := (Nat.modEq_iff_dvd' (by omega)).1 hBr.symm
  have hxB : ∀ x, x ≤ n + 1 → 2 ^ x ≤ B := by
    intro x hx
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx
    omega
  obtain ⟨A, hA⟩ : ∃ A, A = r * n.factorial := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; exact Nat.mul_pos hrp.pos (Nat.factorial_pos n)
  let L : Finset (ℕ × ℕ) := (Finset.Icc 1 n).image (fun x => (A, B - 2 ^ x))
  have hL1 : ∀ p ∈ L, 1 ≤ p.1 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    exact hApos
  have hkey : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ m, q ∣ A * m + B →
      ∀ p ∈ L, ¬ q ∣ p.1 * m + p.2 := by
    intro q hq hq2 m hdiv p hp hdp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.1 hx
    have hxle := hxB x (by omega)
    dsimp only at hdp
    have h3 : A * m + B = (A * m + (B - 2 ^ x)) + 2 ^ x := by omega
    rw [h3] at hdiv
    have h4 : q ∣ 2 ^ x := (Nat.dvd_add_right hdp).1 hdiv
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h4))
  have hadm : ∀ q : ℕ, q.Prime → ∃ m : ℕ, ∀ p ∈ L, ¬ q ∣ p.1 * m + p.2 := by
    intro q hq
    by_cases hq2 : q = 2
    · subst hq2
      refine ⟨0, ?_⟩
      intro p hp hdp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.1 hx
      have hxle := hxB x (by omega)
      dsimp only at hdp
      rw [mul_zero, zero_add] at hdp
      have hev : 2 ∣ 2 ^ x := dvd_pow_self 2 (by omega)
      have h3 : B = (B - 2 ^ x) + 2 ^ x := by omega
      have : 2 ∣ B := by rw [h3]; exact dvd_add hdp hev
      omega
    by_cases hqr : q = r
    · subst hqr
      refine ⟨0, ?_⟩
      intro p hp hdp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.1 hx
      have hxle := hxB x (by omega)
      have hxle' : 2 ^ x ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      dsimp only at hdp
      rw [mul_zero, zero_add] at hdp
      have hd : q ∣ 2 ^ (n + 1) - 2 ^ x := by
        have h3 : 2 ^ (n + 1) - 2 ^ x = (B - 2 ^ x) - (B - 2 ^ (n + 1)) := by omega
        rw [h3]; exact Nat.dvd_sub hdp hrB
      have e : 2 ^ (n + 1) = 2 ^ x * 2 ^ (n + 1 - x) := by
        rw [← pow_add]; congr 1; omega
      have h4 : 2 ^ (n + 1) - 2 ^ x = 2 ^ x * (2 ^ (n + 1 - x) - 1) := by
        rw [e, Nat.mul_sub_one]
      rw [h4] at hd
      rcases (Nat.Prime.dvd_mul hrp).1 hd with h5 | h5
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 (hrp.dvd_of_dvd_pow h5))
      · have h6 : 2 ≤ 2 ^ (n + 1 - x) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n + 1 - x) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h7 : 2 ^ (n + 1 - x) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := Nat.le_of_dvd (by omega) h5
        omega
    by_cases hqA : q ∣ A
    · refine ⟨0, hkey q hq hq2 0 ?_⟩
      have hqn : q ∣ n.factorial := by
        rw [hA] at hqA
        rcases (Nat.Prime.dvd_mul hq).1 hqA with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hrp).1 h) hqr
        · exact h
      have hqle : q ≤ n := (Nat.Prime.dvd_factorial hq).1 hqn
      have hqodd : Odd q := hq.odd_of_ne_two hq2
      have hqF : q ∣ F := by
        rw [hFdef]
        exact Finset.dvd_prod_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hqodd⟩)
      have hBq : B ≡ F [MOD q] := Nat.ModEq.of_dvd (dvd_mul_of_dvd_right hqF 2) hB1
      rw [mul_zero, zero_add]
      exact Nat.modEq_zero_iff_dvd.1 (hBq.trans (Nat.modEq_zero_iff_dvd.2 hqF))
    · haveI := Fact.mk hq
      have hA0 : (A : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqA
      refine ⟨((-(B : ZMod q)) * (A : ZMod q)⁻¹).val, hkey q hq hq2 _ ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [mul_comm (-(B : ZMod q)), ← mul_assoc, mul_inv_cancel₀ hA0, one_mul, neg_add_cancel]
  obtain ⟨m, hm⟩ := hD L hL1 hadm
  obtain ⟨t, ht⟩ := hrB
  have ht2 : 2 ≤ t := by
    have h1 : r * 2 ≤ r * t := by omega
    exact Nat.le_of_mul_le_mul_left h1 hrp.pos
  refine ⟨A * m + B, ?_⟩
  unfold Good
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.1 hx
    have hxle := hxB x (by omega)
    have hpr := hm (A, B - 2 ^ x) (Finset.mem_image.2 ⟨x, hx, rfl⟩)
    have h5 : ((2 : ℤ) ^ x - ((A * m + B : ℕ) : ℤ)) =
        -(((A * m + (B - 2 ^ x)) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hxle]; ring
    rw [h5, Int.natAbs_neg, Int.natAbs_natCast]
    exact hpr
  · have hxle := hxB (n + 1) le_rfl
    have hB' : B = r * t + 2 ^ (n + 1) := by omega
    have h5 : ((2 : ℤ) ^ (n + 1) - ((A * m + B : ℕ) : ℤ)) =
        -((r * (n.factorial * m + t) : ℕ) : ℤ) := by
      rw [hB', hA]; push_cast; ring
    rw [h5, Int.natAbs_neg, Int.natAbs_natCast]
    have := hrp.two_le
    have h6 : 1 ≤ n.factorial * m + t := by omega
    nlinarith
  · have hxle := hxB (n + 1) le_rfl
    have hB' : B = r * t + 2 ^ (n + 1) := by omega
    have h5 : ((2 : ℤ) ^ (n + 1) - ((A * m + B : ℕ) : ℤ)) =
        -((r * (n.factorial * m + t) : ℕ) : ℤ) := by
      rw [hB', hA]; push_cast; ring
    rw [h5, Int.natAbs_neg, Int.natAbs_natCast]
    exact Nat.not_prime_mul hrp.one_lt.ne' (by omega)

end OMA.A198291Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a198291.main := by
  exact OMA.A198291Proof.key
