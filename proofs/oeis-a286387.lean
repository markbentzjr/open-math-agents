import OMAStatements.S_oeis_a286387
import Mathlib

/-!
# A286387: `stern (n^2)` depends only on the odd part of `n`

`stern (2 m) = stern m`, so `stern (4^e x) = stern x`. For `i = 2^e o` with `o` odd,
`i^2 = 4^e o^2`, hence `a i = stern (o^2)`, while `A103391 (1 + i) = (o + 3) / 2`, which
determines the odd number `o`. For `i = 0` the value `A103391 1 = 1` is smaller than every
`(o + 3) / 2`. So equal values of `A103391 (1 + ·)` mean both arguments are `0` or have the same
odd part, and in both cases the values of `a` agree.
-/

open OMA.S_oeis_a286387

theorem OMA.stern_two_mul286387 (m : ℕ) : stern (2 * m) = stern m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e, stern]
    have h1 : (2 * k + 2) % 2 = 0 := by omega
    have h2 : (2 * k + 2) / 2 = k + 1 := by omega
    rw [if_pos h1, h2]

theorem OMA.stern_four_pow286387 (e x : ℕ) : stern (4 ^ e * x) = stern x := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h : 4 ^ (e + 1) * x = 2 * (2 * (4 ^ e * x)) := by ring
    rw [h, OMA.stern_two_mul286387, OMA.stern_two_mul286387, ih]

/-- For `i = 2^e o` with `o` odd: `a i = stern (o^2)` and `A103391 (1 + i) = (o + 3) / 2`. -/
theorem OMA.odd_part286387 (i : ℕ) (hi : i ≠ 0) :
    ∃ o : ℕ, Odd o ∧ a i = stern (o ^ 2) ∧ A103391 (1 + i) = (o + 3) / 2 := by
  obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hi
  refine ⟨o, ho, ?_, ?_⟩
  · unfold a
    have h : (2 ^ e * o) ^ 2 = 4 ^ e * o ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm e 2, pow_mul]
      norm_num
    rw [h, OMA.stern_four_pow286387]
  · unfold A103391
    have h1 : ¬ (1 + 2 ^ e * o = 1) := by omega
    have ho2 : ¬ (2 ∣ o) := by
      intro hd
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
    have hv : padicValNat 2 (2 ^ e * o) = e := by
      have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have ho0 : o ≠ 0 := by
        rintro rfl
        exact ho2 (dvd_zero 2)
      rw [padicValNat.mul (by positivity) ho0, padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd ho2, add_zero]
    rw [if_neg h1, show 1 + 2 ^ e * o - 1 = 2 ^ e * o by omega, hv,
      Nat.mul_div_cancel_left o (by positivity)]

theorem OMA.solution : type_of% @OMA.S_oeis_a286387.main := by
  intro i j h
  rcases Nat.eq_zero_or_pos i with hi | hi
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · rw [hi, hj]
    · exfalso
      obtain ⟨o, ho, -, h2⟩ := OMA.odd_part286387 j hj.ne'
      rw [hi, h2] at h
      have h3 : A103391 (1 + 0) = 1 := by
        unfold A103391
        simp
      rw [h3] at h
      obtain ⟨t, rfl⟩ := ho
      omega
  · obtain ⟨o, ho, h1, h2⟩ := OMA.odd_part286387 i hi.ne'
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exfalso
      rw [hj, h2] at h
      have h3 : A103391 (1 + 0) = 1 := by
        unfold A103391
        simp
      rw [h3] at h
      obtain ⟨t, rfl⟩ := ho
      omega
    · obtain ⟨o', ho', h1', h2'⟩ := OMA.odd_part286387 j hj.ne'
      rw [h2, h2'] at h
      have heq : o = o' := by
        obtain ⟨t, rfl⟩ := ho
        obtain ⟨t', rfl⟩ := ho'
        omega
      rw [h1, h1', heq]
