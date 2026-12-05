import OMAReductions.R_oeis_a080262_R1_H2_R1
import Mathlib

open OMA.S_oeis_a080262

/-! An even perfect power `a^b` with `b ≥ 2` is divisible by `4`; `x` and `x + 2` cannot both be. -/

lemma OMA.A080262.four_dvd {m : ℕ} (hm : Even m) (h : IsPerfectPower m) : 4 ∣ m := by
  obtain ⟨a, b, _, hb, rfl⟩ := h
  have ha : 2 ∣ a := by
    have : 2 ∣ a ^ b := even_iff_two_dvd.mp hm
    exact Nat.prime_two.dvd_of_dvd_pow this
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨t, rfl⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
  exact ⟨2 ^ t * c ^ (t + 2), by ring⟩

theorem OMA.solution : OMA.R_oeis_a080262_R1_H2_R1.H1 := by
  intro x _ he hp hp2
  have h1 := OMA.A080262.four_dvd he hp
  have h2 := OMA.A080262.four_dvd (by rcases he with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩) hp2
  omega
