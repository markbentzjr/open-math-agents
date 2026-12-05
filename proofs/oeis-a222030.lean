import OMAStatements.S_oeis_a222030
import Mathlib

/-! Proof. The quarter squares are `qs (2k) = k ^ 2` and `qs (2k + 1) = k (k + 1)`, so the gaps
`(qs m, qs (m + 1))` for `m ≥ 3` are exactly the intervals `(n (n - 1), n ^ 2)` and
`(n ^ 2, n (n + 1))` for `n ≥ 2`; both statements say that each of these contains a prime. -/

open OMA.S_oeis_a222030 in
theorem OMA.solution : type_of% @OMA.S_oeis_a222030.main := by
  have h1 : ∀ k : ℕ, (2 * k) ^ 2 / 4 = k ^ 2 := fun k => by
    rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have h2 : ∀ k : ℕ, (2 * k + 1) ^ 2 / 4 = k * (k + 1) := fun k => by
    rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, Nat.mul_add_div (by norm_num)]
    norm_num
  unfold QuarterSquareClaim Oppermann qs
  constructor
  · intro h n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨p, hp, hl, hr⟩ := h (2 * k + 1) (by omega)
      rw [h2] at hl
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h1] at hr
      refine ⟨p, hp, ?_, hr⟩
      rw [Nat.add_sub_cancel, mul_comm]
      exact hl
    · obtain ⟨p, hp, hl, hr⟩ := h (2 * (k + 1)) (by omega)
      rw [h1] at hl
      rw [h2] at hr
      exact ⟨p, hp, hl, hr⟩
  · intro h m hm
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · obtain ⟨-, p, hp, hl, hr⟩ := h n (by omega)
      refine ⟨p, hp, ?_, ?_⟩
      · rw [h1]; exact hl
      · rw [h2]; exact hr
    · obtain ⟨⟨p, hp, hl, hr⟩, -⟩ := h (n + 1) (by omega)
      rw [Nat.add_sub_cancel, mul_comm] at hl
      refine ⟨p, hp, ?_, ?_⟩
      · rw [h2]; exact hl
      · rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, h1]; exact hr
