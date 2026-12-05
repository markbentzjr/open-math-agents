import OMAStatements.S_oeis_a396111
open OMA.S_oeis_a396111
-- Golfed: a(8j+7) = j+1 by an explicit division identity; 16 a(n) = 1 mod 2n+1 bounds n by 8 a(n).
theorem OMA.solution : type_of% @OMA.S_oeis_a396111.main := by
  refine ⟨fun k => ?_, fun k => (Set.finite_Iic (8 * k)).subset fun n (e : a n = k) => ?_⟩
  · rcases k with _ | j
    · exact ⟨0, rfl⟩
    exact ⟨8 * j + 7, by rw [a, show (8 * j + 7) ^ 4 = j + 1 + (2 * (8 * j + 7) + 1) * (256 * j ^ 3 + 656 * j ^ 2 + 561 * j + 160) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]⟩
  · have : 16 * a n ≡ 1 [MOD 2 * n + 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self _
      push_cast [a, ZMod.natCast_mod] at this ⊢
      linear_combination ((2 * n - 1) * (4 * n ^ 2 + 1)) * this
    obtain ⟨c, hc⟩ := Nat.modEq_iff_dvd.1 this
    rw [e] at hc
    push_cast at hc
    show n ≤ 8 * k
    rcases lt_trichotomy c 0 with g | rfl | g
    · nlinarith
    · omega
    · nlinarith
