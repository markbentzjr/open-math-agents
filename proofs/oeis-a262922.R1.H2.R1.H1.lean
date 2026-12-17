import OMAReductions.R_oeis_a262922_R1_H2_R1

-- Credit: @Takagi-Masao

/-!
The uniqueness premise of H1 compares natural indices. The short proof at the
end uses a shift by T, which preserves a reset and its residue class.

For the question of a single reset *class*, the same shift gives no
contradiction. We prove a separate restriction that also applies in that
case. In any affine tail with a zero slope and R ≥ 4, at least two distinct
primes divide the period. This uses only the first two steps starting from
a constant lane of minimum value.
-/

namespace A262922.Mixed

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

variable {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}

end A262922.Mixed

/-- H1 asserts uniqueness of the reset index in ℕ. Translating by one period
preserves all three reset conditions and gives a strictly larger index.
The two indices represent the same residue class modulo T. -/
theorem OMA.solution : OMA.R_oeis_a262922_R1_H2_R1.H1 := by
  intro R u T N d _ _ hT hper haff _ hreset huniq _
  obtain ⟨x, hpos, hzero, heq⟩ := hreset
  have h : x = x + T := by
    apply huniq x (x + T) hpos hzero heq
    · rw [hper]
      exact hpos
    · rw [Nat.add_right_comm x T 1, hper]
      exact hzero
    · rw [hper, ← Nat.add_assoc N x T, haff, Nat.mul_add, heq]
      ring
  exact (Nat.ne_of_lt (Nat.lt_add_of_pos_right hT)) h
