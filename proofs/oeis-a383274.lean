import OMAStatements.S_oeis_a383274

namespace OMA.P383274

open OMA.S_oeis_a383274

lemma S11 : S 11 % 121 = 120 := by
  unfold S a
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide

end OMA.P383274

open OMA.S_oeis_a383274 OMA.P383274 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383274.main) := by
  intro h
  have h11 : (S 11 : ℤ) ≡ 0 [ZMOD 121] :=
    (h 11 (by norm_num)).2.2 (Or.inl rfl)
  unfold Int.ModEq at h11
  have e : ((S 11 % 121 : ℕ) : ℤ) = 0 := by
    rw [Int.natCast_mod]
    exact h11
  rw [S11] at e
  norm_num at e
