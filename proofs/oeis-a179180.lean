import OMAStatements.S_oeis_a179180
theorem OMA.solution : type_of% @OMA.S_oeis_a179180.main := by
  intro n
  induction n with
  | zero =>
      simp [OMA.S_oeis_a179180.a, OMA.S_oeis_a179180.b]
  | succ n ih =>
      unfold OMA.S_oeis_a179180.a at ih ⊢
      rw [Finset.sum_range_succ]
      rw [Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega)
        (fun k => (Nat.zeckendorf k).length)]
      rw [ih]
      rfl
