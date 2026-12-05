import OMAStatements.S_oeis_a290648

open OMA.S_oeis_a290648

private def fan : List Face :=
  [(0,0,false),(-1,0,true),(-1,0,false),(-1,-1,true),(0,-1,false)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290648.main) := by
  intro h
  have hub : a 5 ≤ 19 := by
    rw [a, if_neg (by decide : (5 : ℕ) ≠ 0)]
    apply Nat.sInf_le
    exact ⟨fan, by decide, rfl, by decide, by decide +kernel⟩
  have hf := h 5
  have hr : Nat.sqrt (6*5) = 5 := (Nat.eq_sqrt.mpr (by decide)).symm
  have hp : perimeter 5 = 7 := by simp only [perimeter, hr]; decide
  omega
