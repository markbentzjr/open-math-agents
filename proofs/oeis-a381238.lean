import OMAStatements.S_oeis_a381238

open OMA.S_oeis_a381238

private theorem zero_or_large (n : ℕ) : b n = 0 ∨ 1 ≤ b n := by
  cases n with
  | zero => exact Or.inr (by simp [b])
  | succ n =>
    by_cases hz : Real.cos (b n) = 0
    · left
      simp [b, hz]
    · right
      rw [b]
      apply (one_le_div₀ (sq_pos_of_ne_zero hz)).mpr
      have h := abs_le.mp (Real.abs_cos_le_one (b n))
      nlinarith [mul_nonneg (show 0 ≤ 1 - Real.cos (b n) by linarith)
        (show 0 ≤ 1 + Real.cos (b n) by linarith)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a381238.main) := by
  intro H
  obtain ⟨n,hn⟩ := H 0
  have hz : b n = 0 := by
    rcases zero_or_large n with h | h
    · exact h
    · have he : (1 : ℤ) ≤ a n := Int.le_floor.mpr (by exact_mod_cast h)
      omega
  have hper : Function.Periodic b (n+1) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_add]
      simp [b, hz]
    | succ k ih =>
      rw [show k+1+(n+1) = (k+(n+1))+1 by omega]
      change 1 / Real.cos (b (k+(n+1)))^2 = 1 / Real.cos (b k)^2
      rw [ih]
  let M := (Finset.range (n+1)).sup (fun i => (a i).toNat)
  obtain ⟨j,hj⟩ := H (M+1)
  have ha : a (j % (n+1)) = a j := congrArg Int.floor (hper.map_mod_nat j)
  have hb : (a (j % (n+1))).toNat ≤ M :=
    Finset.le_sup (f := fun i => (a i).toNat)
      (Finset.mem_range.mpr (Nat.mod_lt j (by omega)))
  rw [ha, hj] at hb
  omega