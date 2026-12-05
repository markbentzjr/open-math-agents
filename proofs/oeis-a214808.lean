import OMAStatements.S_oeis_a214808

open OMA.S_oeis_a214808

private theorem balance {n : ℕ} (z : Arc n → ℤ) (i : Fin (n+1)) :
    (∑ e : Arc n, z e * positiveRoot e i) = 0 ↔
    (∑ e : Arc n, if e.1.1 = i then z e else 0) =
    (∑ e : Arc n, if e.1.2 = i then z e else 0) := by
  simp only [positiveRoot, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    sub_eq_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a214808.main := by
  intro n
  apply Cardinal.mk_congr
  refine {
    toFun := fun m => ⟨fun e => (m.1 e : ℤ) - 1, ?_⟩
    invFun := fun z => ⟨fun e => (z.1 e + 1).toNat, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · constructor
    · intro e
      change (-1 : ℤ) ≤ (m.1 e : ℤ) - 1
      omega
    · intro i
      apply (balance _ i).mp
      simpa only [sub_mul, one_mul, Finset.sum_sub_distrib, sub_eq_zero] using m.2 i
  · intro i
    have hcast (e : Arc n) : ((z.1 e + 1).toNat : ℤ) = z.1 e + 1 :=
      Int.toNat_of_nonneg (by have := z.2.1 e; omega)
    simp only [hcast, add_mul, one_mul, Finset.sum_add_distrib,
      (balance _ i).mpr (z.2.2 i), zero_add]
  · intro m
    apply Subtype.ext
    funext e
    change ((m.1 e : ℤ) - 1 + 1).toNat = m.1 e
    simp
  · intro z
    apply Subtype.ext
    funext e
    change ((z.1 e + 1).toNat : ℤ) - 1 = z.1 e
    rw [Int.toNat_of_nonneg (by have := z.2.1 e; omega)]
    omega
