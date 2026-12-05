import OMAStatements.S_oeis_a392664

open OMA.S_oeis_a392664 in
theorem OMA.solution : type_of% @OMA.S_oeis_a392664.main := by
  have hb : ∀ n, 0 < n → T n 1 = 1 ∧ T n n = 1 := by
    rintro (_ | n) h <;> simp_all [T]
  have hr : ∀ n k : ℕ, 1 < k → k < n + 1 →
      T (n + 1) k = (-3 * ((n : ℤ) + 1) + 3 * k + 1) * T n (k - 1) + (-3 * k + 3 + 1) * T n k :=
    fun n k a b => by simp [T, a.ne', b.ne, a, b]
  have hp : ∀ m : ℕ, 3 * (m : ℤ) ≤ 2 ^ m + 5 := fun m => by
    induction m with
    | zero => norm_num
    | succ m ih =>
      have : (m : ℤ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
      push_cast
      rw [pow_succ]
      omega
  have hu : ∀ n, 2 ≤ n → 3 * T n 2 = (-2 : ℤ) ^ n + 5 - 3 * n ∧
      3 * T n (n - 1) = (-2 : ℤ) ^ n + 5 - 3 * n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide +kernel
    | succ n hn ih =>
      have r := hb n (by omega)
      have r1 := hr n 2 (by omega) (by omega)
      have r2 := hr n n (by omega) (by omega)
      rw [show (2 : ℕ) - 1 = 1 from rfl, r.1] at r1
      rw [r.2] at r2
      rw [Nat.add_sub_cancel]
      push_cast at r1 ⊢
      exact ⟨by linear_combination 3 * r1 - 2 * ih.1, by linear_combination 3 * r2 - 2 * ih.2⟩
  have key : ∀ n, 2 ≤ n → ∀ k, 2 ≤ k → k + 1 ≤ n → 0 ≤ (-1 : ℤ) ^ n * T n k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro k a b; omega
    | succ n hn ih =>
      intro k a b
      have H := hu (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at H
      have e : (-2 : ℤ) ^ (n + 1) = (-1) ^ (n + 1) * 2 ^ (n + 1) := by
        rw [← mul_pow]; norm_num
      have q : ((n + 1 : ℕ) : ℤ) < 2 ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self
      have p := hp (n + 1)
      rcases (by omega : k = 2 ∨ k = n ∨ 3 ≤ k ∧ k + 1 ≤ n) with rfl | hk | ⟨c, d⟩
      · rcases neg_one_pow_eq_or ℤ (n + 1) with h | h <;> rw [h] at e ⊢ <;> push_cast at q p H <;>
          linarith [H.1]
      · rw [hk]
        rcases neg_one_pow_eq_or ℤ (n + 1) with h | h <;> rw [h] at e ⊢ <;> push_cast at q p H <;>
          linarith [H.2]
      · rw [hr n k (by omega) (by omega), pow_succ]
        nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 3 * n + 2 - 3 * k) (ih (k - 1) (by omega) (by omega)),
          mul_nonneg (by omega : (0 : ℤ) ≤ 3 * k - 4) (ih k (by omega) (by omega))]
  rintro (_ | _ | n) k he a b
  · omega
  · simp at he
  · rcases (by omega : k = 1 ∨ k = n + 2 ∨ 2 ≤ k ∧ k + 1 ≤ n + 2) with rfl | rfl | ⟨c, d⟩
    · simp [(hb (n + 2) (by omega)).1]
    · simp [(hb (n + 2) (by omega)).2]
    · simpa [he.neg_one_pow] using key (n + 2) (by omega) k c d
