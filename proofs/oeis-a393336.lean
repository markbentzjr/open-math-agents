import OMAStatements.S_oeis_a393336

-- Credit: @bnb9001
-- The binary words (01)^k and (10)^k 1001 (least significant digit first) have weights k and -k.

open OMA.S_oeis_a393336

def f : ℕ → ℕ
  | 0 => 0
  | k + 1 => 0 + 2 * (1 + 2 * f k)

def g : ℕ → ℕ
  | 0 => 9
  | k + 1 => 1 + 2 * (0 + 2 * g k)

theorem hf : ∀ k p, weight (Nat.digits 2 (f k)) p = k
  | 0, p => by simp [f, weight]
  | k + 1, p => by
    rw [f, Nat.digits_add 2 one_lt_two 0 _ (by norm_num) (by simp),
      Nat.digits_add 2 one_lt_two 1 _ (by norm_num) (by simp)]
    simp [weight, hf k]
    ring

theorem g0 (k : ℕ) : g k ≠ 0 := by cases k <;> simp [g]

theorem hg : ∀ k p, weight (Nat.digits 2 (g k)) p = -k
  | 0, p => by
    simp [g, weight]
    ring
  | k + 1, p => by
    rw [g, Nat.digits_add 2 one_lt_two 1 _ (by norm_num) (by simp),
      Nat.digits_add 2 one_lt_two 0 _ (by norm_num) (by simp [g0])]
    simp [weight, hg k]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a393336.main := by
  intro z
  rcases lt_or_ge 0 z with hz | hz
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = (k + 1 : ℕ) := ⟨(z - 1).toNat, by omega⟩
    exact ⟨f (k + 1), by rw [a, if_neg (by simp [f]), hf]⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = -(k : ℤ) := ⟨(-z).toNat, by omega⟩
    exact ⟨g k, by rw [a, if_neg (g0 k), hg]⟩
