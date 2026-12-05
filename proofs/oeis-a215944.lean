import OMAStatements.S_oeis_a215944
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215944.main) := fun h => by
  refine absurd (h 3048841 ⟨by decide +kernel, by norm_num, by norm_num⟩ ⟨49981, by norm_num, ⟨61, rfl⟩, by decide +kernel, by norm_num, by norm_num⟩ ?_) (by omega)
  rintro ⟨_|_|k, m, n, h⟩
  · simp at h
  · simp at h
  have e : ∀ m, (m + 1) * (k + 1 + 1) - m = k + 2 + m * (k + 1) := fun m => by
    rw [show (m + 1) * (k + 1 + 1) = m * (k + 1) + k + 2 + m by ring]; omega
  rw [e, e] at h
  have d : k + 1 + 1 ∣ 3048841 := ⟨_, by rw [h, mul_assoc]⟩
  have c : (k + 1 + 1) * (k + 2) * (k + 2) ≤ 3048841 := h ▸ Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have : k ≤ 143 := by by_contra! z; nlinarith [Nat.mul_le_mul (Nat.mul_le_mul z z) z]
  interval_cases k <;> norm_num at d
  have : m ≤ 12 := by nlinarith
  have : n ≤ 12 := by nlinarith
  interval_cases m <;> interval_cases n <;> omega
