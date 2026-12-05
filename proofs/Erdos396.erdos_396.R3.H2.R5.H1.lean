import OMAReductions.R_Erdos396_erdos_396_R3_H2_R5

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R5.H1 := by
  intro p n _
  apply Finset.card_le_card_of_injOn (fun r => r + 1)
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hr1, hr2⟩ := hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.le_add_left 1 r, show r + 1 < 2 * n + 1 by omega⟩, show p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) from ?_⟩
    rw [Nat.mod_pow_succ, pow_succ]
    calc p ^ r * p = p * p ^ r := by ring
      _ ≤ 2 * (n / p ^ r % p) * p ^ r := Nat.mul_le_mul_right _ hr2
      _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
      _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
  · intro a _ b _ h
    simpa using h
