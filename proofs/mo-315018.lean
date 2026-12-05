import OMAStatements.S_mo_315018
import Mathlib

open OMA.S_mo_315018

/- The reachable positions below 45 only depend on the outcomes at 45, 46
and 48. Their individual values are immaterial. Work backwards using the
legal successors, retaining the stopping test for targets between 37 and 44. -/
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_315018.main := by
  intro N hn
  have h2 : winning N 2 ↔ 2 < N ∧ (¬ winning N 4) := by
    rw [winning]
    have digits : Nat.digits 10 2 = [2] := by decide
    by_cases h : 2 < N
    · simp [h, digits]
    · simp [h]
  have h4 : winning N 4 ↔ 4 < N ∧ (¬ winning N 8) := by
    rw [winning]
    have digits : Nat.digits 10 4 = [4] := by decide
    by_cases h : 4 < N
    · simp [h, digits]
    · simp [h]
  have h8 : winning N 8 ↔ 8 < N ∧ (¬ winning N 16) := by
    rw [winning]
    have digits : Nat.digits 10 8 = [8] := by decide
    by_cases h : 8 < N
    · simp [h, digits]
    · simp [h]
  have h16 : winning N 16 ↔ 16 < N ∧ (¬ winning N 22 ∨ ¬ winning N 17) := by
    rw [winning]
    have digits : Nat.digits 10 16 = [6, 1] := by decide
    by_cases h : 16 < N
    · simp [h, digits]
    · simp [h]
  have h17 : winning N 17 ↔ 17 < N ∧ (¬ winning N 24 ∨ ¬ winning N 18) := by
    rw [winning]
    have digits : Nat.digits 10 17 = [7, 1] := by decide
    by_cases h : 17 < N
    · simp [h, digits]
    · simp [h]
  have h18 : winning N 18 ↔ 18 < N ∧ (¬ winning N 26 ∨ ¬ winning N 19) := by
    rw [winning]
    have digits : Nat.digits 10 18 = [8, 1] := by decide
    by_cases h : 18 < N
    · simp [h, digits]
    · simp [h]
  have h19 : winning N 19 ↔ 19 < N ∧ (¬ winning N 28 ∨ ¬ winning N 20) := by
    rw [winning]
    have digits : Nat.digits 10 19 = [9, 1] := by decide
    by_cases h : 19 < N
    · simp [h, digits]
    · simp [h]
  have h20 : winning N 20 ↔ 20 < N ∧ (¬ winning N 22) := by
    rw [winning]
    have digits : Nat.digits 10 20 = [0, 2] := by decide
    by_cases h : 20 < N
    · simp [h, digits]
    · simp [h]
  have h22 : winning N 22 ↔ 22 < N ∧ (¬ winning N 24) := by
    rw [winning]
    have digits : Nat.digits 10 22 = [2, 2] := by decide
    by_cases h : 22 < N
    · simp [h, digits]
    · simp [h]
  have h24 : winning N 24 ↔ 24 < N ∧ (¬ winning N 28 ∨ ¬ winning N 26) := by
    rw [winning]
    have digits : Nat.digits 10 24 = [4, 2] := by decide
    by_cases h : 24 < N
    · simp [h, digits]
    · simp [h]
  have h26 : winning N 26 ↔ 26 < N ∧ (¬ winning N 32 ∨ ¬ winning N 28) := by
    rw [winning]
    have digits : Nat.digits 10 26 = [6, 2] := by decide
    by_cases h : 26 < N
    · simp [h, digits]
    · simp [h]
  have h28 : winning N 28 ↔ 28 < N ∧ (¬ winning N 36 ∨ ¬ winning N 30) := by
    rw [winning]
    have digits : Nat.digits 10 28 = [8, 2] := by decide
    by_cases h : 28 < N
    · simp [h, digits]
    · simp [h]
  have h30 : winning N 30 ↔ 30 < N ∧ (¬ winning N 33) := by
    rw [winning]
    have digits : Nat.digits 10 30 = [0, 3] := by decide
    by_cases h : 30 < N
    · simp [h, digits]
    · simp [h]
  have h32 : winning N 32 ↔ 32 < N ∧ (¬ winning N 34 ∨ ¬ winning N 35) := by
    rw [winning]
    have digits : Nat.digits 10 32 = [2, 3] := by decide
    by_cases h : 32 < N
    · simp [h, digits]
    · simp [h]
  have h33 : winning N 33 ↔ 33 < N ∧ (¬ winning N 36) := by
    rw [winning]
    have digits : Nat.digits 10 33 = [3, 3] := by decide
    by_cases h : 33 < N
    · simp [h, digits]
    · simp [h]
  have h34 : winning N 34 ↔ 34 < N ∧ (¬ winning N 38 ∨ ¬ winning N 37) := by
    rw [winning]
    have digits : Nat.digits 10 34 = [4, 3] := by decide
    by_cases h : 34 < N
    · simp [h, digits]
    · simp [h]
  have h35 : winning N 35 ↔ 35 < N ∧ (¬ winning N 40 ∨ ¬ winning N 38) := by
    rw [winning]
    have digits : Nat.digits 10 35 = [5, 3] := by decide
    by_cases h : 35 < N
    · simp [h, digits]
    · simp [h]
  have h36 : winning N 36 ↔ 36 < N ∧ (¬ winning N 42 ∨ ¬ winning N 39) := by
    rw [winning]
    have digits : Nat.digits 10 36 = [6, 3] := by decide
    by_cases h : 36 < N
    · simp [h, digits]
    · simp [h]
  have h37 : winning N 37 ↔ 37 < N ∧ (¬ winning N 44 ∨ ¬ winning N 40) := by
    rw [winning]
    have digits : Nat.digits 10 37 = [7, 3] := by decide
    by_cases h : 37 < N
    · simp [h, digits]
    · simp [h]
  have h38 : winning N 38 ↔ 38 < N ∧ (¬ winning N 46 ∨ ¬ winning N 41) := by
    rw [winning]
    have digits : Nat.digits 10 38 = [8, 3] := by decide
    by_cases h : 38 < N
    · simp [h, digits]
    · simp [h]
  have h39 : winning N 39 ↔ 39 < N ∧ (¬ winning N 48 ∨ ¬ winning N 42) := by
    rw [winning]
    have digits : Nat.digits 10 39 = [9, 3] := by decide
    by_cases h : 39 < N
    · simp [h, digits]
    · simp [h]
  have h40 : winning N 40 ↔ 40 < N ∧ (¬ winning N 44) := by
    rw [winning]
    have digits : Nat.digits 10 40 = [0, 4] := by decide
    by_cases h : 40 < N
    · simp [h, digits]
    · simp [h]
  have h41 : winning N 41 ↔ 41 < N ∧ (¬ winning N 42 ∨ ¬ winning N 45) := by
    rw [winning]
    have digits : Nat.digits 10 41 = [1, 4] := by decide
    by_cases h : 41 < N
    · simp [h, digits]
    · simp [h]
  have h42 : winning N 42 ↔ 42 < N ∧ (¬ winning N 44 ∨ ¬ winning N 46) := by
    rw [winning]
    have digits : Nat.digits 10 42 = [2, 4] := by decide
    by_cases h : 42 < N
    · simp [h, digits]
    · simp [h]
  have h44 : winning N 44 ↔ 44 < N ∧ (¬ winning N 48) := by
    rw [winning]
    have digits : Nat.digits 10 44 = [4, 4] := by decide
    by_cases h : 44 < N
    · simp [h, digits]
    · simp [h]
  by_cases large : 44 < N
  · have lt2 : 2 < N := by omega
    have lt4 : 4 < N := by omega
    have lt8 : 8 < N := by omega
    have lt16 : 16 < N := by omega
    have lt17 : 17 < N := by omega
    have lt18 : 18 < N := by omega
    have lt19 : 19 < N := by omega
    have lt20 : 20 < N := by omega
    have lt22 : 22 < N := by omega
    have lt24 : 24 < N := by omega
    have lt26 : 26 < N := by omega
    have lt28 : 28 < N := by omega
    have lt30 : 30 < N := by omega
    have lt32 : 32 < N := by omega
    have lt33 : 33 < N := by omega
    have lt34 : 34 < N := by omega
    have lt35 : 35 < N := by omega
    have lt36 : 36 < N := by omega
    have lt37 : 37 < N := by omega
    have lt38 : 38 < N := by omega
    have lt39 : 39 < N := by omega
    have lt40 : 40 < N := by omega
    have lt41 : 41 < N := by omega
    have lt42 : 42 < N := by omega
    have lt44 : 44 < N := by omega
    by_cases a : winning N 45 <;> by_cases b : winning N 46 <;>
      by_cases c : winning N 48 <;>
      simp [lt2, lt4, lt8, lt16, lt17, lt18, lt19, lt20, lt22, lt24, lt26, lt28, lt30, lt32, lt33, lt34, lt35, lt36, lt37, lt38, lt39, lt40, lt41, lt42, lt44, h2, h4, h8, h16, h17, h18, h19, h20, h22, h24, h26, h28, h30, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h44, a, b, c]
  · have doneAt (k : ℕ) (hk : N ≤ k) : ¬ winning N k := by
      rw [winning]
      simp [Nat.not_lt.mpr hk]
    have a := doneAt 45 (by omega)
    have b := doneAt 46 (by omega)
    have c := doneAt 48 (by omega)
    interval_cases N <;> norm_num [h2, h4, h8, h16, h17, h18, h19, h20, h22, h24, h26, h28, h30, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h44, a, b, c]
