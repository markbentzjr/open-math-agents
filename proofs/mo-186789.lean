import OMAStatements.S_mo_186789
import Mathlib

namespace OMA.P186789

open OMA.S_mo_186789

theorem chk : ∀ x ∈ Finset.range 101, ∀ y ∈ Finset.range 101,
    1 ≤ x → 1 ≤ y → Nat.sqrt (x ^ 4 + y ^ 4 + 1) * Nat.sqrt (x ^ 4 + y ^ 4 + 1) ≠ x ^ 4 + y ^ 4 + 1 := by
  decide +kernel

end OMA.P186789

theorem OMA.solution : type_of% @OMA.S_mo_186789.main := by
  intro x y z hx hx2 hy hy2 h
  have h1 := OMA.P186789.chk x (Finset.mem_range.2 (by omega)) y (Finset.mem_range.2 (by omega)) hx hy
  apply h1
  rw [h]
  have : Nat.sqrt (z ^ 2) = z := by rw [sq]; exact Nat.sqrt_eq z
  rw [this, sq]
