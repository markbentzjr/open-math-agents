import OMAStatements.S_oeis_a267445
import Mathlib

namespace OMA.S_oeis_a267445

theorem gen_same (a b c : Bool) :
    Nat.testBit 129 (4 * a.toNat + 2 * b.toNat + c.toNat) =
      !Nat.testBit 126 (4 * a.toNat + 2 * b.toNat + c.toNat) := by
  cases a <;> cases b <;> cases c <;> decide

theorem gen_flip (a b c : Bool) :
    Nat.testBit 129 (4 * (!a).toNat + 2 * (!b).toNat + (!c).toNat) =
      !Nat.testBit 126 (4 * a.toNat + 2 * b.toNat + c.toNat) := by
  cases a <;> cases b <;> cases c <;> decide

theorem gen_rows (m : ℕ) : ∀ x : ℤ, state 129 (m + 1) x = !state 126 (m + 1) x := by
  induction m with
  | zero =>
    intro x
    show step 129 (state 129 0) x = !step 126 (state 129 0) x
    exact gen_same _ _ _
  | succ m ih =>
    intro x
    show step 129 (state 129 (m + 1)) x = !step 126 (state 126 (m + 1)) x
    unfold step
    rw [ih, ih, ih]
    exact gen_flip _ _ _

theorem gen_on (b : Bool) :
    (if (!b) = true then (1 : ℕ) else 0) = if b = true then 0 else 1 := by
  cases b <;> rfl

theorem gen_off (b : Bool) :
    (if (!b) = true then (0 : ℕ) else 1) = if b = true then 1 else 0 := by
  cases b <;> rfl

end OMA.S_oeis_a267445

open OMA.S_oeis_a267445 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267445.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a b
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [gen_rows m]
  first
  | exact gen_on _
  | exact gen_off _
