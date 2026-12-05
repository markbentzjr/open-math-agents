import OMAStatements.S_oeis_a190646
import Mathlib

/-!
# OEIS A190646: the conjecture "a(p) is even for every odd prime p" fails at p = 3

Credit: @Squee451. The counterexample was noticed with Codex and Claude (it is the entry's own
third term); the Lean text was written by Claude (claude-fable-5-2).

Outline. Take p = 3. The number 19 satisfies d(18) = d(20) = 6, and no k with 1 <= k < 19 has
d(k-1) = d(k+1) = 6 (finite check), so 19 is the least such k, and 19 is odd.
-/

open OMA.S_oeis_a190646

namespace OMA.A190646Proof

lemma least_three : IsLeast {k : ℕ | 1 ≤ k ∧ d (k - 1) = 2 * 3 ∧ d (k + 1) = 2 * 3} 19 := by
  constructor
  · refine ⟨by norm_num, by decide, by decide⟩
  · intro k hk
    obtain ⟨_, h2, h3⟩ := hk
    by_contra hlt
    have hk19 : k < 19 := Nat.lt_of_not_le hlt
    interval_cases k <;> revert h2 h3 <;> decide

end OMA.A190646Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a190646.main) := by
  intro h
  have h19 : Even 19 := h 3 (by norm_num) (by norm_num) 19 OMA.A190646Proof.least_three
  exact absurd h19 (by decide)
