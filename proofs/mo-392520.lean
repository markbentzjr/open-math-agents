import OMAStatements.S_mo_392520
import Mathlib

namespace OMA.S_mo_392520

def rel {n : ℕ} (a b : Fin (n + 2) → ℕ) : Prop :=
  (∀ i, a i ≤ b i) ∨ (a 0 < b 0 ∧ 2 ≤ b 0)

abbrev exampleOrder (n : ℕ) : PartialOrder (Fin (n + 2) → ℕ) where
  le := rel
  lt := fun a b => rel a b ∧ ¬ rel b a
  le_refl _ := Or.inl fun _ => le_rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | ⟨hab, hb⟩ <;> rcases hbc with hbc | ⟨hbc, hc⟩
    · exact Or.inl fun i => (hab i).trans (hbc i)
    · exact Or.inr ⟨lt_of_le_of_lt (hab 0) hbc, hc⟩
    · exact Or.inr ⟨lt_of_lt_of_le hab (hbc 0), hb.trans (hbc 0)⟩
    · exact Or.inr ⟨hab.trans hbc, hc⟩
  le_antisymm a b hab hba := by
    rcases hab with hab | ⟨hab, _⟩ <;> rcases hba with hba | ⟨hba, _⟩
    · exact funext fun i => le_antisymm (hab i) (hba i)
    · exact False.elim (hba.not_ge (hab 0))
    · exact False.elim (hab.not_ge (hba 0))
    · exact False.elim (hab.not_gt hba)

end OMA.S_mo_392520

open OMA.S_mo_392520

theorem OMA.solution : type_of% @OMA.S_mo_392520.main := by
  intro n
  refine ⟨exampleOrder n, fun a => Or.inl fun i => Nat.zero_le _, ?_, ?_⟩
  · intro a b c d hab hcd
    change rel (a + c) (b + d)
    rcases hab with hab | ⟨hab, hb⟩ <;> rcases hcd with hcd | ⟨hcd, hd⟩
    · exact Or.inl fun i => Nat.add_le_add (hab i) (hcd i)
    · exact Or.inr ⟨Nat.add_lt_add_of_le_of_lt (hab 0) hcd, by change 2 ≤ b 0 + d 0; omega⟩
    · exact Or.inr ⟨Nat.add_lt_add_of_lt_of_le hab (hcd 0), by change 2 ≤ b 0 + d 0; omega⟩
    · exact Or.inr ⟨Nat.add_lt_add hab hcd, by change 2 ≤ b 0 + d 0; omega⟩
  · let a : Fin (n + 2) → ℕ := fun i => if i = 0 then 0 else 1
    let b : Fin (n + 2) → ℕ := fun i => if i = 0 then 1 else 0
    let c : Fin (n + 2) → ℕ := fun _ => 1
    refine ⟨a, b, c, Or.inr ⟨by simp [a, b, c], by simp [b, c]⟩, ?_⟩
    intro h
    rcases h with h | ⟨_, h⟩
    · have e : (1 : Fin (n + 2)) ≠ 0 := one_ne_zero
      simpa [a, b, e] using h 1
    · simp [b] at h
