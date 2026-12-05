import OMAStatements.S_mo_104161

/-!
The two cyclic words below are 010101100101101010011010 and
010101101001101010010110, read from index zero. They are obtained by
encoding the bits of two twelve-letter words as 01 or 10. Every full
pair contributes one to a block weight, so the three endpoints govern
what changes between those words. We check the original block multisets
directly for each of the 325 possible ordered length triples.
-/

open OMA.S_mo_104161

private def firstWord (i : Fin 24) : Bool := (5855850 : ℕ).testBit i.val
private def secondWord (i : Fin 24) : Bool := (6904170 : ℕ).testBit i.val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem sameBlocks (p : Fin 25) :
    ∀ q : Fin (25 - p.val),
      cyclicBlockCounts firstWord p.val q.val (24 - p.val - q.val) =
      cyclicBlockCounts secondWord p.val q.val (24 - p.val - q.val) := by
  fin_cases p <;> decide +kernel

private theorem notShift :
    ¬ ∃ t : Fin 24, ∀ i : Fin 24, cyclicBit firstWord i t.val = secondWord i := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104161.main) := by
  intro h
  have agree (p q r : ℕ) (hr : p + q + r = 24) :
      cyclicBlockCounts firstWord p q r = cyclicBlockCounts secondWord p q r := by
    rw [show r = 24 - p - q by omega]
    exact sameBlocks ⟨p, by omega⟩ ⟨q, by change q < 25 - p; omega⟩
  obtain ⟨t, ht⟩ := h 24 firstWord secondWord agree
  exact notShift ⟨⟨t % 24, by omega⟩, fun i => by
    simpa only [cyclicBit, Nat.add_mod_mod] using ht i⟩
