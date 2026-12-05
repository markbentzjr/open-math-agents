import OMAStatements.S_wp_tripod_packing

namespace OMA.TripodPackingProof

open OMA.S_wp_tripod_packing

/-- The empty family of apices is a packing of size zero. -/
lemma sizes_nonempty (n : ℕ) : ({size : ℕ | IsPackingSize n size}).Nonempty :=
  ⟨0, ∅, Finset.card_empty, by simp⟩

/-- A packing never has more apices than there are points in the cube. -/
lemma sizes_bddAbove (n : ℕ) : BddAbove {size : ℕ | IsPackingSize n size} := by
  refine ⟨Fintype.card (Fin 3 → Fin n), ?_⟩
  rintro size ⟨apices, hcard, -⟩
  rw [← hcard]
  exact Finset.card_le_univ apices

end OMA.TripodPackingProof

theorem OMA.solution : type_of% @OMA.S_wp_tripod_packing.main := by
  exact ⟨fun n => sSup {size : ℕ | OMA.S_wp_tripod_packing.IsPackingSize n size},
    fun n _ => ⟨Nat.sSup_mem (OMA.TripodPackingProof.sizes_nonempty n)
      (OMA.TripodPackingProof.sizes_bddAbove n),
      fun _ h => le_csSup (OMA.TripodPackingProof.sizes_bddAbove n) h⟩⟩
