import OMAStatements.S_mo_242773
import Mathlib.Combinatorics.Hall.Basic

open OMA.S_mo_242773
open scoped BigOperators

private def permitted {C N : ℕ} (D : ℕ) (P : Fin N → Finset (Fin C)) (i : Fin N) :
    Finset (Spare D P) := Finset.univ.filter fun a => a.1 ∉ P i

theorem OMA.solution : type_of% @OMA.S_mo_242773.main := by
  intro C D N P _
  have hcard (s : Finset (Fin N)) :
      (s.biUnion (permitted D P)).card = ∑ c ∈ eligible P s, (D - used P c) := by
    have heq : s.biUnion (permitted D P) = (eligible P s).sigma (fun _ => Finset.univ) := by
      ext a
      simp [permitted, eligible]
    rw [heq]
    simp
  have hHall := Finset.all_card_le_biUnion_card_iff_exists_injective (permitted D P)
  simp only [permitted, Finset.mem_filter, Finset.mem_univ, true_and] at hHall
  rw [← hHall]
  simp only [← hcard]
