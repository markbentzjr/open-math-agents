import OMAStatements.S_mo_448797
import Mathlib

namespace MO448797
open OMA.S_mo_448797

theorem disproof : ¬ (type_of% @OMA.S_mo_448797.main) := by
  intro h
  have hα : (![0, 1, -1, 0] : Fin 4 → ℤ) ∈ positiveRoots := by
    refine ⟨⟨1, 2, by decide, 1, -1, by norm_num, by norm_num, ?_⟩, ⟨![0, 1, 0, 0], ?_⟩⟩
    · ext k; fin_cases k <;> simp
    · ext k; fin_cases k <;> simp [simpleRoot, Fin.sum_univ_four]
  have hβ : (![1, 0, 1, 0] : Fin 4 → ℤ) ∈ positiveRoots := by
    refine ⟨⟨0, 2, by decide, 1, 1, by norm_num, by norm_num, ?_⟩, ⟨![1, 1, 1, 1], ?_⟩⟩
    · ext k; fin_cases k <;> simp
    · ext k; fin_cases k <;> simp [simpleRoot, Fin.sum_univ_four]
  have hp : pairing ![0, 1, -1, 0] ![1, 0, 1, 0] < 0 := by
    simp [pairing, Fin.sum_univ_four]
  refine (h _ hα _ hβ hp).1 ⟨![1, 0, 1, 1], ?_⟩
  ext k; fin_cases k <;> simp [simpleRoot, Fin.sum_univ_four]

end MO448797

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448797.main) := MO448797.disproof
