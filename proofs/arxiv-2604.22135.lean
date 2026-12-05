import OMAStatements.S_arxiv_2604_22135
import Mathlib

-- Problem arxiv-2604.22135: in a 132-avoiding permutation of {0, ..., n-1} whose adjacent entries differ by
-- at most m, the largest entry sits at one of the first m positions or at the last position.
-- Upstream: statements/arxiv-2604.22135.lean (declaration OMA.S_arxiv_2604_22135.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. Let the largest entry n - 1 be at position i, and suppose i is not the last position; let k = i + 1.
-- For j < i the triple j < i < k is not a 132 pattern, and pi k < pi i, so pi j > pi k. Also pi i > pi k. So
-- the i + 1 entries at positions 0..i are all larger than pi k, hence pi k <= n - 2 - i, and
-- |pi k - pi i| >= i + 1. The adjacency bound gives i + 1 <= m.

open OMA.S_arxiv_2604_22135

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22135.main := by
  intro m n π hav hadj i hi
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hlt : (i : ℕ) + 1 < n := by
    have := i.isLt
    omega
  have hmax : ∀ t : Fin n, t ≠ i → π t < π i := by
    intro t ht
    have h3 : π t ≠ π i := fun h => ht (π.injective h)
    have h4 : (π t : ℕ) ≠ (π i : ℕ) := fun h => h3 (Fin.ext h)
    have h5 := (π t).isLt
    exact Fin.lt_def.mpr (by omega)
  have hki : (⟨(i : ℕ) + 1, hlt⟩ : Fin n) ≠ i := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hbig : ∀ j : Fin n, j ≤ i → π ⟨(i : ℕ) + 1, hlt⟩ < π j := by
    intro j hj
    rcases lt_or_eq_of_le hj with hji | hji
    · by_contra hnot
      have h6 : π j ≠ π ⟨(i : ℕ) + 1, hlt⟩ := by
        intro h
        have h7 := π.injective h
        have h8 := congrArg Fin.val h7
        have h9 : (j : ℕ) < (i : ℕ) := hji
        simp at h8
        omega
      have h10 : π j < π ⟨(i : ℕ) + 1, hlt⟩ := lt_of_le_of_ne (not_lt.mp hnot) h6
      exact hav ⟨j, i, ⟨(i : ℕ) + 1, hlt⟩, hji, Fin.lt_def.mpr (by simp), h10, hmax _ hki⟩
    · rw [hji]
      exact hmax _ hki
  have hcard : (Finset.Iic i).card ≤ (Finset.Ioi (π ⟨(i : ℕ) + 1, hlt⟩)).card :=
    Finset.card_le_card_of_injOn (fun j => π j)
      (fun j hj => Finset.mem_coe.mpr (Finset.mem_Ioi.mpr (hbig j (Finset.mem_Iic.mp (Finset.mem_coe.mp hj)))))
      (π.injective.injOn)
  rw [Fin.card_Iic, Fin.card_Ioi] at hcard
  have h3 : |((π ⟨(i : ℕ) + 1, hlt⟩ : ℕ) : ℤ) - ((π i : ℕ) : ℤ)| ≤ m := hadj i hlt
  have h4 := (abs_le.mp h3).1
  have h5 := (π ⟨(i : ℕ) + 1, hlt⟩).isLt
  omega
