import OMAStatements.S_oeis_a224898

import Mathlib

open OMA.S_oeis_a224898 PowerSeries Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224898.main) := by
  intro h
  have hz (L : List ℕ) (hs : L.sum = 0) (hg : gaps 0 L) : L = [] := by
    cases L with
    | nil => rfl
    | cons x xs =>
      change 0 + 2 ≤ x ∧ gaps x xs at hg
      simp only [List.sum_cons] at hs
      omega
  letI : Unique (Parts 0 0) :=
    ⟨⟨⟨[], by trivial, by rfl, by rfl⟩⟩,
      fun L => Subtype.ext (hz L.1 L.2.2.1 L.2.1)⟩
  letI : IsEmpty (Parts 0 1) := ⟨fun L => by
    have hv := hz L.1 L.2.2.1 L.2.1
    have hp := L.2.2.2
    rw [hv] at hp
    contradiction⟩
  have hf : coeff 1 signedGF = 0 := by
    norm_num [signedGF, coeff_mk, Finset.sum_range_succ, summand,
      coeff_C_mul, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_X_pow]
  have hh := h 0
  have h0 : Nat.card (Parts 0 1) = 0 := Nat.card_eq_zero.mpr (Or.inl inferInstance)
  norm_num [hf, Nat.card_unique, h0] at hh