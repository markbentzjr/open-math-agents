import OMAStatements.S_oeis_a255348

open OMA.S_oeis_a255348

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a255348.main) := by
  intro h
  have hpre1 : pre 1 = [1] := by simp [pre, next]
  have ha1 : a 1 = 2 := by simp [a, hpre1, next]
  have hpre2 : pre 2 = [1, 2] := by
    change pre 1 ++ [a 1] = [1, 2]
    simp [hpre1, ha1]
  let admissible : Set ℕ :=
    {m | 0 < m ∧ m ∉ ([1, 2] : List ℕ) ∧ m.primeFactors ⊆ (2 : ℕ).primeFactors ∨
      (2 : ℕ).primeFactors ⊆ m.primeFactors}
  have htwo : 2 ∈ admissible := Or.inr Finset.Subset.rfl
  have hprime : 2 ∈ (2 : ℕ).primeFactors := Nat.prime_two.mem_primeFactors_self
  have hzero : 0 ∉ admissible := by
    rintro (⟨hpos, _, _⟩ | hsub)
    · exact (Nat.lt_irrefl 0) hpos
    · simpa using hsub hprime
  have hone : 1 ∉ admissible := by
    rintro (⟨_, hfresh, _⟩ | hsub)
    · exact hfresh (by simp)
    · simpa using hsub hprime
  have ha2 : a 2 = 2 := by
    rw [a, hpre2, next, if_neg (by decide : ¬ ([1, 2] : List ℕ).length < 2)]
    change sInf admissible = 2
    have hle := Nat.sInf_le htwo
    have hmem := Nat.sInf_mem ⟨2, htwo⟩
    have hne0 : sInf admissible ≠ 0 := fun he => hzero (he ▸ hmem)
    have hne1 : sInf admissible ≠ 1 := fun he => hone (he ▸ hmem)
    omega
  exact (by decide : (1 : ℕ) ≠ 2) (h.2.1 (ha1.trans ha2.symm))
