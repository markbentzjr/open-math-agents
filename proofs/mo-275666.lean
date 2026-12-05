import OMAStatements.S_mo_275666
import Mathlib

theorem OMA.aux1_275666 : ∀ n ∈ Finset.Icc 1 200, n ∈ ({1, 2, 4, 6, 11, 20, 29} : Finset ℕ) ∨
    ∃ a ∈ Finset.Icc 1 20, ∃ b ∈ Finset.Icc 1 20, ∃ c ∈ Finset.Icc 1 20,
      a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 = n := by
  decide +kernel

theorem OMA.aux2_275666 : ∀ n ∈ ({1, 2, 4, 6, 11, 20, 29} : Finset ℕ), ∀ a ∈ Finset.Icc 1 20,
    ∀ b ∈ Finset.Icc 1 20, ∀ c ∈ Finset.Icc 1 20,
      a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 ≠ n := by
  decide +kernel

theorem OMA.tb_275666 (a : ℕ) (h : a * (a + 1) / 2 ≤ 200) : a ≤ 20 := by
  by_contra hc
  have h21 : 21 ≤ a := by omega
  have h1 : 21 * 22 ≤ a * (a + 1) := Nat.mul_le_mul h21 (by omega)
  have h2 := Nat.div_le_div_right (c := 2) h1
  omega

theorem OMA.solution : type_of% @OMA.S_mo_275666.main := by
  intro n h1 h2
  constructor
  · intro hne
    rcases OMA.aux1_275666 n (Finset.mem_Icc.2 ⟨h1, h2⟩) with h | ⟨a, ha, b, hb, c, hc, e⟩
    · exact h
    · exfalso
      exact hne ⟨a, b, c, (Finset.mem_Icc.1 ha).1, (Finset.mem_Icc.1 hb).1,
        (Finset.mem_Icc.1 hc).1, e⟩
  · rintro hn ⟨a, b, c, ha, hb, hc, e⟩
    have ha2 : a ≤ 20 := OMA.tb_275666 a (by omega)
    have hb2 : b ≤ 20 := OMA.tb_275666 b (by omega)
    have hc2 : c ≤ 20 := OMA.tb_275666 c (by omega)
    exact OMA.aux2_275666 n hn a (Finset.mem_Icc.2 ⟨ha, ha2⟩) b (Finset.mem_Icc.2 ⟨hb, hb2⟩) c
      (Finset.mem_Icc.2 ⟨hc, hc2⟩) e
