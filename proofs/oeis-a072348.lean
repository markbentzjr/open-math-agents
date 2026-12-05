import OMAStatements.S_oeis_a072348
import Mathlib

-- Problem: OEIS A072348 (Number of primes whose decimal representation has the form rns)
-- Upstream: statements/oeis-a072348.lean (declaration OMA.S_oeis_a072348.main)
-- Credit: @MattGaiser
-- Disproof via n = 4416662 (> 5), which yields 16 nine-digit primes of the form r4416662s.

private def witnesses : Finset (ℕ × ℕ) :=
  {(1, 1), (2, 1), (2, 3), (2, 7), (3, 3), (3, 9), (4, 1), (4, 7),
   (5, 1), (5, 7), (6, 9), (7, 7), (8, 3), (8, 7), (8, 9), (9, 3)}

private lemma witnesses_card : witnesses.card = 16 := by
  decide +kernel

private lemma digits_len_4416662 : (Nat.digits 10 4416662).length = 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma witnesses_subset :
    witnesses ⊆
      (Finset.Icc 1 9 ×ˢ Finset.Icc 0 9).filter (fun rs =>
        Nat.Prime (rs.1 * 10 ^ ((Nat.digits 10 4416662).length + 1) + 4416662 * 10 + rs.2)) := by
  intro rs hrs
  rw [digits_len_4416662]
  refine Finset.mem_filter.mpr ?_
  simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hrs
  rcases hrs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩
  · exact ⟨by decide, by dsimp only; norm_num⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072348.main) := by
  intro hmain
  have hlt : OMA.S_oeis_a072348.a 4416662 < 16 := hmain 4416662 (by norm_num)
  have hle : 16 ≤ OMA.S_oeis_a072348.a 4416662 := by
    unfold OMA.S_oeis_a072348.a
    rw [← witnesses_card]
    exact Finset.card_le_card witnesses_subset
  omega
