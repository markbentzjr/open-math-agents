import OMAStatements.S_mo_418163
import Mathlib

open OMA.S_mo_418163

theorem OMA.solution : type_of% @OMA.S_mo_418163.main := by
  intro k hk
  set N := 2 ^ (2 * k) with hN
  have hN4 : 8 ≤ N := by
    rw [hN]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hH0 : ∀ n, n ≤ 2 → H k n = 0 := by
    intro n hn
    unfold H
    have : n ^ 2 / 2 ^ k = 0 := Nat.div_eq_of_lt (by nlinarith)
    rw [this, Nat.zero_mod]
  set T := (Finset.range N).filter (fun n => n ≠ 1 ∧ n ≠ 2) with hT
  have hTc : T.card = N - 2 := by
    have : T = ((Finset.range N).erase 1).erase 2 := by
      ext x; simp [hT, Finset.mem_erase]; tauto
    rw [this, Finset.card_erase_of_mem (by simp; omega), Finset.card_erase_of_mem (by simp; omega),
      Finset.card_range]
    omega
  have himg : (Finset.range N).image (H k) ⊆ T.image (H k) := by
    intro y hy
    rw [Finset.mem_image] at hy ⊢
    obtain ⟨n, hn, rfl⟩ := hy
    by_cases h : n = 1 ∨ n = 2
    · refine ⟨0, by simp [hT]; omega, ?_⟩
      rw [hH0 0 (by omega), hH0 n (by omega)]
    · exact ⟨n, by simp [hT] at hn ⊢; omega, rfl⟩
  have hcard : ((Finset.range N).image (H k)).card ≤ N - 2 :=
    (Finset.card_le_card himg).trans (Finset.card_image_le.trans hTc.le)
  have hCc : 1 < (Finset.range N \ (Finset.range N).image (H k)).card := by
    have := Finset.card_sdiff_add_card_inter (Finset.range N) ((Finset.range N).image (H k))
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.range N)
      (s₂ := (Finset.range N).image (H k)))
    rw [Finset.card_range] at this
    omega
  obtain ⟨h₁, hh1, h₂, hh2, hne⟩ := Finset.one_lt_card.mp hCc
  rw [Finset.mem_sdiff, Finset.mem_range] at hh1 hh2
  refine ⟨h₁, h₂, hh1.1, hh2.1, hne, fun n hn => ⟨?_, ?_⟩⟩
  · intro he; apply hh1.2; rw [Finset.mem_image]; exact ⟨n, Finset.mem_range.mpr hn, he⟩
  · intro he; apply hh2.2; rw [Finset.mem_image]; exact ⟨n, Finset.mem_range.mpr hn, he⟩
