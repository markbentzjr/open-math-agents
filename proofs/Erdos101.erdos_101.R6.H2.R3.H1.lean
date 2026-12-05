import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R6_H2_R3
open scoped Classical

private lemma partner_count {A T : Finset ℝ²} {b : ℝ²}
    (hb : ∀ q ∈ T, q 1 = b 0 * q 0 - b 1)
    (hc : ∀ q ∈ T, 1 < (A.filter fun a => q 1 = a 0 * q 0 - a 1).card) :
    T.card ≤ (A.filter fun a => a ≠ b ∧ ∃ q ∈ T, q 1 = a 0 * q 0 - a 1).card := by
  have pick q (hq : q ∈ T) : ∃ a ∈ A, a ≠ b ∧ q 1 = a 0 * q 0 - a 1 := by
    obtain ⟨a, ha, hne⟩ := exists_mem_ne (hc q hq) b
    exact ⟨a, (mem_filter.mp ha).1, hne, (mem_filter.mp ha).2⟩
  let f q := if hq : q ∈ T then (pick q hq).choose else b
  have hf q (hq : q ∈ T) : f q ∈ A ∧ f q ≠ b ∧ q 1 = (f q) 0 * q 0 - (f q) 1 := by
    simpa only [f, dif_pos hq] using (pick q hq).choose_spec
  exact card_le_card_of_injOn f
    (fun q hq => mem_filter.mpr ⟨(hf q hq).1, (hf q hq).2.1, q, hq, (hf q hq).2.2⟩)
    fun q hq r hr he => dual_two_lines_inter_unique (hf q hq).2.1 (hf q hq).2.2 (hb q hq)
      (he ▸ (hf r hr).2.2) (hb r hr)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3.H1 := by
  intro η hη
  refine ⟨η ^ 2 / 2, by positivity, ⌈2 / η⌉₊, ?_⟩
  intro A Q hNA _ hfour hdeg
  have hsize : 2 ≤ η * (A.card : ℝ) := by
    have := (div_le_iff₀ hη).mp ((Nat.le_ceil (2 / η)).trans (by exact_mod_cast hNA : (⌈2 / η⌉₊ : ℝ) ≤ A.card))
    linarith
  have hn : 0 < (A.card : ℝ) := by nlinarith
  obtain ⟨a₁, h₁⟩ := card_pos.mp (show 0 < A.card by exact_mod_cast hn)
  let inc (a q : ℝ²) := q 1 = a 0 * q 0 - a 1
  let P (b : ℝ²) := Q.filter (inc b)
  let S := A.filter fun b => b ≠ a₁ ∧ ∃ q ∈ P a₁, inc b q
  have cross q (hq : q ∈ Q) : 1 < (A.filter (inc · q)).card := by rw [hfour q hq]; decide
  have hS : η * A.card ≤ (S.card : ℝ) := (hdeg a₁ h₁).trans <| by
    exact_mod_cast partner_count (fun q h => (mem_filter.mp h).2)
      (fun q h => cross q (mem_filter.mp h).1)
  let R (b a : ℝ²) := a ≠ a₁ ∧ a ≠ b ∧ ∃ q₁ q₂ : ℝ², q₁ ∈ Q ∧ q₂ ∈ Q ∧
    q₁ ≠ q₂ ∧ inc a₁ q₁ ∧ inc b q₁ ∧ inc a q₂ ∧ inc b q₂
  have rows b (hb : b ∈ S) : η * A.card / 2 ≤ ((A.bipartiteAbove R b).card : ℝ) := by
    obtain ⟨hbA, hbne, q₁, hq₁, hb₁⟩ := mem_filter.mp hb
    obtain ⟨hq₁Q, ha₁⟩ := mem_filter.mp hq₁
    let T := (P b).erase q₁
    have hT q (hq : q ∈ T) := mem_erase.mp hq
    have hc := partner_count (fun q h => (mem_filter.mp (hT q h).2).2)
      (fun q h => cross q (mem_filter.mp (hT q h).2).1)
    have hsub : (A.filter fun a => a ≠ b ∧ ∃ q ∈ T, inc a q) ⊆ A.bipartiteAbove R b := by
      intro a ha
      obtain ⟨haA, hab, q₂, hq₂, ha₂⟩ := mem_filter.mp ha
      obtain ⟨hne, hq₂P⟩ := hT q₂ hq₂
      obtain ⟨hq₂Q, hb₂⟩ := mem_filter.mp hq₂P
      exact mem_filter.mpr ⟨haA, fun h => hne (dual_two_lines_inter_unique hbne hb₂ (h ▸ ha₂) hb₁ ha₁),
        hab, q₁, q₂, hq₁Q, hq₂Q, hne.symm, ha₁, hb₁, ha₂, hb₂⟩
    have hcount : ((P b).card : ℝ) ≤ (A.bipartiteAbove R b).card + 1 := by
      have he : T.card + 1 = (P b).card := card_erase_add_one (mem_filter.mpr ⟨hq₁Q, hb₁⟩)
      exact_mod_cast he ▸ Nat.add_le_add_right (hc.trans (card_le_card hsub)) 1
    linarith [hdeg b hbA]
  obtain ⟨a₂, h₂, hmax⟩ := exists_max_image A (fun a => (S.bipartiteBelow R a).card) ⟨a₁, h₁⟩
  let B := S.bipartiteBelow R a₂
  have havg := card_nsmul_le_card_nsmul (R := ℝ) R rows
    (show ∀ a ∈ A, ((S.bipartiteBelow R a).card : ℝ) ≤ B.card from fun a ha => by exact_mod_cast hmax a ha)
  simp only [nsmul_eq_mul] at havg
  have hB : η ^ 2 / 2 * A.card ≤ (B.card : ℝ) :=
    le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ η * A.card / 2)]) hn
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < B.card by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < η ^ 2 / 2 * A.card) hB)
  have info x (hx : x ∈ B) := (mem_bipartiteBelow R).mp hx
  exact ⟨a₁, a₂, h₁, h₂, (info b hb).2.1.symm, B,
    fun x hx => (mem_filter.mp (info x hx).1).1,
    fun h => (mem_filter.mp (info a₁ h).1).2.1 rfl,
    fun h => (info a₂ h).2.2.1 rfl, hB, fun x hx => (info x hx).2.2.2⟩
