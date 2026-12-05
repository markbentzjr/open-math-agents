import FormalConjectures.ErdosProblems.«332»

/-! Positive upper density implies `D_A A` has bounded gaps (Prikry, Stewart, Tijdeman). -/

def OMA.answer : Set ℕ → Prop := fun A => 0 < A.upperDensity

namespace OMA332

open Filter Finset

private lemma neg_mem {A : Set ℕ} {d : ℤ} (h : d ∈ Erdos332.D_A A) : -d ∈ Erdos332.D_A A :=
  (h.image Prod.swap_injective.injOn).mono fun _ => by
    rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩; exact ⟨hb, ha, by omega⟩

private lemma shift_bound (f : ℕ → ℤ) (n : ℕ) : ∃ C : ℕ, ∀ i < n, (f i).natAbs ≤ C :=
  ⟨∑ i ∈ range n, (f i).natAbs, fun i hi =>
    single_le_sum (f := fun j => (f j).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)⟩

private lemma freq {A : Set ℕ} (h : 0 < A.upperDensity) :
    ∃ k : ℕ, ∃ᶠ N : ℕ in atTop, N ≤ k * (A ∩ Set.Iio N).ncard := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt h
  unfold Set.upperDensity at hk
  refine ⟨k + 1, (frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop fun _ => by positivity) hk).mono fun N hN => ?_⟩
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter] at hN
  rw [show ((Set.Iio N : Set ℕ).ncard : ℝ) = N by rw [← coe_Iio, Set.ncard_coe_finset]; simp] at hN
  rcases Nat.eq_zero_or_pos N with rfl | h0
  · simp
  · rw [div_lt_div_iff₀ (by positivity) (by exact_mod_cast h0)] at hN
    exact_mod_cast (show (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (A ∩ Set.Iio N).ncard by push_cast; nlinarith)

private lemma core {A : Set ℕ} {k : ℕ}
    (hf : ∃ᶠ N : ℕ in atTop, N ≤ k * (A ∩ Set.Iio N).ncard) (f : ℕ → ℤ)
    (hfD : ∀ i < k + 1, ∀ j < k + 1, i ≠ j → f i - f j ∉ Erdos332.D_A A) : False := by
  classical
  obtain ⟨C, hC⟩ := shift_bound f (k + 1)
  have hfin : (⋃ p ∈ ((range (k + 1)).offDiag : Set (ℕ × ℕ)),
      {q : ℕ × ℕ | q.1 ∈ A ∧ q.2 ∈ A ∧ (q.1 : ℤ) - q.2 = f p.1 - f p.2}).Finite :=
    (finite_toSet _).biUnion fun p hp =>
      Set.not_infinite.mp (hfD p.1 (mem_range.1 (mem_offDiag.1 hp).1)
        p.2 (mem_range.1 (mem_offDiag.1 hp).2.1) (mem_offDiag.1 hp).2.2)
  obtain ⟨⟨B, _⟩, hB⟩ := hfin.bddAbove
  obtain ⟨N, hN, hNbig⟩ :=
    (hf.and_eventually (eventually_gt_atTop ((k + 1) * k * (B + 1) + 2 * k * C))).exists
  let A' := (range N).filter fun a => a ∈ A ∧ B < a
  let S (i : ℕ) := A'.image fun a : ℕ => (a : ℤ) + f i
  have hdisj : ((range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint S := fun i hi j hj hij => by
    rw [Function.onFun, disjoint_left]
    rintro _ hxi hxj
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hxi
    obtain ⟨b, hb, hab⟩ := mem_image.1 hxj
    simp only [A', mem_filter, mem_range] at ha hb
    have hmem : (a, b) ∈ ⋃ p ∈ ((range (k + 1)).offDiag : Set (ℕ × ℕ)),
        {q : ℕ × ℕ | q.1 ∈ A ∧ q.2 ∈ A ∧ (q.1 : ℤ) - q.2 = f p.1 - f p.2} :=
      Set.mem_biUnion (x := (j, i)) (mem_offDiag.2 ⟨hj, hi, hij.symm⟩) ⟨ha.2.1, hb.2.1, by dsimp; omega⟩
    have := (hB hmem).1; omega
  have h1 : (k + 1) * A'.card ≤ N + 2 * C := by
    have hsub : (range (k + 1)).biUnion S ⊆ Ico (-(C : ℤ)) ((N : ℤ) + C) := by
      intro x hx
      obtain ⟨i, hi, a, ha, rfl⟩ := by simpa [S] using hx
      simp only [A', mem_filter, mem_range] at ha
      have := hC i (by omega)
      rw [mem_Ico]; omega
    have hc := card_le_card hsub
    rw [card_biUnion hdisj, Int.card_Ico,
      sum_congr rfl fun i _ => card_image_of_injective A' fun _ _ e => by simpa using e] at hc
    simp at hc; omega
  have h2 : (A ∩ Set.Iio N).ncard ≤ B + 1 + A'.card := by
    have hss : A ∩ Set.Iio N ⊆ ((range (B + 1) ∪ A' : Finset ℕ) : Set ℕ) := fun a ha => by
      by_cases hab : a ≤ B
      · exact mem_coe.2 (mem_union_left _ (mem_range.2 (by omega)))
      · exact mem_coe.2 (mem_union_right _ (mem_filter.2 ⟨mem_range.2 ha.2, ha.1, by omega⟩))
    calc (A ∩ Set.Iio N).ncard
      _ ≤ ((range (B + 1) ∪ A' : Finset ℕ) : Set ℕ).ncard := Set.ncard_le_ncard hss (finite_toSet _)
      _ = (range (B + 1) ∪ A').card := Set.ncard_coe_finset _
      _ ≤ (range (B + 1)).card + A'.card := card_union_le _ _
      _ = B + 1 + A'.card := by rw [card_range]
  nlinarith [Nat.mul_le_mul_left k h2, Nat.mul_le_mul_left k h1]

private lemma seq {A : Set ℕ} (hns : ¬ Erdos332.HasBoundedGaps (Erdos332.D_A A)) (n : ℕ) :
    ∃ f : ℕ → ℤ, ∀ i < n, ∀ j < n, i ≠ j → f i - f j ∉ Erdos332.D_A A := by
  induction n with
  | zero => exact ⟨0, fun _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨C, hC⟩ := shift_bound f n
    simp only [Erdos332.HasBoundedGaps, not_exists, not_and, not_forall] at hns
    obtain ⟨z, hz⟩ := hns (2 * C + 1) (by omega)
    have hu : ∀ i < n, z + C - f i ∉ Erdos332.D_A A := fun i hi hm =>
      hz _ hm (by have := hC i hi; omega) (by have := hC i hi; push_cast; omega)
    refine ⟨fun i => if i = n then z + C else f i, fun i hi j hj hij => ?_⟩
    dsimp only
    split_ifs with h1 h2
    · exact (hij (h1.trans h2.symm)).elim
    · exact hu j (by omega)
    · intro hm; exact hu i (by omega) (by simpa [neg_sub] using neg_mem hm)
    · exact hf i (by omega) j (by omega) hij

end OMA332

theorem OMA.solution : Erdos332.erdos_332.answer = OMA.answer → type_of% @Erdos332.erdos_332 := by
  intro hans A hA
  rw [hans] at hA
  by_contra hns
  obtain ⟨k, hk⟩ := OMA332.freq hA
  obtain ⟨f, hf⟩ := OMA332.seq hns (k + 1)
  exact OMA332.core hk f hf
