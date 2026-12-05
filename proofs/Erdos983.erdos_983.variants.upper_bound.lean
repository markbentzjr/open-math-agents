import FormalConjectures.ErdosProblems.«983»

/-! Erdős and Straus's bound, reported in Erdős, Some applications of graph theory
to number theory (1970), p. 139: https://www.renyi.hu/~p_erdos/1970-20.pdf.
Keep all small primes and select the large primes by the sizes of their fibers. -/

open scoped BigOperators

open Finset

theorem sel {B : Finset ℕ} (weight : ℕ → ℕ) (a s : ℕ)
    (hsize : s + 1 ≤ B.card) (htotal : s + B.card < a + ∑ p ∈ B, weight p) :
    ∃ T ⊆ B, T.card = s + 1 ∧ 2 * (s + 1) ≤ a + ∑ p ∈ T, weight p := by
  classical
  induction B using strongInductionOn with
  | _ B ih =>
    by_cases heq : B.card = s + 1
    · exact ⟨B, Subset.rfl, heq, by omega⟩
    by_cases hlight : ∃ p ∈ B, weight p ≤ 1
    · obtain ⟨p, hp, hw⟩ := hlight
      have := card_erase_add_one hp
      have := sum_erase_add B weight hp
      obtain ⟨T, hTB, hT, hcount⟩ := ih (B.erase p) (erase_ssubset hp) (by omega) (by omega)
      exact ⟨T, hTB.trans (erase_subset _ _), hT, hcount⟩
    · obtain ⟨T, hTB, hT⟩ := exists_subset_card_eq hsize
      have hweights : (∑ _ ∈ T, 2) ≤ ∑ p ∈ T, weight p :=
        sum_le_sum fun p hp => by
          have : ¬ weight p ≤ 1 := fun h => hlight ⟨p, hTB hp, h⟩
          omega
      simp [hT] at hweights
      exact ⟨T, hTB, hT, by omega⟩

theorem uq {n m p q : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors)
    (hpl : n.sqrt < p) (hql : n.sqrt < q) : p = q := by
  by_contra hne
  have hp' := Nat.mem_primeFactors.mp hp
  have hq' := Nat.mem_primeFactors.mp hq
  have := (Nat.le_of_dvd hm
    (((Nat.coprime_primes hp'.1 hq'.1).2 hne).mul_dvd_of_dvd_of_dvd hp'.2.1 hq'.2.1)).trans hmn
  rcases le_total p q with h | h <;>
    nlinarith [Nat.sqrt_lt.mp hpl, Nat.sqrt_lt.mp hql, Nat.mul_le_mul_left p h,
      Nat.mul_le_mul_right q h]

theorem OMA.solution : type_of% @Erdos983.erdos_983.variants.upper_bound := by
  classical
  intro n
  by_cases hn : Nat.primeCounting n ≤ 2 * Nat.primeCounting n.sqrt + 1
  · exact (Erdos983.erdos_983.variants.le_primeCounting (Nat.lt_succ_self _)).trans hn
  apply Erdos983.f_le
  intro A hA hcard
  let primes (k : ℕ) : Finset ℕ := (range (k + 1)).filter Nat.Prime
  let P := primes n.sqrt
  let B := primes n \ P
  have hprimeCard (k : ℕ) : (primes k).card = Nat.primeCounting k := by
    simp [primes, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hPB : P ⊆ primes n := fun p hp => by
    simp [P, primes] at hp ⊢
    exact ⟨by have := Nat.sqrt_le_self n; omega, hp.2⟩
  have hBCard : B.card + P.card = Nat.primeCounting n := by
    rw [← hprimeCard]
    exact card_sdiff_add_card_eq_card hPB
  have hp0 : 0 ∉ B := fun h => Nat.not_prime_zero (mem_filter.mp (mem_sdiff.mp h).1).2
  let g (m : ℕ) : ℕ := if h : ∃ p ∈ m.primeFactors, n.sqrt < p then h.choose else 0
  have hfactor {m p : ℕ} (hm : m ∈ A) (hp : p ∈ m.primeFactors) (h : n.sqrt < p) : g m = p := by
    have hh : ∃ q ∈ m.primeFactors, n.sqrt < q := ⟨p, hp, h⟩
    have hm' := mem_Icc.mp (hA hm)
    simp only [g, dif_pos hh]
    exact uq (by omega) hm'.2 hh.choose_spec.1 hp hh.choose_spec.2 h
  have hmaps : (A : Set ℕ).MapsTo g (insert 0 B : Finset ℕ) := by
    intro m hm
    change g m ∈ insert 0 B
    by_cases h : ∃ p ∈ m.primeFactors, n.sqrt < p
    · have hm' := mem_Icc.mp (hA hm)
      have hprime := Nat.mem_primeFactors.mp h.choose_spec.1
      have hle := (Nat.le_of_dvd (by omega) hprime.2.1).trans hm'.2
      have := h.choose_spec.2
      simp only [g, dif_pos h]
      exact mem_insert_of_mem (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), hprime.1⟩,
        fun hmem => by have := mem_range.1 (mem_filter.1 hmem).1; omega⟩)
    · simp only [g, dif_neg h]; exact mem_insert_self _ _
  let weight (p : ℕ) := (A.filter fun m => g m = p).card
  have htotal : A.card = weight 0 + ∑ p ∈ B, weight p := by
    rw [card_eq_sum_card_fiberwise hmaps]
    exact sum_insert hp0
  have hPCard : P.card = Nat.primeCounting n.sqrt := hprimeCard _
  obtain ⟨T, hTB, hTCard, hcount⟩ := sel weight (weight 0) P.card (B := B) (by omega) (by omega)
  have hdisj : Disjoint P T := disjoint_left.mpr fun p hp ht => (mem_sdiff.mp (hTB ht)).2 hp
  refine ⟨P ∪ T, by rw [card_union_of_disjoint hdisj, hTCard, hPCard]; omega, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact (mem_filter.mp hp).2
    · exact (mem_filter.mp (mem_sdiff.mp (hTB hp)).1).2
  · have hsubset : A.filter (fun m => g m ∈ insert 0 T) ⊆
        A.filter (fun m => ∀ p ∈ m.primeFactors, p ∈ P ∪ T) := by
      intro m hm
      obtain ⟨ha, hg⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨ha, fun p hp => ?_⟩
      by_cases h : p ≤ n.sqrt
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_range.mpr (by omega), (Nat.mem_primeFactors.mp hp).1⟩)
      · rw [hfactor ha hp (by omega)] at hg
        rcases mem_insert.mp hg with he | ht
        · omega
        · exact mem_union_right _ ht
    have hcardF : (A.filter fun m => g m ∈ insert 0 T).card =
        weight 0 + ∑ p ∈ T, weight p := by
      rw [← sum_card_fiberwise_eq_card_filter A (insert 0 T) g]
      exact sum_insert fun h => hp0 (hTB h)
    have hle := card_le_card hsubset
    rw [hcardF] at hle
    exact (show 2 * Nat.primeCounting n.sqrt + 1 < 2 * (P.card + 1) by omega).trans_le
      (hcount.trans hle)
