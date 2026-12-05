import OMAStatements.S_oeis_a394676

namespace OMA.S_oeis_a394676

private noncomputable def term (i : ℕ) := a (i + 1)
private noncomputable def sumFour (i : ℕ) :=
  term i + term (i + 1) + term (i + 2) + term (i + 3)

private theorem term_zero : term 0 = 1 := rfl

private theorem term_succ (i : ℕ) : term (i + 1) = next (terms (i + 1)) := by
  simp only [term, a, terms, List.getLastD_concat]

private theorem length_terms (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ i => simp only [terms, List.length_append, List.length_cons, List.length_nil,
                           Nat.zero_add, ih]

private theorem getD_terms (n i : ℕ) (h : i < n) : (terms n).getD i 0 = term i := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ j =>
      rw [show terms (j + 1 + 1) = terms (j + 1) ++ [next (terms (j + 1))] from rfl]
      by_cases hi : i < j + 1
      · rw [List.getD_append _ _ _ _ (by simpa only [length_terms] using hi)]
        exact ih hi
      · obtain rfl : i = j + 1 := by omega
        rw [List.getD_append_right _ _ _ _ (by rw [length_terms]), length_terms,
          Nat.sub_self, term_succ]
        rfl

private def admissible (L : List ℕ) : Set ℕ :=
  {m | L.getLastD 0 < m ∧ ∀ k, k + 3 < L.length →
    L.getD k 0 + L.getD (k + 1) 0 + L.getD (k + 2) 0 + L.getD (k + 3) 0 ≠ m}

private theorem next_spec (L : List ℕ) : next L ∈ admissible L := by
  refine Nat.sInf_mem (s := admissible L) ?_
  let M := (L.foldr max 0)
  have bound (k : ℕ) : L.getD k 0 ≤ M := by
    dsimp [M]
    clear M
    induction L generalizing k with
    | nil => simp
    | cons x xs ih =>
      cases k with
      | zero => exact le_max_left _ _
      | succ k => exact (ih k).trans (le_max_right _ _)
  refine ⟨L.getLastD 0 + 4 * M + 1, ?_, ?_⟩
  · omega
  · intro k _
    have := bound k
    have := bound (k + 1)
    have := bound (k + 2)
    have := bound (k + 3)
    omega

private theorem term_mono : StrictMono term :=
  strictMono_nat_of_lt_succ fun i => by
    rw [term_succ]
    exact (next_spec (terms (i + 1))).1

private theorem index_le_term (i : ℕ) : i + 1 ≤ term i := by
  induction i with
  | zero => rw [term_zero]
  | succ i ih =>
    exact (Nat.succ_le_succ ih).trans (term_mono (Nat.lt_succ_self i))

private theorem term_pos (i : ℕ) : 0 < term i :=
  (Nat.succ_pos i).trans_le (index_le_term i)

private theorem sum_mono : StrictMono sumFour := by
  intro i j h
  dsimp [sumFour]
  have := term_mono h
  have := term_mono (show i + 1 < j + 1 by omega)
  have := term_mono (show i + 2 < j + 2 by omega)
  have := term_mono (show i + 3 < j + 3 by omega)
  omega

private theorem sum_ne_term (k i : ℕ) : sumFour k ≠ term i := by
  by_cases h : k + 3 < i
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hs := (next_spec (terms (j + 1))).2 k (by rwa [length_terms])
    rw [getD_terms _ _ (by omega), getD_terms _ _ (by omega),
      getD_terms _ _ (by omega), getD_terms _ _ h, ← term_succ] at hs
    exact hs
  · have hi := term_mono.monotone (show i ≤ k + 3 by omega)
    have hp := term_pos k
    unfold sumFour
    omega

private theorem skipped (n m : ℕ) (hm : 0 < m) (hn : m ≤ term n)
    (hne : ∀ i ≤ n, term i ≠ m) : ∃ k, k + 3 < n ∧ sumFour k = m := by
  induction n with
  | zero =>
    rw [term_zero] at hn
    exact (hne 0 le_rfl (by rw [term_zero]; omega)).elim
  | succ n ih =>
    by_cases h : m ≤ term n
    · obtain ⟨k, hk, he⟩ := ih h (fun i hi => hne i (by omega))
      exact ⟨k, by omega, he⟩
    · classical
      have hm' : m < next (terms (n + 1)) := by
        rw [← term_succ]
        exact lt_of_le_of_ne hn (Ne.symm (hne (n + 1) le_rfl))
      have hbad := Nat.notMem_of_lt_sInf (s := admissible (terms (n + 1))) hm'
      change ¬ (term n < m ∧ ∀ k, k + 3 < (terms (n + 1)).length →
        (terms (n + 1)).getD k 0 + (terms (n + 1)).getD (k + 1) 0 +
        (terms (n + 1)).getD (k + 2) 0 + (terms (n + 1)).getD (k + 3) 0 ≠ m) at hbad
      rw [length_terms] at hbad
      push Not at hbad
      obtain ⟨k, hk, he⟩ := hbad (by omega)
      rw [getD_terms _ _ (by omega), getD_terms _ _ (by omega),
        getD_terms _ _ (by omega), getD_terms _ _ hk] at he
      exact ⟨k, hk, he⟩

open Finset

private noncomputable def used (n : ℕ) := (range (n + 1)).image term
private noncomputable def missing (n x : ℕ) := Icc 1 x \ used n

private theorem card_missing (n x : ℕ) (hx : term n ≤ x) :
    (missing n x).card = x - (n + 1) := by
  have hsub : used n ⊆ Icc 1 x := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    have hi' : i ≤ n := by simpa using mem_range.mp hi
    exact mem_Icc.mpr ⟨term_pos i, (term_mono.monotone hi').trans hx⟩
  rw [missing, card_sdiff_of_subset hsub, Nat.card_Icc, used,
    card_image_of_injective _ term_mono.injective, card_range]
  omega

private theorem div_four_sum (x : ℕ) :
    x / 4 + (x + 1) / 4 + (x + 2) / 4 + (x + 3) / 4 = x := by
  have h : x % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases x % 4 <;> omega

-- Induct on both bounds. The lower bound counts early forbidden sums, and the
-- upper bound uses the lower bound on the summands of each skipped value.
private theorem bounds (n : ℕ) :
    n + 1 + (n - 5) / 4 ≤ term n ∧ term n ≤ n + 1 + n / 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · let j := (n - 5) / 4
      change n + 1 + j ≤ term n
      by_contra! h
      have hx : term n ≤ n + j := by omega
      have hsub : (range j).image sumFour ⊆ missing n (n + j) := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        have hk' := mem_range.mp hk
        have hj : 4 * j ≤ n - 5 := by dsimp [j]; omega
        have h₀ := (ih k (by omega)).2
        have h₁ := (ih (k + 1) (by omega)).2
        have h₂ := (ih (k + 2) (by omega)).2
        have h₃ := (ih (k + 3) (by omega)).2
        have hdiv := div_four_sum k
        have hpos := term_pos k
        have hbound : sumFour k ≤ 5 * k + 10 := by unfold sumFour; omega
        apply mem_sdiff.mpr
        refine ⟨mem_Icc.mpr ⟨?_, by omega⟩, ?_⟩
        · unfold sumFour
          omega
        · intro hmem
          obtain ⟨i, _, he⟩ := mem_image.mp hmem
          exact sum_ne_term k i he.symm
      have hc := card_le_card hsub
      rw [card_image_of_injective _ sum_mono.injective, card_range, card_missing n _ hx] at hc
      have hcard := (index_le_term n).trans hx
      omega
    · have hsub : missing n (term n) ⊆ (range ((term n - 1) / 5)).image sumFour := by
        intro m hm
        obtain ⟨hm, hmiss⟩ := mem_sdiff.mp hm
        obtain ⟨hpos, hle⟩ := mem_Icc.mp hm
        have hne (i : ℕ) (hi : i ≤ n) : term i ≠ m := by
          intro he
          exact hmiss (mem_image.mpr ⟨i, mem_range.mpr (by omega), he⟩)
        obtain ⟨k, hk, rfl⟩ := skipped n m hpos hle hne
        have h₀ := (ih k (by omega)).1
        have h₁ := (ih (k + 1) (by omega)).1
        have h₂ := (ih (k + 2) (by omega)).1
        have h₃ := (ih (k + 3) hk).1
        have hb : 5 * (k + 1) ≤ sumFour k := by
          unfold sumFour
          by_cases h : k < 5
          · omega
          · have hdiv := div_four_sum (k - 5)
            rw [show k - 5 + 1 = k + 1 - 5 by omega,
              show k - 5 + 2 = k + 2 - 5 by omega,
              show k - 5 + 3 = k + 3 - 5 by omega] at hdiv
            omega
        have ht := hne n le_rfl
        exact mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
      have hc := card_le_card hsub
      rw [card_missing n _ le_rfl, card_image_of_injective _ sum_mono.injective, card_range] at hc
      omega

end OMA.S_oeis_a394676

theorem OMA.solution : type_of% @OMA.S_oeis_a394676.main := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have h := (OMA.S_oeis_a394676.bounds i).2
  change OMA.S_oeis_a394676.term i ≤ (5 * (i + 1) - 1) / 4
  omega

