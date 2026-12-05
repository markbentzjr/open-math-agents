import OMAStatements.S_mo_211107
import Mathlib

/-!
MathOverflow 211107. A set `C` of cells of the `m` by `k` grid is the same thing as its family of
rows `i ↦ {x | (i, x) ∈ C}`; the size of `C` is the sum of the row sizes and
`|T_i ∩ C|` is the size of row `i`. So `bigN m k j` counts the families of `m` subsets of `[k]`
with sizes `c_1, ..., c_m ≤ j` adding up to `k`, which is the sum over such `(c_i)` of
`∏ C(k, c_i)`; expanding the `m`-th power of `∑_{i ≤ j} C(k, i) X ^ i` gives the same sum as the
coefficient of `X ^ k`. The second claim splits `max ≤ j` into `max = j` and `max ≤ j - 1`.
-/

namespace OMA.MO211107

open OMA.S_mo_211107 Finset

variable {m k : ℕ}

/-- Row `i` of a set of cells. -/
def fib (C : Finset (Fin m × Fin k)) (i : Fin m) : Finset (Fin k) :=
  Finset.univ.filter (fun x => (i, x) ∈ C)

/-- The set of cells with prescribed rows. -/
def unfib (f : Fin m → Finset (Fin k)) : Finset (Fin m × Fin k) :=
  Finset.univ.filter (fun p => p.2 ∈ f p.1)

lemma fib_unfib (f : Fin m → Finset (Fin k)) : fib (unfib f) = f := by
  funext i
  ext x
  simp [fib, unfib]

lemma unfib_fib (C : Finset (Fin m × Fin k)) : unfib (fib C) = C := by
  ext ⟨i, x⟩
  simp [fib, unfib]

lemma block_inter (C : Finset (Fin m × Fin k)) (i : Fin m) :
    block m k i ∩ C =
      (fib C i).map ⟨fun x => (i, x), fun x y h => (Prod.mk.inj h).2⟩ := by
  ext ⟨a, x⟩
  simp only [block, Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
    and_true, Finset.mem_map, fib, Finset.mem_filter, true_and]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨x, h, rfl⟩
  · rintro ⟨y, h, heq⟩
    have heq' : (i, y) = (a, x) := heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
    exact ⟨rfl, h⟩

lemma card_block_inter (C : Finset (Fin m × Fin k)) (i : Fin m) :
    (block m k i ∩ C).card = (fib C i).card := by
  rw [block_inter, Finset.card_map]

lemma card_eq_sum (C : Finset (Fin m × Fin k)) : C.card = ∑ i, (fib C i).card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin m × Fin k => p.1) (s := C)
    (t := Finset.univ) (by intro x _; simp)
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [← card_block_inter]
  congr 1
  ext ⟨a, x⟩
  simp only [block, Finset.mem_filter, Finset.mem_inter, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_univ, and_true]
  tauto

lemma maxMeet_le_iff (C : Finset (Fin m × Fin k)) (j : ℕ) :
    maxMeet m k C ≤ j ↔ ∀ i, (fib C i).card ≤ j := by
  unfold maxMeet
  rw [Finset.sup_le_iff]
  constructor
  · intro h i
    rw [← card_block_inter]
    exact h i (Finset.mem_univ i)
  · intro h i _
    rw [card_block_inter]
    exact h i

lemma bigN_eq (m k j : ℕ) :
    bigN m k j = ((Finset.univ : Finset (Fin m → Finset (Fin k))).filter
      (fun f => (∑ i, (f i).card = k) ∧ ∀ i, (f i).card ≤ j)).card := by
  unfold bigN
  apply Finset.card_bij (fun C _ => fib C)
  · intro C hC
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hC
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, (maxMeet_le_iff C j).mp hC.2⟩
    rw [← card_eq_sum]
    exact hC.1.2
  · intro C₁ _ C₂ _ h
    rw [← unfib_fib C₁, ← unfib_fib C₂, h]
  · intro f hf
    rw [Finset.mem_filter] at hf
    refine ⟨unfib f, ?_, fib_unfib f⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [card_eq_sum, fib_unfib]
      exact hf.2.1
    · rw [maxMeet_le_iff, fib_unfib]
      exact hf.2.2

lemma count_fun (m k j s : ℕ) :
    ((Finset.univ : Finset (Fin m → Finset (Fin k))).filter
      (fun f => (∑ i, (f i).card = s) ∧ ∀ i, (f i).card ≤ j)).card =
    ∑ c ∈ Fintype.piFinset (fun _ : Fin m => Finset.range (j + 1)),
      if ∑ i, c i = s then ∏ i, k.choose (c i) else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun (f : Fin m → Finset (Fin k)) i => (f i).card)
    (t := Fintype.piFinset (fun _ : Fin m => Finset.range (j + 1)))]
  · apply Finset.sum_congr rfl
    intro c hc
    split_ifs with hs
    · have hfib : (Finset.filter (fun f : Fin m → Finset (Fin k) => (fun i => (f i).card) = c)
          (Finset.filter (fun f : Fin m → Finset (Fin k) =>
            (∑ i, (f i).card = s) ∧ ∀ i, (f i).card ≤ j) Finset.univ)) =
          Fintype.piFinset (fun i => Finset.powersetCard (c i) (Finset.univ : Finset (Fin k))) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · rintro ⟨_, rfl⟩ i
          rfl
        · intro h
          have hfc : (fun i => (f i).card) = c := funext h
          refine ⟨⟨?_, ?_⟩, hfc⟩
          · rw [← hs]
            exact Finset.sum_congr rfl (fun i _ => h i)
          · intro i
            rw [h i]
            have := Fintype.mem_piFinset.mp hc i
            exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
      rw [hfib, Fintype.card_piFinset]
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro f hf hfc
      rw [Finset.mem_filter] at hf
      apply hs
      rw [← hfc]
      exact hf.2.1
  · intro f hf
    have hf' := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
    refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr ?_)
    intro i
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hf'.2 i))

lemma coeff_pow (m k j s : ℕ) :
    ((blockPoly k j) ^ m).coeff s =
      ∑ c ∈ Fintype.piFinset (fun _ : Fin m => Finset.range (j + 1)),
        if ∑ i, c i = s then ∏ i, k.choose (c i) else 0 := by
  have h1 : (blockPoly k j) ^ m = ∏ _i : Fin m, blockPoly k j := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1]
  unfold blockPoly
  rw [Finset.prod_univ_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro c _
  have h2 : ∏ i : Fin m, (Polynomial.C (k.choose (c i)) * Polynomial.X ^ (c i) : Polynomial ℕ) =
      Polynomial.C (∏ i, k.choose (c i)) * Polynomial.X ^ (∑ i, c i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod]
  rw [h2, Polynomial.coeff_C_mul_X_pow]
  by_cases h : ∑ i, c i = s
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

end OMA.MO211107

open OMA.S_mo_211107 OMA.MO211107 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_211107.main := by
  intro m k j
  constructor
  · rw [bigN_eq, count_fun, coeff_pow]
  · intro hj
    have hsplit : bigN m k j = smallN m k j + bigN m k (j - 1) := by
      unfold bigN smallN
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext C
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hC, hle⟩
          rcases Nat.lt_or_ge (maxMeet m k C) j with h | h
          · right
            exact ⟨hC, by omega⟩
          · left
            exact ⟨hC, by omega⟩
        · rintro (⟨hC, h⟩ | ⟨hC, h⟩)
          · exact ⟨hC, by omega⟩
          · exact ⟨hC, by omega⟩
      · rw [Finset.disjoint_filter]
        intro C _ h1 h2
        omega
    omega
