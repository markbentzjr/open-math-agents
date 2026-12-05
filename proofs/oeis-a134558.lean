import OMAStatements.S_oeis_a134558

open Equiv (Perm)

-- Problem: A134558: Array read by antidiagonals, a(n,k) = gamma(n+1,k)*e^k, where gamma(n,k) is the upper incomplete gamma function and e is the exponential constant 2.71828...
-- Upstream: formal-conjectures statements/oeis-a134558.lean:0 (declaration OMA.S_oeis_a134558.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: the entry (sigma i, i) of the matrix is (if sigma i = i then k else 0) + 1, so the
-- product over i expands into the sum, over the subsets t of Fin n fixed pointwise by sigma, of
-- k^|t|. Exchanging the sums, the permutations fixing t pointwise are the permutations of the
-- complement of t, (n - |t|)! of them. Grouping the subsets by size gives
-- Sum_j binomial(n,j) (n-j)! k^j, which is the defining sum read backwards.

namespace S07A134558

open OMA.S_oeis_a134558 Finset

theorem prod_expand (n k : ℕ) (σ : Perm (Fin n)) :
    ∏ i, (if σ i = i then k + 1 else 1) =
      ∑ t ∈ (univ : Finset (Fin n)).powerset, (if (∀ i ∈ t, σ i = i) then k ^ t.card else 0) := by
  have h1 : ∏ i, (if σ i = i then k + 1 else 1) =
      ∏ i ∈ (univ : Finset (Fin n)), ((if σ i = i then k else 0) + 1) := by
    apply prod_congr rfl
    intro i _
    by_cases h : σ i = i
    · simp [h]
    · simp [h]
  rw [h1, prod_add]
  apply sum_congr rfl
  intro t _
  rw [prod_const_one, mul_one]
  by_cases hc : ∀ i ∈ t, σ i = i
  · rw [if_pos hc, ← prod_const]
    exact prod_congr rfl (fun i hi => if_pos (hc i hi))
  · rw [if_neg hc]
    have hex : ∃ i ∈ t, ¬ σ i = i := by
      by_contra hcon
      apply hc
      intro i hi
      by_contra h
      exact hcon ⟨i, hi, h⟩
    obtain ⟨i, hi, hne⟩ := hex
    exact prod_eq_zero hi (if_neg hne)

theorem card_fix (n : ℕ) (t : Finset (Fin n)) :
    (Finset.univ.filter (fun σ : Perm (Fin n) => ∀ i ∈ t, σ i = i)).card =
      (n - t.card).factorial := by
  have hq : ∀ σ : Perm (Fin n), (∀ i ∈ t, σ i = i) ↔ (∀ a, ¬ (a ∉ t) → σ a = a) :=
    fun σ => ⟨fun h a ha => h a (not_not.mp ha), fun h a ha => h a (not_not.mpr ha)⟩
  have e : {σ : Perm (Fin n) // ∀ i ∈ t, σ i = i} ≃ Perm {i : Fin n // i ∉ t} :=
    (Equiv.subtypeEquivRight hq).trans (Equiv.Perm.subtypeEquivSubtypePerm (fun i => i ∉ t)).symm
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

theorem main_proof (n k : ℕ) : (M n k).permanent = a n k := by
  have h0 : (M n k).permanent =
      ∑ σ : Perm (Fin n), ∏ i, (if σ i = i then k + 1 else 1) := rfl
  have h2 : ∑ σ : Perm (Fin n), ∏ i, (if σ i = i then k + 1 else 1) =
      ∑ σ : Perm (Fin n), ∑ t ∈ (univ : Finset (Fin n)).powerset,
        (if (∀ i ∈ t, σ i = i) then k ^ t.card else 0) :=
    sum_congr rfl (fun σ _ => prod_expand n k σ)
  have h3 : ∑ σ : Perm (Fin n), ∑ t ∈ (univ : Finset (Fin n)).powerset,
        (if (∀ i ∈ t, σ i = i) then k ^ t.card else 0) =
      ∑ t ∈ (univ : Finset (Fin n)).powerset, ∑ σ : Perm (Fin n),
        (if (∀ i ∈ t, σ i = i) then k ^ t.card else 0) := sum_comm
  have h4 : ∑ t ∈ (univ : Finset (Fin n)).powerset, ∑ σ : Perm (Fin n),
        (if (∀ i ∈ t, σ i = i) then k ^ t.card else 0) =
      ∑ t ∈ (univ : Finset (Fin n)).powerset, (n - t.card).factorial * k ^ t.card := by
    apply sum_congr rfl
    intro t _
    rw [← sum_filter, sum_const, smul_eq_mul, card_fix]
  have h5 : ∑ t ∈ (univ : Finset (Fin n)).powerset, (n - t.card).factorial * k ^ t.card =
      ∑ j ∈ range ((univ : Finset (Fin n)).card + 1),
        ((univ : Finset (Fin n)).card).choose j • ((n - j).factorial * k ^ j) :=
    sum_powerset_apply_card (fun j => (n - j).factorial * k ^ j)
  have h6 : ∑ j ∈ range (n + 1), n.choose j • ((n - j).factorial * k ^ j) =
      ∑ j ∈ range (n + 1), (n + 1 - 1 - j).factorial * n.choose (n + 1 - 1 - j) *
        k ^ (n - (n + 1 - 1 - j)) := by
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by
      rw [mem_range] at hj
      omega
    rw [show n + 1 - 1 - j = n - j by omega, Nat.choose_symm hj', show n - (n - j) = j by omega,
      smul_eq_mul]
    ring
  rw [h0, h2, h3, h4, h5, card_univ, Fintype.card_fin, h6]
  exact sum_range_reflect (fun m => m.factorial * n.choose m * k ^ (n - m)) (n + 1)

end S07A134558

theorem OMA.solution : type_of% @OMA.S_oeis_a134558.main :=
  fun n k => S07A134558.main_proof n k