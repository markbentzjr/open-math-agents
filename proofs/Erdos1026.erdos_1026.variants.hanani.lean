import FormalConjectures.ErdosProblems.«1026»

/-!
Hanani's bound on monotonic partitions. See Haim Hanani,
*On the number of monotonic subsequences*, Bulletin of the Research Council of Israel,
Section F (1957/58), pp. 11–13. Erdős reports the finite threshold in Problem 22 of
*Some unsolved problems in graph theory and combinatorial analysis* (1971),
https://www.renyi.hu/~p_erdos/1971-25.pdf#page=11.
-/

open Filter
open scoped Finset
open Finset

/-- If increasing subsequences have bounded length, their ending lengths give decreasing classes. -/
theorem OMA.dp {n k : ℕ} (x : Fin n → ℝ)
    (U : Finset (Fin n))
    (hb : ∀ S ⊆ U, MonotoneOn x (S : Set (Fin n)) → S.card ≤ k) :
    ∃ W : Fin k → Finset (Fin n),
      (∀ j, AntitoneOn x (W j : Set (Fin n))) ∧
      (Pairwise fun i j => Disjoint (W i) (W j)) ∧
      univ.biUnion W = U := by
  classical
  let ch (i : Fin n) : Finset (Finset (Fin n)) := U.powerset.filter fun (S : Finset (Fin n)) =>
    MonotoneOn x (S : Set (Fin n)) ∧ i ∈ S ∧ ∀ j ∈ S, j ≤ i
  let ht (i : Fin n) := (ch i).sup card
  have h1 (i : Fin n) (hi : i ∈ U) : ({i} : Finset (Fin n)) ∈ ch i := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi), ?_⟩
    simp only [coe_singleton, mem_singleton, forall_eq, le_refl, and_true]
    intro a ha b hb _
    simp only [Set.mem_singleton_iff] at ha hb
    simp [ha, hb]
  have hpos (i : Fin n) (hi : i ∈ U) : 1 ≤ ht i := by
    simpa only [card_singleton] using le_sup (f := card) (h1 i hi)
  have hmax (i : Fin n) : ht i ≤ k := by
    apply Finset.sup_le
    intro S hS
    obtain ⟨hsu, hmo, _, _⟩ := mem_filter.mp hS
    exact hb S (mem_powerset.mp hsu) hmo
  have hstep (i j : Fin n) (hi : i ∈ U) (hj : j ∈ U) (hij : i < j) (hxy : x i ≤ x j) :
      ht i < ht j := by
    obtain ⟨S, hS, hcard⟩ := exists_mem_eq_sup (ch i) ⟨{i}, h1 i hi⟩ card
    obtain ⟨hsu, hmo, hi3, hto⟩ := mem_filter.mp hS
    have hj2 : j ∉ S := fun h => (not_le_of_gt hij) (hto j h)
    have hi2 : insert j S ∈ ch j := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hj (mem_powerset.mp hsu)),
        ?_, mem_insert_self j S, ?_⟩
      · intro a ha b hb hab
        obtain haj | haS := mem_insert.mp ha
        · subst a
          obtain hbj | hbS := mem_insert.mp hb
          · subst b
            rfl
          · exact ((not_lt_of_ge hab) ((hto b hbS).trans_lt hij)).elim
        · obtain hbj | hbS := mem_insert.mp hb
          · subst b
            exact (hmo haS hi3 (hto a haS)).trans hxy
          · exact hmo haS hbS hab
      · intro a ha
        obtain rfl | ha := mem_insert.mp ha
        · rfl
        · exact (hto a ha).trans hij.le
    have hle := le_sup (f := card) hi2
    rw [card_insert_of_notMem hj2, ← hcard] at hle
    exact hle
  let W (j : Fin k) := U.filter fun i => ht i = j.val + 1
  refine ⟨W, ?_, ?_, ?_⟩
  · intro j a ha b hb hab
    obtain ⟨haU, haeq⟩ := mem_filter.mp ha
    obtain ⟨hbU, hbeq⟩ := mem_filter.mp hb
    by_contra! h
    have hab' : a < b := lt_of_le_of_ne hab (by
      intro he
      exact (lt_irrefl _) (he ▸ h))
    exact ((hstep a b haU hbU hab' h.le).ne) (haeq.trans hbeq.symm)
  · intro i j hij
    apply disjoint_left.mpr
    intro a hai haj
    have hi := (mem_filter.mp hai).2
    have hj := (mem_filter.mp haj).2
    apply hij
    apply Fin.ext
    omega
  · ext a
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact (mem_filter.mp hj).1
    · intro ha
      let j : Fin k := ⟨ht a - 1, by
        have hp := hpos a ha
        have hm := hmax a
        omega⟩
      refine ⟨j, mem_filter.mpr ⟨ha, ?_⟩⟩
      change ht a = ht a - 1 + 1
      have hp := hpos a ha
      omega

/-- The finite size bound for Hanani's inductive monotonic partition. -/
theorem OMA.hf {n : ℕ} (x : Fin n → ℝ)
    (k : ℕ) (U : Finset (Fin n)) (hcard : 2 * U.card ≤ k * (k + 3)) :
    ∃ W : Fin k → Finset (Fin n),
      (∀ j, MonotoneOn x (W j : Set (Fin n)) ∨ AntitoneOn x (W j : Set (Fin n))) ∧
      (Pairwise fun i j => Disjoint (W i) (W j)) ∧
      univ.biUnion W = U := by
  classical
  induction k generalizing U with
  | zero =>
    have hU : U = ∅ := card_eq_zero.mp (by omega)
    refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
    · exact fun j => j.elim0
    · exact fun j => j.elim0
    · simp [hU]
  | succ k ih =>
    by_cases hl : ∃ S ⊆ U, MonotoneOn x (S : Set (Fin n)) ∧ k + 2 ≤ S.card
    · obtain ⟨T, htu, tm, tc⟩ := hl
      obtain ⟨S, hst, sc⟩ := exists_subset_card_eq tc
      have sm : MonotoneOn x (S : Set (Fin n)) := tm.mono hst
      have hsu : S ⊆ U := hst.trans htu
      let R := U \ S
      have hsum : R.card + S.card = U.card := card_sdiff_add_card_eq_card hsu
      have tr : (k + 1) * (k + 1 + 3) = k * (k + 3) + 2 * (k + 2) := by ring
      have hR : 2 * R.card ≤ k * (k + 3) := by omega
      obtain ⟨V, vm, vd, vc⟩ := ih R hR
      have vs (j : Fin k) : V j ⊆ R := by
        intro a ha
        rw [← vc]
        exact mem_biUnion.mpr ⟨j, mem_univ _, ha⟩
      have vp (j : Fin k) : Disjoint S (V j) := by
        apply disjoint_left.mpr
        intro a ha hV
        exact (mem_sdiff.mp (vs j hV)).2 ha
      let W : Fin (k + 1) → Finset (Fin n) := Fin.cases S V
      refine ⟨W, ?_, ?_, ?_⟩
      · exact Fin.cases (.inl sm) vm
      · intro a
        refine Fin.cases ?_ (fun i => ?_) a
        · intro b
          refine Fin.cases ?_ (fun j => ?_) b
          · intro h
            exact (h rfl).elim
          · exact fun _ => vp j
        · intro b
          refine Fin.cases ?_ (fun j => ?_) b
          · exact fun _ => (vp i).symm
          · exact fun h => vd (fun he => h (congrArg Fin.succ he))
      · ext a
        simp only [mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ, W,
          Fin.cases_zero, Fin.cases_succ]
        have hm : (∃ j, a ∈ V j) ↔ a ∈ R := by
          rw [← vc]
          simp only [mem_biUnion, mem_univ, true_and]
        rw [hm]
        exact ⟨fun h => h.elim (fun hS => hsu hS) (fun hR => (mem_sdiff.mp hR).1), fun ha => by
          by_cases h : a ∈ S
          · exact .inl h
          · exact .inr (mem_sdiff.mpr ⟨ha, h⟩)⟩
    · have hb (S : Finset (Fin n)) (hsu : S ⊆ U) (hmo : MonotoneOn x (S : Set (Fin n))) :
          S.card ≤ k + 1 := by
        by_contra! h
        exact hl ⟨S, hsu, hmo, by omega⟩
      obtain ⟨W, han, hdj, hcv⟩ := OMA.dp x U hb
      exact ⟨W, fun j => .inr (han j), hdj, hcv⟩

theorem OMA.solution : type_of% @Erdos1026.erdos_1026.variants.hanani := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 / ε) ^ 2)
  refine eventually_atTop.mpr ⟨N, fun n hn x _ => ?_⟩
  let k := ⌈Real.sqrt (2 * (n : ℝ))⌉₊
  have hk : Real.sqrt (2 * (n : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
  have hq : (Real.sqrt (2 * (n : ℝ))) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hksq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hcard : 2 * n ≤ k * (k + 3) := by
    have hc : (2 : ℝ) * n ≤ (k : ℝ) * ((k : ℝ) + 3) := by
      nlinarith only [hq, hksq, hkR]
    exact_mod_cast hc
  obtain ⟨W, hmo, hdj, hcv⟩ :=
    OMA.hf x k univ (by simpa only [card_univ, Fintype.card_fin]
      using hcard)
  refine ⟨k, W, hmo, hdj, hcv, ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlw : (1 / ε : ℝ) ≤ Real.sqrt (n : ℝ) := by
    calc
      _ = Real.sqrt ((1 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (hN.trans hnR)
  have hsm : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * ε := (div_le_iff₀ hε).mp hlw
  have hce : (k : ℝ) < Real.sqrt (2 * (n : ℝ)) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hce
  nlinarith only [hce, hsm]
