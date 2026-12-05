import OMAStatements.S_mo_480059

/-!
Proof. Let X_1, X_2, ... be independent fair signs (±1), realized on the product space of
independent fair coins, and let N = 1 if X_1 = X_2 and N = 2 otherwise. Write E = {X_1 = X_2}.

Flipping the first coin preserves the product measure and exchanges E with its complement. So if T
is an event that does not depend on the first coin, then P(T ∩ E) = P(T minus E) = P(T) / 2
(`key`). With T the whole space, P(E) = 1/2.

- {N = 1} = E, and the tail (X_k)_{k ≥ 2} does not depend on the first coin: independent.
- {N = 2} is the complement of E, and the tail (X_k)_{k ≥ 3} does not depend on the first coin:
  independent.
- {N = n} is empty for every other n.

So the hypothesis holds. But μ = 0, σ^2 = 1, S_N = X_1 on E (square 1) and S_N = X_1 + X_2 = 0
off E. Hence E[(S_N - Nμ)^2] = 1/2, while σ^2 E[N] = 1/2 + 2 · 1/2 = 3/2.
-/

open MeasureTheory ProbabilityTheory

/-- The fair coin. -/
noncomputable abbrev coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The law of a sequence of independent fair coins. -/
noncomputable abbrev Pm : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => coin

/-- The sign of a coin. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The increments. -/
def Xs (k : ℕ) (ω : ℕ → Bool) : ℝ := sgn (ω k)

/-- The random time: 1 if the first two signs agree, 2 otherwise. -/
def Ns (ω : ℕ → Bool) : ℕ := if ω 0 = ω 1 then 1 else 2

/-- Flip the first coin. -/
def flip0 (ω : ℕ → Bool) : ℕ → Bool := fun i => if i = 0 then !(ω i) else ω i

theorem coin_flip : coin.map not = coin := by
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, PMF.toMeasure_apply_fintype,
    PMF.toMeasure_apply_fintype]
  simp only [Fintype.sum_bool, Set.indicator, PMF.uniformOfFintype_apply, Set.mem_preimage,
    Bool.not_true, Bool.not_false]
  exact add_comm _ _

theorem measurable_flip : Measurable flip0 :=
  measurable_pi_lambda _ fun i =>
    (Measurable.of_discrete (f := fun b : Bool => if i = 0 then !b else b)).comp
      (measurable_pi_apply i)

theorem flip_pres : Pm.map flip0 = Pm := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => coin)
    (f := fun i : ℕ => fun b : Bool => if i = 0 then !b else b) (fun i => Measurable.of_discrete)
  have e : (fun (x : ℕ → Bool) (i : ℕ) => (fun b : Bool => if i = 0 then !b else b) (x i)) =
      flip0 := rfl
  rw [e] at h
  rw [h]
  congr 1
  funext i
  by_cases hi : i = 0
  · simp only [hi, if_true]
    exact coin_flip
  · simp only [hi, if_false]
    exact Measure.map_id

theorem meas_X (k : ℕ) : Measurable (Xs k) :=
  (Measurable.of_discrete (f := sgn)).comp (measurable_pi_apply k)

theorem meas_E : MeasurableSet {ω : ℕ → Bool | ω 0 = ω 1} :=
  measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)

theorem key (T : Set (ℕ → Bool)) (hT : MeasurableSet T) (hinv : flip0 ⁻¹' T = T) :
    Pm (T ∩ {ω | ω 0 = ω 1}) = 2⁻¹ * Pm T ∧ Pm (T \ {ω | ω 0 = ω 1}) = 2⁻¹ * Pm T := by
  have h1 : Pm (T \ {ω | ω 0 = ω 1}) = Pm (T ∩ {ω | ω 0 = ω 1}) := by
    have hpre : flip0 ⁻¹' (T ∩ {ω | ω 0 = ω 1}) = T \ {ω | ω 0 = ω 1} := by
      ext ω
      have hω : flip0 ω ∈ T ↔ ω ∈ T := by rw [← Set.mem_preimage, hinv]
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, hω]
      unfold flip0
      cases h0 : ω 0 <;> cases h1 : ω 1 <;> simp
    rw [← hpre, ← Measure.map_apply measurable_flip (hT.inter meas_E), flip_pres]
  have h2 := measure_inter_add_sdiff (μ := Pm) T meas_E
  rw [h1] at h2
  have h3 : Pm (T ∩ {ω | ω 0 = ω 1}) = 2⁻¹ * Pm T := by
    rw [← h2, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  exact ⟨h3, h1.trans h3⟩

theorem PE : Pm {ω : ℕ → Bool | ω 0 = ω 1} = 2⁻¹ := by
  have h := (key Set.univ MeasurableSet.univ rfl).1
  rwa [Set.univ_inter, measure_univ, mul_one] at h

theorem PEc : Pm (Set.univ \ {ω : ℕ → Bool | ω 0 = ω 1}) = 2⁻¹ := by
  have h := (key Set.univ MeasurableSet.univ rfl).2
  rwa [measure_univ, mul_one] at h

theorem tail_inv (n : ℕ) (hn : 1 ≤ n) (B : Set (ℕ → ℝ)) :
    flip0 ⁻¹' {ω | (fun j : ℕ => Xs (n + j) ω) ∈ B} = {ω | (fun j : ℕ => Xs (n + j) ω) ∈ B} := by
  ext ω
  have e : (fun j : ℕ => Xs (n + j) (flip0 ω)) = fun j : ℕ => Xs (n + j) ω := by
    funext j
    unfold Xs flip0
    rw [if_neg (by omega)]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, e]

theorem tail_meas (n : ℕ) (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) :
    MeasurableSet {ω : ℕ → Bool | (fun j : ℕ => Xs (n + j) ω) ∈ B} :=
  (measurable_pi_lambda _ fun j => meas_X (n + j)) hB

theorem tail_indep (n : ℕ) (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) :
    Pm {ω | Ns ω = n ∧ (fun j : ℕ => Xs (n + j) ω) ∈ B} =
      Pm {ω | Ns ω = n} * Pm {ω | (fun j : ℕ => Xs (n + j) ω) ∈ B} := by
  by_cases h1 : n = 1
  · subst h1
    have hk := (key _ (tail_meas 1 B hB) (tail_inv 1 le_rfl B)).1
    have e1 : {ω : ℕ → Bool | Ns ω = 1 ∧ (fun j : ℕ => Xs (1 + j) ω) ∈ B} =
        {ω | (fun j : ℕ => Xs (1 + j) ω) ∈ B} ∩ {ω | ω 0 = ω 1} := by
      ext ω
      unfold Ns
      by_cases h : ω 0 = ω 1 <;> simp [h]
    have e2 : {ω : ℕ → Bool | Ns ω = 1} = {ω | ω 0 = ω 1} := by
      ext ω
      unfold Ns
      by_cases h : ω 0 = ω 1 <;> simp [h]
    rw [e1, e2, hk, PE]
  by_cases h2 : n = 2
  · subst h2
    have hk := (key _ (tail_meas 2 B hB) (tail_inv 2 (by norm_num) B)).2
    have e1 : {ω : ℕ → Bool | Ns ω = 2 ∧ (fun j : ℕ => Xs (2 + j) ω) ∈ B} =
        {ω | (fun j : ℕ => Xs (2 + j) ω) ∈ B} \ {ω | ω 0 = ω 1} := by
      ext ω
      unfold Ns
      by_cases h : ω 0 = ω 1 <;> simp [h]
    have e2 : {ω : ℕ → Bool | Ns ω = 2} = Set.univ \ {ω | ω 0 = ω 1} := by
      ext ω
      unfold Ns
      by_cases h : ω 0 = ω 1 <;> simp [h]
    rw [e1, e2, hk, PEc]
  · have e1 : {ω : ℕ → Bool | Ns ω = n ∧ (fun j : ℕ => Xs (n + j) ω) ∈ B} = ∅ := by
      ext ω
      unfold Ns
      by_cases h : ω 0 = ω 1 <;> simp [h, Ne.symm h1, Ne.symm h2]
    have e2 : {ω : ℕ → Bool | Ns ω = n} = ∅ := by
      ext ω
      unfold Ns
      by_cases h : ω 0 = ω 1 <;> simp [h, Ne.symm h1, Ne.symm h2]
    rw [e1, e2, measure_empty, zero_mul]

theorem mean_zero : ∫ ω, Xs 0 ω ∂Pm = 0 := by
  have h1 : ∫ ω, Xs 0 (flip0 ω) ∂Pm = ∫ ω, Xs 0 ω ∂Pm := by
    have h := integral_map (μ := Pm) (φ := flip0) measurable_flip.aemeasurable (f := Xs 0)
      (meas_X 0).aestronglyMeasurable
    rw [flip_pres] at h
    exact h.symm
  have h2 : ∀ ω, Xs 0 (flip0 ω) = - Xs 0 ω := by
    intro ω
    unfold Xs flip0 sgn
    cases h0 : ω 0 <;> simp
  simp_rw [h2, integral_neg] at h1
  linarith

/-- Indicator of the event that the first two signs agree. -/
def ind (ω : ℕ → Bool) : ℝ := if ω 0 = ω 1 then 1 else 0

theorem int_ind : ∫ ω, ind ω ∂Pm = 1 / 2 := by
  have e : ind = {ω : ℕ → Bool | ω 0 = ω 1}.indicator fun _ => (1 : ℝ) := by
    funext ω
    unfold ind
    by_cases h : ω 0 = ω 1 <;> simp [h]
  have h := integral_indicator_const (μ := Pm) (1 : ℝ) meas_E
  rw [← e] at h
  rw [h, measureReal_def, PE]
  simp

theorem meas_pair : Measurable fun ω : ℕ → Bool => (ω 0, ω 1) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)

theorem meas_ind : Measurable ind := by
  have h : Measurable ((fun p : Bool × Bool => if p.1 = p.2 then (1 : ℝ) else 0) ∘
      fun ω : ℕ → Bool => (ω 0, ω 1)) := Measurable.of_discrete.comp meas_pair
  exact h

theorem integrable_ind : Integrable ind Pm :=
  Integrable.of_bound meas_ind.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by
      show ‖ind ω‖ ≤ 1
      unfold ind
      split_ifs <;> simp)

theorem sq_eq (ω : ℕ → Bool) :
    ((∑ k ∈ Finset.range (Ns ω), Xs k ω) - (Ns ω : ℝ) * 0) ^ 2 = ind ω := by
  unfold Ns Xs sgn ind
  cases h0 : ω 0 <;> cases h1 : ω 1 <;> simp [Finset.sum_range_succ, h0, h1]

theorem N_eq (ω : ℕ → Bool) : (Ns ω : ℝ) = 2 - ind ω := by
  unfold Ns ind
  by_cases h : ω 0 = ω 1 <;> simp [h]
  norm_num

theorem X_sq (ω : ℕ → Bool) : (Xs 0 ω - 0) ^ 2 = 1 := by
  unfold Xs sgn
  cases h0 : ω 0 <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_480059.main := by
  intro H
  have hN : Measurable Ns := by
    have h : Measurable ((fun p : Bool × Bool => if p.1 = p.2 then 1 else 2) ∘
        fun ω : ℕ → Bool => (ω 0, ω 1)) := Measurable.of_discrete.comp meas_pair
    exact h
  have hNint : Integrable (fun ω => (Ns ω : ℝ)) Pm := by
    simp_rw [N_eq]
    exact (integrable_const 2).sub integrable_ind
  have hiid : ∀ k, Measure.map (Xs k) Pm = Measure.map (Xs 0) Pm := by
    intro k
    have e : ∀ i : ℕ, Measure.map (Xs i) Pm = coin.map sgn := by
      intro i
      have : Xs i = sgn ∘ fun ω : ℕ → Bool => ω i := rfl
      have hev : Pm.map (fun ω : ℕ → Bool => ω i) = coin :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ => coin) i
      rw [this]
      have hmm := Measure.map_map (μ := Pm) (g := sgn) (f := fun ω : ℕ → Bool => ω i)
        Measurable.of_discrete (measurable_pi_apply i)
      rw [← hmm, hev]
    rw [e k, e 0]
  have hL2 : MemLp (Xs 0) 2 Pm :=
    MemLp.of_bound (meas_X 0).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      unfold Xs sgn
      split_ifs <;> simp)
  have h := H (ℕ → Bool) Pm Xs Ns meas_X hN
    (iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ : ℕ => sgn)
      (fun _ => Measurable.of_discrete)) hiid hL2 hNint tail_indep
  dsimp only at h
  rw [mean_zero] at h
  simp_rw [sq_eq, X_sq, N_eq] at h
  rw [int_ind, integral_sub (integrable_const 2) integrable_ind, int_ind] at h
  simp at h
  norm_num at h
