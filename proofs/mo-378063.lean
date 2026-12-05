import OMAStatements.S_mo_378063

open Filter OMA.S_mo_378063
open scoped Topology

private def cutoff (t : ℝ) : ℝ := min 1 (max 0 t)
private def bump (t : ℝ) : ℝ := max 0 (1 - |t|)

private noncomputable def exampleFunction (p : ℝ × ℝ) : ℝ :=
  let t := p.2 - p.1 - 1
  (1 - cutoff t) * Real.cos (p.1 * p.2) +
    cutoff t * (Real.exp (-p.2) / (max 0 p.1 + 1)) + (max 0 p.1 + 2) * bump t

private lemma continuous_example : Continuous exampleFunction := by
  unfold exampleFunction cutoff bump
  fun_prop (disch := intro p; positivity)

private lemma example_left (s x : ℝ) (h : x ≤ s) :
    exampleFunction (s, x) = Real.cos (s * x) := by
  have hcut : cutoff (x - s - 1) = 0 := by
    simp [cutoff, max_eq_left (by linarith : x - s - 1 ≤ 0)]
  have hbump : bump (x - s - 1) = 0 := by
    rw [bump, abs_of_nonpos (by linarith)]
    exact max_eq_left (by linarith)
  simp [exampleFunction, hcut, hbump]

private lemma example_right (s x : ℝ) (hs : 0 ≤ s) (h : s + 2 ≤ x) :
    exampleFunction (s, x) = Real.exp (-x) / (s + 1) := by
  have ht : 1 ≤ x - s - 1 := by linarith
  have htn : 0 ≤ x - s - 1 := by linarith
  have hcut : cutoff (x - s - 1) = 1 := by
    rw [cutoff, max_eq_right htn, min_eq_left ht]
  have hbump : bump (x - s - 1) = 0 := by
    rw [bump, abs_of_nonneg htn]
    exact max_eq_left (by linarith)
  simp [exampleFunction, hcut, hbump, max_eq_right hs]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378063.main) := by
  intro h
  have hcos : LocalCosineEstimate exampleFunction := by
    intro ε ω hε hω
    refine ⟨0, ⌈ω⌉₊, le_rfl, ?_⟩
    intro n hn x hx hxω
    have hcast : (⌈ω⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [example_left _ _ (hxω.trans ((Nat.le_ceil ω).trans hcast))]
    simp
  have htail : ExponentialTail exampleFunction := by
    intro n
    have heq : (fun _ : ℝ => (1 : ℝ)) =ᶠ[atTop]
        fun x : ℝ => exampleFunction (n, x) / (Real.exp (-x) / (n + 1)) := by
      filter_upwards [eventually_ge_atTop ((n : ℝ) + 2)] with x hx
      rw [example_right _ _ (by positivity) hx, div_self (by positivity)]
    exact tendsto_const_nhds.congr' heq
  obtain ⟨C, hC⟩ := h exampleFunction continuous_example hcos htail
  let n := ⌈C⌉₊
  have hn : C ≤ (n : ℝ) := Nat.le_ceil _
  have hk := hC n ((n : ℝ) + 1) (by positivity)
  have he : exampleFunction ((n : ℝ), (n : ℝ) + 1) =
      Real.cos ((n : ℝ) * ((n : ℝ) + 1)) + ((n : ℝ) + 2) := by
    simp [exampleFunction, cutoff, bump]
  rw [he] at hk
  have hl := le_abs_self (Real.cos ((n : ℝ) * ((n : ℝ) + 1)) + ((n : ℝ) + 2))
  linarith [Real.neg_one_le_cos ((n : ℝ) * ((n : ℝ) + 1))]
