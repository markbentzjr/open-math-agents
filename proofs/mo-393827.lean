import OMAStatements.S_mo_393827
import Mathlib

namespace MO393827

lemma exists_sep {α E : Type} [Fintype α] [DecidableEq α] [MetricSpace E] (e : α → E)
    (he : Function.Injective e) : ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → r ≤ dist (e i) (e j) := by
  let g : Option (α × α) → ℝ := fun o =>
    match o with
    | none => 1
    | some p => if p.1 = p.2 then 1 else dist (e p.1) (e p.2)
  obtain ⟨o, ho⟩ := Finite.exists_min g
  refine ⟨g o, ?_, ?_⟩
  · rcases o with _ | ⟨a, b⟩
    · simp [g]
    · simp only [g]
      split_ifs with hab
      · exact one_pos
      · exact dist_pos.2 (fun h => hab (he h))
  · intro i j hij
    have := ho (some (i, j))
    simpa [g, hij] using this

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma term_smooth (b : ContDiffBump (0 : E)) (c : E) (v : F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E => b (x - c) • v) :=
  (b.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const

lemma term_cs [FiniteDimensional ℝ E] (b : ContDiffBump (0 : E)) (c : E) (v : F) :
    HasCompactSupport (fun x : E => b (x - c) • v) := by
  apply HasCompactSupport.smul_right
  exact (b.hasCompactSupport).comp_homeomorph (Homeomorph.subRight c)

lemma general [FiniteDimensional ℝ E] {I : ℕ} (k : ℕ) (e : Fin I → E) (y : Fin I → F) (he : Function.Injective e) :
    ∃ f : E → F, ContDiff ℝ k f ∧ (∃ K, LipschitzWith K (iteratedFDeriv ℝ k f)) ∧
      ∀ i, f (e i) = y i := by
  obtain ⟨r, hr, hsep⟩ := exists_sep e he
  let b : ContDiffBump (0 : E) := ⟨r / 2, r, by linarith, by linarith⟩
  have hb2 : b.rOut = r := rfl
  let f : E → F := fun x => ∑ i, b (x - e i) • y i
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := ContDiff.sum (fun i _ => term_smooth b (e i) (y i))
  have hcs : HasCompactSupport f := by
    have : f = ∑ i, (fun x : E => b (x - e i) • y i) := by
      funext x; simp [f, Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ (fun g => HasCompactSupport g)
      (fun g1 g2 h1 h2 => h1.add h2) HasCompactSupport.zero (fun i _ => term_cs b (e i) (y i))
  refine ⟨f, hf.of_le (by exact_mod_cast le_top), ?_, ?_⟩
  · apply ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1) (hcs.iteratedFDeriv k)
    · exact hf.iteratedFDeriv_right (by exact_mod_cast le_top)
    · simp
  · intro i
    show ∑ j, b (e i - e j) • y j = y i
    rw [Finset.sum_eq_single i]
    · have h1 : b (e i - e i) = 1 := by
        apply b.one_of_mem_closedBall
        simp only [sub_self, Metric.mem_closedBall, dist_self]
        exact b.rIn_pos.le
      rw [h1, one_smul]
    · intro j _ hji
      have : b (e i - e j) = 0 := by
        apply b.zero_of_le_dist
        rw [dist_zero_right, hb2, ← dist_eq_norm]
        exact hsep i j (Ne.symm hji)
      rw [this, zero_smul]
    · simp

end MO393827

theorem OMA.solution : type_of% @OMA.S_mo_393827.main := by
  intro k _ n m I _ e y he
  exact MO393827.general k e y he
