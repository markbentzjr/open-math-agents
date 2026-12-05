import OMAStatements.S_mo_338389

namespace OMA.P_mo_338389

open OMA.S_mo_338389

open MeasureTheory

theorem main :
    ∀ (X Y : Type*) [Nonempty X] [Nonempty Y] [TopologicalSpace X] [MeasurableSpace X]
      (μ : Measure X) [NullSingletonClass μ] [μ.IsOpenPosMeasure],
      (∀ K : Y → X → ℂ, ∃ L ≠ K, ∀ g, transform μ K g = transform μ L g) ∧
      ∀ K L : Y → X → ℂ, (∀ y, Integrable (K y) μ) → (∀ y, Integrable (L y) μ) →
        (∀ s : Set X, MeasurableSet s → μ s < ⊤ →
          transform μ K (s.indicator fun _ => 1) = transform μ L (s.indicator fun _ => 1)) →
        (∀ y, K y =ᵐ[μ] L y) ∧ ((∀ y, Continuous (K y)) → (∀ y, Continuous (L y)) → K = L) := by
  classical
  intro X Y _ _ _ _ μ _ _
  constructor
  · intro K
    let a : X := Classical.arbitrary X
    let b : Y := Classical.arbitrary Y
    let L (y : Y) (x : X) := if x = a then K y x + 1 else K y x
    refine ⟨L, ?_, ?_⟩
    · intro h
      have he := congrFun (congrFun h b) a
      simp [L] at he
    · intro g
      funext y
      apply integral_congr_ae
      filter_upwards [μ.ae_ne a] with x hx
      simp [L, hx]
  · intro K L hK hL htest
    have he (y : Y) : K y =ᵐ[μ] L y := by
      apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hK y) (hL y)
      intro s hs hm
      have h := congrFun (htest s hs hm) y
      simpa only [transform, ← Set.indicator_mul_right, mul_one, integral_indicator hs] using h
    exact ⟨he, fun hKC hLC => funext fun y => Measure.eq_of_ae_eq (he y) (hKC y) (hLC y)⟩

end OMA.P_mo_338389

theorem OMA.solution : type_of% @OMA.S_mo_338389.main := OMA.P_mo_338389.main
