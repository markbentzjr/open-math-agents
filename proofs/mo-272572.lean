import OMAStatements.S_mo_272572

namespace ProductIntegral
open MeasureTheory Set Filter
open scoped ComplexConjugate Topology
open OMA.S_mo_272572

variable {n : ℕ}
noncomputable def g (y β : Fin n → ℝ) (a t : ℝ) : ℂ :=
  ∏ j, ((t : ℂ) - y j + Complex.I * (Real.cos (a-β j) : ℂ))
noncomputable def h (y β : Fin n → ℝ) (a : ℝ) : ℂ := ∫ t in Icc 0 1, g y β a t
noncomputable def F (y β : Fin n → ℝ) : ℂ := ∫ a in Icc 0 (2*Real.pi), h y β a

lemma cont_h : Continuous (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ => h z.1.1 z.1.2 z.2) := by
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry g
  fun_prop

lemma cont_F : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => F z.1 z.2) := by
  exact continuous_parametric_integral_of_continuous cont_h isCompact_Icc

lemma box_factor (b : ℝ) (f : Fin n → ℝ → ℂ) :
    (∫ x in Icc (0 : Fin n → ℝ) (fun _ => b), ∏ i, f i (x i)) =
    ∏ i, ∫ t in Icc 0 b, f i t := by
  rw [← pi_univ_Icc, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod _

lemma rewrite_A (n : ℕ) : A n =
    ∫ β in Icc (0 : Fin n → ℝ) (fun _ => 2*Real.pi),
      ∫ y in Icc (0 : Fin n → ℝ) 1, F y β ^ n := by
  unfold A
  apply setIntegral_congr_fun measurableSet_Icc
  intro β _
  let B := Icc (0 : Fin n → ℝ) (fun _ => 2*Real.pi)
  let Y := Icc (0 : Fin n → ℝ) 1
  change (∫ α in B, ∫ y in Y, ∫ x in Icc (0 : Fin n → ℝ) (fun _ => 1),
    ∏ i, g y β (α i) (x i)) = _
  simp_rw [box_factor]
  change (∫ α in B, ∫ y in Y, ∏ i, h y β (α i)) = _
  have hcont : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∏ i, h z.2 β (z.1 i)) := by
    apply continuous_finsetProd
    intro i _
    exact cont_h.comp (show Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((z.2,β),z.1 i)) by fun_prop)
  have hint : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∏ i, h z.2 β (z.1 i))
      ((volume.restrict B).prod (volume.restrict Y)) := by
    rw [Measure.prod_restrict]
    exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_integral_swap hint]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  exact (box_factor (2*Real.pi) (fun _ : Fin n => h y β)).trans (by simp [F])

lemma g_conj (y β : Fin n → ℝ) (a t : ℝ) : conj (g y β a t) = g y β (a+Real.pi) t := by
  unfold g
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [show a + Real.pi - β i = (a-β i) + Real.pi by ring, Real.cos_add_pi]
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma F_real (y β : Fin n → ℝ) : ((F y β).re : ℂ) = F y β := by
  apply Complex.conj_eq_iff_re.mp
  have hc (a : ℝ) : conj (h y β a) = h y β (a+Real.pi) := by
    simp only [h, ← integral_conj, g_conj]
  have hp : Function.Periodic (h y β) (2*Real.pi) := by
    intro a
    unfold h g
    congr 1
    funext t
    apply Finset.prod_congr rfl
    intro i _
    rw [show a + 2*Real.pi - β i = (a-β i) + 2*Real.pi by ring, Real.cos_add_two_pi]
  rw [F, ← integral_conj]
  simp only [hc]
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi),
    ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi),
    intervalIntegral.integral_comp_add_right]
  simpa [add_comm, add_left_comm, add_assoc] using hp.intervalIntegral_add_eq Real.pi 0

lemma pos_integral {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {s : Set X} {x : X}
    {f : X → ℝ} (hc : Continuous f) (hs : IsCompact s) (hx : s ∈ 𝓝 x)
    (hn : ∀ y, 0 ≤ f y) (hpos : 0 < f x) : 0 < ∫ y in s, f y ∂μ := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn)
    (hc.continuousOn.integrableOn_compact hs)).mpr
  apply Measure.measure_pos_of_mem_nhds μ
  exact inter_mem ((isOpen_ne_fun hc continuous_const).mem_nhds hpos.ne') hx

noncomputable def angles (k : ℕ) : Fin (k+k) → ℝ :=
  Fin.addCases (fun _ => Real.pi/2) (fun _ => Real.pi/2 + Real.pi)

lemma paired (k : ℕ) (a t : ℝ) :
    g (fun _ => 1/2) (angles k) a t =
    (((t-1/2)^2 + (Real.cos (a-Real.pi/2))^2)^k : ℝ) := by
  rw [g, Fin.prod_univ_add]
  simp only [angles, Fin.addCases_left, Fin.addCases_right, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [show a - (Real.pi/2 + Real.pi) = (a - Real.pi/2) - Real.pi by ring, Real.cos_sub_pi,
    ← mul_pow, Complex.ofReal_pow]
  congr 1
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
  linear_combination -(Real.cos (a-Real.pi/2) : ℂ)^2 * Complex.I_sq

lemma F_pos (k : ℕ) : 0 < (F (fun _ => 1/2) (angles k)).re := by
  let f (a t : ℝ) := ((t-1/2)^2 + (Real.cos (a-Real.pi/2))^2)^k
  have hc : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hin (a : ℝ) : 0 < ∫ t in Icc 0 1, f a t := by
    apply pos_integral (x := (1/4 : ℝ)) (by dsimp [f]; fun_prop) isCompact_Icc
      (Icc_mem_nhds (by norm_num) (by norm_num))
    · intro t
      dsimp [f]
      positivity
    · dsimp [f]
      apply pow_pos
      have := sq_nonneg (Real.cos (a-Real.pi/2))
      norm_num
      linarith
  have hout : 0 < ∫ a in Icc 0 (2*Real.pi), ∫ t in Icc 0 1, f a t := by
    apply pos_integral (x := Real.pi) (continuous_parametric_integral_of_continuous hc isCompact_Icc)
      isCompact_Icc (Icc_mem_nhds Real.pi_pos (by linarith [Real.pi_pos]))
      (fun a => (hin a).le) (hin _)
  simpa only [F,h,paired,integral_complex_ofReal,Complex.ofReal_re] using! hout

end ProductIntegral

open ProductIntegral OMA.S_mo_272572 MeasureTheory Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_272572.main := by
  intro n he hn
  obtain ⟨k,rfl⟩ := he
  let n := k+k
  let Y := Icc (0 : Fin n → ℝ) 1
  let B := Icc (0 : Fin n → ℝ) (fun _ => 2*Real.pi)
  let f (y β : Fin n → ℝ) := (F y β).re ^ n
  have hnn (y β : Fin n → ℝ) : 0 ≤ f y β := (Even.add_self k).pow_nonneg _
  have hc : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => f z.2 z.1) :=
    (Complex.continuous_re.comp (cont_F.comp continuous_swap)).pow _
  let K (β : Fin n → ℝ) := ∫ y in Y, f y β
  have hK : Continuous K := continuous_parametric_integral_of_continuous hc isCompact_Icc
  have eqA : A n = ((∫ β in B, K β : ℝ) : ℂ) := by
    rw [rewrite_A]
    have hh (y β : Fin n → ℝ) : F y β ^ n = (f y β : ℂ) := by
      simp only [f, Complex.ofReal_pow, F_real]
    simp only [hh, integral_complex_ofReal, K, B, Y]
  have hpos : 0 < K (angles k) := by
    apply pos_integral (x := fun _ => 1/2)
      (hc.comp (show Continuous (fun y : Fin n → ℝ => (angles k, y)) by fun_prop))
      isCompact_Icc
      (pi_Icc_mem_nhds (fun _ => by norm_num) (fun _ => by norm_num))
      (fun y => hnn y _)
    exact pow_pos (F_pos k) _
  have hb : B ∈ 𝓝 (angles k) := by
    apply pi_Icc_mem_nhds
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [angles, Fin.addCases_left, Fin.addCases_right, Pi.zero_apply] <;> linarith [Real.pi_pos]
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [angles, Fin.addCases_left, Fin.addCases_right] <;> linarith [Real.pi_pos]
  have htot := pos_integral (μ := volume) hK isCompact_Icc hb
    (fun β => integral_nonneg (fun y => hnn y β)) hpos
  rw [show A (k+k) = A n from rfl, eqA]
  exact ⟨rfl,htot⟩
