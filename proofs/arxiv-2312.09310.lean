import OMAStatements.S_arxiv_2312_09310

open OMA.S_arxiv_2312_09310 Filter
open scoped Topology ContDiff

namespace NeuralExample

private noncomputable def mu (x w : ℝ) := Real.smoothTransition (w*x-1)
private noncomputable def H (_ x p : ℝ) := x*p + (x^2-p^2)/2

private lemma network (l : ℝ →L[ℝ] ℝ) : Neuron (fun x w => l (mu x w)) := by
  have hn : Neuron (fun x w : ℝ => w*x) := Neuron.weight (ContinuousLinearMap.id ℝ ℝ)
    (Neuron.input (ContinuousLinearMap.id ℝ ℝ))
  have ha := Neuron.activation Real.smoothTransition Real.smoothTransition.contDiff
    (Neuron.add hn (Neuron.const (-1)))
  convert Neuron.scale (l 1) ha using 1
  funext x w
  rw [show mu x w = (mu x w) • (1:ℝ) by simp, map_smul]
  simp [mu, sub_eq_add_neg, mul_comm]

private lemma flat {x w : ℝ} (h : w*x<1) :
    mu x w = 0 ∧ fderiv ℝ (fun y => mu y w) x = 0 ∧ fderiv ℝ (mu x) w = 0 := by
  have hx : (fun y => mu y w) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually_lt
      (continuousAt_const (y := (1:ℝ))) h] with y hy
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)
  have hw : (mu x) =ᶠ[𝓝 w] fun _ => (0:ℝ) := by
    filter_upwards [(continuous_id.mul continuous_const).continuousAt.eventually_lt
      (continuousAt_const (y := (1:ℝ))) h] with y hy
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)
  exact ⟨hx.eq_of_nhds, by rw [hx.fderiv_eq]; simp, by rw [hw.fderiv_eq]; simp⟩

private lemma runExp (c w : ℝ) (hc : 0 ≤ c) (hw : w < 0) :
    Run H mu 1 (fun t => c * Real.exp t) (fun _ => w) := by
  intro t ht
  let s := c * Real.exp t
  have hs : 0 ≤ s := mul_nonneg hc (Real.exp_pos t).le
  obtain ⟨hp,hx,hθ⟩ := flat (show w*s < 1 by nlinarith [mul_nonpos_of_nonpos_of_nonneg hw.le hs])
  have h1 : gradient (H t s) 0 = s := by
    rw [gradient_eq_deriv']
    have hd := ((hasDerivAt_id (0:ℝ)).const_mul s).add
      (((hasDerivAt_const (0:ℝ) (s^2)).sub ((hasDerivAt_id (0:ℝ)).pow 2)).div_const 2)
    change deriv (fun p : ℝ => s*p+(s^2-p^2)/2) 0 = s
    simpa [Pi.add_def] using hd.deriv
  change HasDerivAt _ (gradient (H t s) (mu s w)) t ∧ _
  rw [hp, h1]
  refine ⟨(Real.hasDerivAt_exp t).const_mul c, 0, by simpa using hasDerivAt_const t w, ?_⟩
  intro φ
  dsimp only
  change _ ≤ _
  simp only [show c * Real.exp t = s from rfl, hp, hx, hθ, ContinuousLinearMap.zero_apply,
    zero_add, Real.norm_eq_abs, sq_abs, ne_eq, one_mul]
  nlinarith [sq_nonneg φ]

theorem refute : ¬ (type_of% @OMA.S_arxiv_2312_09310.main) := by
  intro h
  have hmin (t x p : ℝ) : IsLeast (Set.range fun u : ℝ =>
      inner ℝ p (x+u) + (x^2+u^2)/2) (H t x p) := by
    constructor
    · exact ⟨-p, by simp [Real.inner_apply, H]; ring⟩
    · rintro y ⟨u,rfl⟩
      simp only [Real.inner_apply, H]
      nlinarith [sq_nonneg (u+p)]
  have heq : Run H mu 1 (fun _ => 0) (fun _ => -1) := by
    simpa using runExp 0 (-1) le_rfl (by norm_num)
  obtain ⟨b,hb,hs⟩ := h ℝ ℝ ℝ (fun _ x u => x+u) (fun _ x u => (x^2+u^2)/2)
    H mu 1 (by norm_num) hmin (by intro t; unfold H; fun_prop) network 0 (-1) heq 1 zero_lt_one
  have hc : 0 < b/2 := by positivity
  have hl := hs (fun t => b/2 * Real.exp t) (fun _ => -1)
    (runExp (b/2) (-1) hc.le (by norm_num)) (by simp [Real.norm_eq_abs, abs_of_pos hb]; linarith) rfl
  have hg := (Real.tendsto_exp_atTop.const_mul_atTop hc).eventually_ge_atTop 1
  obtain ⟨t,ht,ht'⟩ := (hg.and (eventually_ge_atTop (0:ℝ))).exists
  exact (not_lt_of_ge ht) (by simpa [Real.norm_eq_abs, abs_of_pos hb] using hl t ht')

end NeuralExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_09310.main) := NeuralExample.refute
