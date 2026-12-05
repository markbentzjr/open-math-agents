import OMAStatements.S_mo_478357

open OMA.S_mo_478357 MeasureTheory ProbabilityTheory
open scoped BigOperators

private abbrev D := Fin 1024
private abbrev W := D → D
private noncomputable def law : Measure D := uniformOn Set.univ
private noncomputable def joint : Measure W := Measure.pi fun _ : D => law
private instance : IsProbabilityMeasure law := by unfold law; infer_instance
private instance : IsProbabilityMeasure joint := by unfold joint; infer_instance

private def hits (x : W) := Finset.univ.filter fun j => x j = 0
private def score (x : W) : ℝ := 1 + (hits x).card
private noncomputable def hit : D → ℝ := ({0} : Set D).indicator (fun _ => 1)

private theorem bounded : boundedChange score 1 := by
  intro x y j h
  have lim (u v : W) (e : ∀ i, i ≠ j → u i = v i) : (hits u).card ≤ (hits v).card + 1 := by
    calc
      _ ≤ (insert j (hits v)).card := Finset.card_le_card (by
        intro i hi
        by_cases hij : i = j
        · simp [hij]
        · exact Finset.mem_insert_of_mem (by simpa [hits, ← e i hij] using hi))
      _ ≤ _ := Finset.card_insert_le _ _
  have h1 := lim x y h
  have h2 := lim y x (fun i hi => (h i hi).symm)
  have u : ((hits x).card : ℝ) ≤ (hits y).card + 1 := by exact_mod_cast h1
  have v : ((hits y).card : ℝ) ≤ (hits x).card + 1 := by exact_mod_cast h2
  rw [abs_le]
  dsimp [score]
  constructor <;> push_cast <;> linarith

private theorem cert : certifiable score 1 := by
  intro x s hs hle
  let k := min (hits x).card ⌊s⌋₊
  obtain ⟨J,hJ,hcard⟩ := Finset.exists_subset_card_eq (s := hits x) (show k ≤ _ from min_le_left _ _)
  have hf := Nat.floor_le hs
  have hg := Nat.lt_floor_add_one s
  refine ⟨J, ?_, ?_⟩
  · rw [hcard,one_mul]
    exact le_trans (by exact_mod_cast (min_le_right (hits x).card ⌊s⌋₊)) hf
  · intro y hy
    have hsub : J ⊆ hits y := by
      intro i hi
      simpa [hits,hy i hi] using hJ hi
    have hcount := Finset.card_le_card hsub
    rw [hcard] at hcount
    have hlo : s ≤ 1 + (k : ℝ) := by
      dsimp [k]
      rw [Nat.cast_min, add_min, le_min_iff]
      exact ⟨hle,by linarith⟩
    exact hlo.trans (by dsimp [score]; exact_mod_cast Nat.add_le_add_left hcount 1)

set_option maxRecDepth 8192 in
private theorem score_sum (x : W) : score x = 1 + ∑ i, hit (x i) := by
  calc
    _ = 1 + ∑ _i ∈ hits x, (1:ℝ) := by simp only [score,Finset.sum_const,nsmul_eq_mul,mul_one]
    _ = _ := by
      rw [hits, Finset.sum_filter]
      simp only [hit,Set.indicator_apply,Set.mem_singleton_iff]

private theorem mass : law.real ({0} : Set D) = 1/1024 := by
  simp [law,Measure.real,uniformOn_univ,D]

private theorem mean : ∫ x, score x ∂joint = 2 := by
  have unitInt : Integrable hit law := (integrable_const (1:ℝ)).indicator (measurableSet_singleton _)
  have hi (i : D) : Integrable (fun x : W => hit (x i)) joint := integrable_comp_eval unitInt
  have h1 : ∫ x, hit x ∂law = 1/1024 := by
    rw [hit, integral_indicator (measurableSet_singleton _), setIntegral_const]
    simpa using mass
  simp_rw [score_sum]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i)]
  have hh (i : D) : ∫ x : W, hit (x i) ∂joint = 1/1024 :=
    (integral_comp_eval unitInt.aestronglyMeasurable).trans h1
  norm_num [hh,D]

private theorem atom : joint.real {fun _ : D => (0:D)} = (1/1024 : ℝ)^1024 := by
  simp [joint,Measure.real,Measure.pi_singleton,law,uniformOn_univ,D]

private theorem tailImpossible (lower : (1/1024:ℝ)^1024 ≤ 4 / Real.exp 16384) : False := by
  have he : (2:ℝ)^16384 ≤ Real.exp 16384 := by
    rw [show (16384:ℝ) = (16384:ℕ)*1 by norm_num, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num only [one_add_one_eq_two] at *
    exact_mod_cast (show (2:ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1:ℝ)])
  have strict : 4 * (1024:ℝ)^1024 < 2^16384 := by
    rw [show (1024:ℝ) = 2^10 by norm_num, ← pow_mul, show (4:ℝ) = 2^2 by norm_num, ← pow_add]
    apply pow_lt_pow_right₀ (by norm_num)
    norm_num
  rw [div_pow,one_pow] at lower
  have hcross := (div_le_div_iff₀ (by positivity) (Real.exp_pos _)).1 lower
  rw [one_mul] at hcross
  exact (not_lt_of_ge hcross) (strict.trans_le he)

set_option maxRecDepth 8192 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478357.main) := by
  intro h
  have hs0 (x : W) : 0 < score x := by dsimp [score]; positivity
  have hm : Measurable score := Measurable.of_discrete
  have hi : Integrable score joint := Integrable.of_finite
  have bad := h 1024 (fun _ => D) (fun _ => law) score hm hi
    (fun x => (hs0 x).le) ⟨fun _ => 0, (hs0 _).ne'⟩ 1 1 (by norm_num) (by norm_num)
    bounded cert 512 (by norm_num)
  change joint.real _ ≤ _ at bad
  change joint.real {x | (512:ℝ) + 60*1*Real.sqrt (1*(∫ w, score w ∂joint)) <
    |score x - (∫ w, score w ∂joint)|} ≤ 4*Real.exp (-(512^2)/(8*1^2*1*(∫ w, score w ∂joint))) at bad
  rw [mean] at bad
  norm_num only [mul_one,one_mul,one_pow] at bad
  have sub : {fun _ : D => (0:D)} ⊆ {x | (512:ℝ) + 60*Real.sqrt 2 < |score x - 2|} := by
    rintro x (rfl : x = _)
    have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
    norm_num [score,hits,D]
    linarith
  have lower := (measureReal_mono (μ := joint) sub).trans bad
  rw [atom] at lower
  rw [Real.exp_neg, ← div_eq_mul_inv] at lower
  exact tailImpossible lower
