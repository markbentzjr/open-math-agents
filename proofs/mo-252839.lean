import OMAStatements.S_mo_252839

namespace DoublingDigits

open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology

abbrev Digit := Fin 4
abbrev Word (n : ℕ) := Fin n → Digit
abbrev Stream := ℕ → Digit

private noncomputable def amplitude (d : Digit) : ℝ≥0 :=
  if d.val = 0 ∨ d.val = 3 then 1 / 10 else 7 / 10

private theorem amplitude_bounds (d : Digit) : 1 / 10 ≤ amplitude d ∧ amplitude d ≤ 7 / 10 := by
  fin_cases d <;> norm_num [amplitude, ← NNReal.coe_le_coe]

private theorem amplitude_sum : (∑ d : Digit, amplitude d) = 8 / 5 := by
  apply NNReal.coe_injective
  push_cast
  norm_num [Fin.sum_univ_succ, amplitude]

private theorem mass_sum : (∑ d : Digit, (amplitude d : ℝ≥0∞)^2) = 1 := by
  have h : (∑ d : Digit, (amplitude d : ℝ≥0)^2) = 1 := by
    apply NNReal.coe_injective
    push_cast
    norm_num [Fin.sum_univ_succ, amplitude]
  exact_mod_cast h

private noncomputable def digitMeasure : Measure Digit :=
  (PMF.ofFintype (fun d => (amplitude d : ℝ≥0∞)^2) mass_sum).toMeasure

private instance : IsProbabilityMeasure digitMeasure := by
  unfold digitMeasure
  infer_instance

private theorem digitMeasure_singleton (d : Digit) :
    digitMeasure {d} = (amplitude d : ℝ≥0∞)^2 := by
  exact PMF.toMeasure_apply_singleton _ d (measurableSet_singleton d)

private noncomputable def digitProduct : Measure Stream :=
  Measure.infinitePi (fun _ : ℕ => digitMeasure)

private instance : IsProbabilityMeasure digitProduct := by
  unfold digitProduct
  infer_instance

private def wordIndex : (n : ℕ) → Word n ≃ Fin (4^n)
  | 0 => (Equiv.ofUnique (Word 0) (Fin 1)).trans (finCongr (pow_zero 4).symm)
  | n + 1 =>
    (Fin.snocEquiv (fun _ => Digit)).symm.trans
      ((Equiv.prodComm _ _).trans
        (((wordIndex n).prodCongr (Equiv.refl _)).trans
          (finProdFinEquiv.trans (finCongr (pow_succ 4 n).symm))))

private theorem wordIndex_step (n : ℕ) (w : Word (n + 1)) :
    (wordIndex (n + 1) w).val =
      4 * (wordIndex n (fun i => w i.castSucc)).val + (w (Fin.last n)).val := by
  simp [wordIndex, Fin.snocEquiv, add_comm]
  rfl

private def initialWord (a : Stream) (n : ℕ) : Word n :=
  fun i => a i.val

private theorem prefix_sum (a : Stream) (n : ℕ) :
    (∑ i ∈ Finset.range n, Real.ofDigitsTerm a i) =
      ((wordIndex n (initialWord a n)).val : ℝ) / 4^n := by
  induction n with
  | zero =>
    have hz := (wordIndex 0 (initialWord a 0)).isLt
    norm_num at hz
    norm_num [show (wordIndex 0 (initialWord a 0)).val = 0 by omega]
  | succ n ih =>
    have hprefix : (fun i : Fin n => initialWord a (n + 1) i.castSucc) = initialWord a n := rfl
    rw [Finset.sum_range_succ, ih, wordIndex_step, hprefix]
    simp only [initialWord, Fin.val_last, Real.ofDigitsTerm, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    field_simp

private noncomputable def cell (n : ℕ) (k : ℤ) : Set ℝ :=
  Icc ((k : ℝ) / 4^n) (((k : ℝ) + 1) / 4^n)

private theorem ofDigits_mem_cell (a : Stream) (n : ℕ) :
    Real.ofDigits a ∈ cell n ((wordIndex n (initialWord a n)).val : ℤ) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits a n, prefix_sum]
  simp only [cell, Nat.cast_ofNat, Int.cast_natCast, Set.mem_Icc]
  have hlo := Real.ofDigits_nonneg (fun i => a (i + n))
  have hhi := Real.ofDigits_le_one (fun i => a (i + n))
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [add_div]
    apply add_le_add le_rfl
    simpa only [one_div] using mul_le_of_le_one_right (by positivity) hhi

private noncomputable def wordAmplitude {n : ℕ} (w : Word n) : ℝ≥0 := ∏ i, amplitude (w i)

private theorem wordAmplitude_sum (n : ℕ) :
    (∑ w : Word n, wordAmplitude w) = (8 / 5)^n := by
  simp only [wordAmplitude]
  rw [← Fintype.prod_sum]
  simp [amplitude_sum, div_pow]

private theorem wordAmplitude_pos {n : ℕ} (w : Word n) : 0 < wordAmplitude w := by
  refine Finset.prod_pos fun i _ => ?_
  exact lt_of_lt_of_le (by norm_num) (amplitude_bounds (w i)).1

private theorem wordAmplitude_le {n : ℕ} (w : Word n) : wordAmplitude w ≤ (7 / 10)^n := by
  calc
    _ ≤ ∏ _ : Fin n, (7 / 10 : ℝ≥0) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => (amplitude_bounds (w i)).2)
    _ = _ := by simp [div_pow]

private def cylinder {n : ℕ} (w : Word n) : Set Stream :=
  {a | initialWord a n = w}

private theorem digitProduct_cylinder {n : ℕ} (w : Word n) :
    digitProduct (cylinder w) = (wordAmplitude w : ℝ≥0∞)^2 := by
  let t (i : ℕ) : Set Digit := if hi : i < n then {w ⟨i, hi⟩} else ∅
  have ht {i : ℕ} (hi : i ∈ Finset.range n) : t i = {w ⟨i, Finset.mem_range.mp hi⟩} :=
    dif_pos _
  have hC : cylinder w = (↑(Finset.range n) : Set ℕ).pi t := by
    ext a
    constructor
    · intro ha i hi
      have h := congrFun (show initialWord a n = w from ha) ⟨i, Finset.mem_range.mp hi⟩
      simpa only [ht hi, Set.mem_singleton_iff, initialWord] using h
    · intro ha
      change initialWord a n = w
      funext i
      have hi : i.val ∈ Finset.range n := Finset.mem_range.mpr i.isLt
      simpa only [ht hi, Set.mem_singleton_iff, initialWord] using ha i.val hi
  rw [hC, digitProduct, Measure.infinitePi_pi (μ := fun _ : ℕ => digitMeasure)
    (s := Finset.range n) (t := t) (fun _ hi => ht hi ▸ measurableSet_singleton _)]
  rw [wordAmplitude, ENNReal.ofNNReal_finsetProd, ← Finset.prod_pow]
  refine Finset.prod_bij (fun i hi => (⟨i, Finset.mem_range.mp hi⟩ : Fin n)) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ _ _ h => congrArg Fin.val h
  · intro j _
    exact ⟨j, Finset.mem_range.mpr j.isLt, rfl⟩
  · intro i hi
    rw [ht hi, digitMeasure_singleton]

-- Push the weighted digit product to the unit interval.
private noncomputable def unitMeasure : Measure ℝ :=
  digitProduct.map (Real.ofDigits (b := 4))

private instance : IsProbabilityMeasure unitMeasure :=
  Measure.isProbabilityMeasure_map Real.continuous_ofDigits.aemeasurable

private theorem prefix_fiber_le (n : ℕ) (k : ℤ) :
    digitProduct {a | ((wordIndex n (initialWord a n)).val : ℤ) = k} ≤
      (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2)^n := by
  let S : Set Stream := {a | ((wordIndex n (initialWord a n)).val : ℤ) = k}
  rcases Set.eq_empty_or_nonempty S with hempty | ⟨a, ha⟩
  · change digitProduct S ≤ _
    rw [hempty, measure_empty]
    exact bot_le
  · have hS : S = cylinder (initialWord a n) := by
      ext b
      change (((wordIndex n (initialWord b n)).val : ℤ) = k) ↔ initialWord b n = initialWord a n
      change ((wordIndex n (initialWord a n)).val : ℤ) = k at ha
      rw [← ha]
      exact ⟨fun h => (wordIndex n).injective (Fin.ext (Int.ofNat.inj h)),
        fun h => congrArg (fun w => ((wordIndex n w).val : ℤ)) h⟩
    change digitProduct S ≤ _
    rw [hS, digitProduct_cylinder]
    calc
      _ ≤ ((↑((7 / 10 : ℝ≥0)^n) : ℝ≥0∞))^2 := by
        gcongr
        exact wordAmplitude_le _
      _ = _ := by rw [ENNReal.coe_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]

private theorem index_bounds {x : ℝ} {n : ℕ} {k : ℤ} (hx : x ∈ cell n k) :
    k ≤ ⌊(4 : ℝ)^n * x⌋ ∧ ⌊(4 : ℝ)^n * x⌋ ≤ k + 1 := by
  have hp : (0 : ℝ) < 4^n := by positivity
  constructor
  · apply Int.le_floor.mpr
    have hh := (div_le_iff₀ hp).mp hx.1
    simpa [mul_comm x] using hh
  · have h : x * 4^n ≤ ((k + 1 : ℤ) : ℝ) := by
      simpa using (le_div_iff₀ hp).mp hx.2
    simpa [mul_comm x] using Int.floor_mono h

private instance : NullSingletonClass unitMeasure := by
  constructor
  intro x
  have hle (n : ℕ) : unitMeasure {x} ≤ 2 * (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2)^n := by
    let k : ℤ := ⌊(4 : ℝ)^n * x⌋
    let S (j : ℤ) : Set Stream := {a | ((wordIndex n (initialWord a n)).val : ℤ) = j}
    have hpre : (Real.ofDigits (b := 4)) ⁻¹' {x} ⊆ S k ∪ S (k - 1) := by
      intro a ha
      have hx : Real.ofDigits a = x := ha
      have hmem := ofDigits_mem_cell a n
      rw [hx] at hmem
      obtain ⟨hl, hr⟩ := index_bounds hmem
      change ((wordIndex n (initialWord a n)).val : ℤ) ≤ k at hl
      change k ≤ (wordIndex n (initialWord a n)).val + 1 at hr
      have hh : ((wordIndex n (initialWord a n)).val : ℤ) = k ∨
          ((wordIndex n (initialWord a n)).val : ℤ) = k - 1 := by omega
      exact hh
    rw [unitMeasure, Measure.map_apply Real.continuous_ofDigits.measurable (measurableSet_singleton x)]
    apply (measure_mono hpre).trans
    apply (measure_union_le _ _).trans
    rw [two_mul]
    exact add_le_add (prefix_fiber_le n k) (prefix_fiber_le n (k - 1))
  have hlt : (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2) < 1 := by
    rw [← ENNReal.coe_pow, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num
  have hlim : Tendsto (fun n : ℕ => 2 * (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) (by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle))
    bot_le

private theorem unitMeasure_cell {n : ℕ} (w : Word n) :
    unitMeasure (cell n ((wordIndex n w).val : ℤ)) = (wordAmplitude w : ℝ≥0∞)^2 := by
  let k := (wordIndex n w).val
  let l : ℝ := (k : ℝ) / 4^n
  let r : ℝ := ((k : ℝ) + 1) / 4^n
  have hc : cell n (k : ℤ) = Icc l r := by simp [cell, l, r]
  rw [← digitProduct_cylinder]
  apply le_antisymm
  · have heq : unitMeasure (Icc l r) = unitMeasure (Ioo l r) :=
      (measure_congr Ioo_ae_eq_Icc).symm
    rw [hc, heq]
    rw [unitMeasure, Measure.map_apply Real.continuous_ofDigits.measurable measurableSet_Ioo]
    apply measure_mono
    intro a ha
    change Real.ofDigits a ∈ Ioo l r at ha
    have hoa := ofDigits_mem_cell a n
    let j := (wordIndex n (initialWord a n)).val
    change Real.ofDigits a ∈ cell n (j : ℤ) at hoa
    have hp : (0 : ℝ) < 4^n := by positivity
    have hleft : (k : ℝ) < (j : ℝ) + 1 := by
      apply (div_lt_div_iff_of_pos_right hp).mp
      have hh := ha.1.trans_le hoa.2
      simpa [l] using hh
    have hright : (j : ℝ) < (k : ℝ) + 1 := by
      apply (div_lt_div_iff_of_pos_right hp).mp
      have hh := hoa.1.trans_lt ha.2
      simpa [r] using hh
    have hj : j = k := by
      norm_cast at hleft hright
      omega
    exact (wordIndex n).injective (Fin.ext hj)
  · rw [hc, unitMeasure, Measure.map_apply Real.continuous_ofDigits.measurable measurableSet_Icc]
    apply measure_mono
    intro a ha
    have hw : initialWord a n = w := ha
    have hh := ofDigits_mem_cell a n
    rw [hw, hc] at hh
    exact hh

-- Translate to the whole line and compute the mass of every grid cell.
private abbrev translate (z : ℤ) : ℝ → ℝ := fun x => (z : ℝ) + x

private noncomputable def periodicMeasure : Measure ℝ :=
  Measure.sum (fun z : ℤ => unitMeasure.map (translate z))

private theorem measurable_translate (z : ℤ) : Measurable (translate z) :=
  measurable_const.add measurable_id

private instance : NullSingletonClass periodicMeasure := by
  constructor
  intro x
  rw [periodicMeasure, Measure.sum_apply _ (measurableSet_singleton x)]
  have hz (z : ℤ) : (unitMeasure.map (translate z)) {x} = 0 := by
    rw [Measure.map_apply (measurable_translate z) (measurableSet_singleton x)]
    have hpre : (translate z) ⁻¹' {x} = {x - (z : ℝ)} := by
      ext y
      change ((z : ℝ) + y = x) ↔ y = x - (z : ℝ)
      constructor <;> intro h <;> linarith
    rw [hpre, measure_singleton]
  simp [hz]

private theorem unitMeasure_outside : unitMeasure (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [unitMeasure, Measure.map_apply Real.continuous_ofDigits.measurable measurableSet_Icc.compl]
  have hempty : Real.ofDigits (b := 4) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact ha ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  rw [hempty, measure_empty]

private theorem periodicMeasure_inside {l r : ℝ} {z : ℤ}
    (hl : (z : ℝ) ≤ l) (hr : r ≤ (z : ℝ) + 1) :
    periodicMeasure (Icc l r) = unitMeasure (Icc (l - (z : ℝ)) (r - (z : ℝ))) := by
  have hleft : periodicMeasure (Icc l r) = periodicMeasure (Ioo l r) :=
    (measure_congr Ioo_ae_eq_Icc).symm
  have hright : unitMeasure (Ioo (l - (z : ℝ)) (r - (z : ℝ))) =
      unitMeasure (Icc (l - (z : ℝ)) (r - (z : ℝ))) := measure_congr Ioo_ae_eq_Icc
  rw [hleft, ← hright, periodicMeasure, Measure.sum_apply _ measurableSet_Ioo]
  rw [tsum_eq_single z]
  · rw [Measure.map_apply (measurable_translate z) measurableSet_Ioo]
    congr 1
    ext x
    change ((l < (z : ℝ) + x ∧ (z : ℝ) + x < r) ↔
      (l - (z : ℝ) < x ∧ x < r - (z : ℝ)))
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro j hj
    rw [Measure.map_apply (measurable_translate j) measurableSet_Ioo]
    apply measure_mono_null _ unitMeasure_outside
    intro x hx hy
    change l < (j : ℝ) + x ∧ (j : ℝ) + x < r at hx
    change 0 ≤ x ∧ x ≤ 1 at hy
    rcases lt_or_gt_of_ne hj with h | h
    · have hjz : ((j : ℝ) + 1) ≤ (z : ℝ) := by exact_mod_cast (show j + 1 ≤ z by omega)
      linarith [hx.1, hy.2]
    · have hjz : ((z : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast (show z + 1 ≤ j by omega)
      linarith [hx.2, hy.1]

private theorem periodicMeasure_cell_word (n : ℕ) (z : ℤ) (w : Word n) :
    periodicMeasure (cell n (z * 4^n + ((wordIndex n w).val : ℤ))) =
      (wordAmplitude w : ℝ≥0∞)^2 := by
  let k := (wordIndex n w).val
  let l : ℝ := (z : ℝ) + (k : ℝ) / 4^n
  let r : ℝ := (z : ℝ) + ((k : ℝ) + 1) / 4^n
  have hp : (0 : ℝ) < 4^n := by positivity
  have hcell : cell n (z * 4^n + (k : ℤ)) = Icc l r := by
    have hl : ((z * 4^n + (k : ℤ) : ℤ) : ℝ) / 4^n = l := by
      push_cast
      dsimp only [l]
      rw [add_div, mul_div_cancel_right₀ _ hp.ne']
    have hr : (((z * 4^n + (k : ℤ) : ℤ) : ℝ) + 1) / 4^n = r := by
      push_cast
      dsimp only [r]
      rw [add_assoc, add_div, mul_div_cancel_right₀ _ hp.ne']
    unfold cell
    rw [hl, hr]
  rw [hcell, periodicMeasure_inside (z := z)]
  · have heq : Icc (l - (z : ℝ)) (r - (z : ℝ)) = cell n (k : ℤ) := by
      simp [l, r, cell]
    rw [heq]
    exact unitMeasure_cell w
  · dsimp only [l]
    exact le_add_of_nonneg_right (by positivity)
  · dsimp only [r]
    have hk : ((k : ℝ) + 1) ≤ (4 : ℝ)^n := by
      exact_mod_cast (show k + 1 ≤ 4^n from (wordIndex n w).isLt)
    linarith [(div_le_one hp).mpr hk]

private def lastDigit (k : ℤ) : Digit :=
  ⟨(k % 4).toNat, by omega⟩

private noncomputable def cellAmplitude : ℕ → ℤ → ℝ≥0
  | 0, _ => 1
  | n + 1, k => cellAmplitude n (k / 4) * amplitude (lastDigit k)

private theorem cellAmplitude_periodic (n : ℕ) (k q : ℤ) :
    cellAmplitude n (k + q * 4^n) = cellAmplitude n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [cellAmplitude, Int.add_mul_ediv_right _ _ (by decide : (4 : ℤ) ≠ 0),
      lastDigit, Int.add_mul_emod_self_right, ih]

private theorem cellAmplitude_word {n : ℕ} (w : Word n) :
    cellAmplitude n ((wordIndex n w).val : ℤ) = wordAmplitude w := by
  induction n with
  | zero => simp [cellAmplitude, wordAmplitude]
  | succ n ih =>
    let p : Word n := fun i => w i.castSucc
    let d := w (Fin.last n)
    have hstep : ((wordIndex (n + 1) w).val : ℤ) =
        4 * ((wordIndex n p).val : ℤ) + (d.val : ℤ) := by
      exact_mod_cast wordIndex_step n w
    have hd := d.isLt
    have hdiv : (4 * ((wordIndex n p).val : ℤ) + (d.val : ℤ)) / 4 =
        ((wordIndex n p).val : ℤ) := by omega
    have hmod : lastDigit (4 * ((wordIndex n p).val : ℤ) + (d.val : ℤ)) = d := by
      apply Fin.ext
      change ((4 * ((wordIndex n p).val : ℤ) + (d.val : ℤ)) % 4).toNat = d.val
      omega
    rw [hstep, cellAmplitude, hdiv, hmod, ih]
    unfold wordAmplitude
    rw [Fin.prod_univ_castSucc]

private theorem periodicMeasure_cell (n : ℕ) (k : ℤ) :
    periodicMeasure (cell n k) = (cellAmplitude n k : ℝ≥0∞)^2 := by
  let m : ℤ := 4^n
  let j : ℤ := k % m
  let q : ℤ := k / m
  have hm : 0 < m := by positivity
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hm.ne'
  have hj1 : j < m := Int.emod_lt_of_pos _ hm
  let i : Fin (4^n) := ⟨j.toNat, by
    have hj := Int.toNat_of_nonneg hj0
    have hm' : m = ((4^n : ℕ) : ℤ) := by simp [m]
    have hj' : (j.toNat : ℤ) < ((4^n : ℕ) : ℤ) := by rwa [hj, ← hm']
    exact_mod_cast hj' ⟩
  let w := (wordIndex n).symm i
  have hval : ((wordIndex n w).val : ℤ) = j := by
    change ((wordIndex n ((wordIndex n).symm i)).val : ℤ) = j
    rw [Equiv.apply_symm_apply]
    exact Int.toNat_of_nonneg hj0
  have hk : k = j + q * 4^n := by
    have he := Int.ediv_mul_add_emod k m
    change q * 4^n + j = k at he
    linarith
  calc
    _ = (wordAmplitude w : ℝ≥0∞)^2 := by
      simpa only [hval, add_comm (q * 4^n) j, ← hk] using periodicMeasure_cell_word n q w
    _ = _ := by
      rw [← cellAmplitude_word, hval, hk, cellAmplitude_periodic]

-- Equal endpoint weights cancel through base-four carries.
private theorem adjacent_amplitude (n : ℕ) (k : ℤ) :
    cellAmplitude n (k + 1) ≤ 7 * cellAmplitude n k ∧
      cellAmplitude n k ≤ 7 * cellAmplitude n (k + 1) := by
  induction n generalizing k with
  | zero => norm_num [cellAmplitude]
  | succ n ih =>
    have hd (a b : Digit) : amplitude a ≤ 7 * amplitude b := by
      calc
        _ ≤ 7 / 10 := (amplitude_bounds _).2
        _ = 7 * (1 / 10) := by ring
        _ ≤ _ := by gcongr; exact (amplitude_bounds _).1
    by_cases h : k % 4 = 3
    · have hdiv : (k + 1) / 4 = k / 4 + 1 := by omega
      have hmod : (k + 1) % 4 = 0 := by omega
      have heq : amplitude (lastDigit (k + 1)) = amplitude (lastDigit k) := by
        simp [amplitude, lastDigit, h, hmod]
      rw [cellAmplitude, cellAmplitude, hdiv, heq]
      constructor
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih (k / 4)).1 bot_le
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih (k / 4)).2 bot_le
    · have hdiv : (k + 1) / 4 = k / 4 := by omega
      rw [cellAmplitude, cellAmplitude, hdiv]
      constructor
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hd _ _) bot_le
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hd _ _) bot_le

private theorem adjacent_mass (n : ℕ) (k : ℤ) :
    periodicMeasure (cell n (k + 1)) ≤ 49 * periodicMeasure (cell n k) ∧
      periodicMeasure (cell n k) ≤ 49 * periodicMeasure (cell n (k + 1)) := by
  have conv {x y : ℝ≥0} (h : x ≤ 7 * y) : (x : ℝ≥0∞)^2 ≤ 49 * (y : ℝ≥0∞)^2 := by
    rw [show (49 : ℝ≥0∞) = 7 ^ 2 by norm_num, ← mul_pow]
    gcongr
    exact_mod_cast h
  rw [periodicMeasure_cell, periodicMeasure_cell]
  exact ⟨conv (adjacent_amplitude n k).1, conv (adjacent_amplitude n k).2⟩

private theorem cell_mass_le (n : ℕ) {k l : ℤ} (N : ℕ) (h : |l - k| ≤ (N : ℤ)) :
    periodicMeasure (cell n l) ≤ 49^N * periodicMeasure (cell n k) := by
  induction N generalizing l with
  | zero =>
    have he : l - k = 0 := by simpa using h
    have : l = k := by omega
    simp [this]
  | succ N ih =>
    rcases lt_trichotomy l k with hl | he | hl
    · have hl' : |(l + 1) - k| ≤ (N : ℤ) := by
        rw [abs_le] at h ⊢
        omega
      calc
        _ ≤ 49 * periodicMeasure (cell n (l + 1)) := (adjacent_mass _ _).2
        _ ≤ _ := by
          rw [pow_succ', mul_assoc]
          gcongr
          exact ih hl'
    · rw [he]
      calc
        _ = 1 * periodicMeasure (cell n k) := (one_mul _).symm
        _ ≤ _ := by
          gcongr
          exact one_le_pow₀ (by norm_num)
    · have hl' : |(l - 1) - k| ≤ (N : ℤ) := by
        rw [abs_le] at h ⊢
        omega
      calc
        _ ≤ 49 * periodicMeasure (cell n (l - 1)) := by
          simpa using (adjacent_mass n (l - 1)).1
        _ ≤ _ := by
          rw [pow_succ', mul_assoc]
          gcongr
          exact ih hl'

private noncomputable def gridIndex (n : ℕ) (x : ℝ) : ℤ := ⌊(4 : ℝ)^n * x⌋

private theorem mem_cell_gridIndex (n : ℕ) (x : ℝ) : x ∈ cell n (gridIndex n x) := by
  have hp : (0 : ℝ) < 4^n := by positivity
  constructor
  · apply (div_le_iff₀ hp).mpr
    simpa only [gridIndex, mul_comm x] using Int.floor_le ((4 : ℝ)^n * x)
  · apply (le_div_iff₀ hp).mpr
    simpa only [gridIndex, mul_comm x] using (Int.lt_floor_add_one ((4 : ℝ)^n * x)).le

private theorem cell_gridIndex_subset {n : ℕ} {a r : ℝ} (hr : 1 / (4 : ℝ)^n ≤ r) :
    cell n (gridIndex n a) ⊆ Icc (a - r) (a + r) := by
  intro x hx
  have ha := mem_cell_gridIndex n a
  have hwidth : (((gridIndex n a : ℤ) : ℝ) + 1) / 4^n -
      ((gridIndex n a : ℤ) : ℝ) / 4^n = 1 / 4^n := by ring
  exact ⟨by linarith [ha.2, hx.1], by linarith [ha.1, hx.2]⟩

private theorem gridIndex_dist {n : ℕ} {a r x : ℝ} (N : ℕ) (hr : r * (4 : ℝ)^n ≤ N)
    (hx : x ∈ Icc (a - r) (a + r)) :
    |gridIndex n x - gridIndex n a| ≤ ((N : ℤ) + 1) := by
  have hp : (0 : ℝ) ≤ 4^n := by positivity
  have ha := Int.floor_le ((4 : ℝ)^n * a)
  have ha' := Int.lt_floor_add_one ((4 : ℝ)^n * a)
  have hx₁ := Int.floor_le ((4 : ℝ)^n * x)
  have hx₂ := Int.lt_floor_add_one ((4 : ℝ)^n * x)
  have hlo := mul_le_mul_of_nonneg_left hx.1 hp
  have hhi := mul_le_mul_of_nonneg_left hx.2 hp
  rw [abs_le]
  constructor
  · have hlow : -((N : ℝ) + 1) ≤ (gridIndex n x : ℝ) - (gridIndex n a : ℝ) := by
      unfold gridIndex
      nlinarith
    exact_mod_cast hlow
  · have hhigh : (gridIndex n x : ℝ) - (gridIndex n a : ℝ) ≤ (N : ℝ) + 1 := by
      unfold gridIndex
      nlinarith
    exact_mod_cast hhigh

private def coverIndex (a : ℤ) {N : ℕ} (i : Fin (2*N+3)) : ℤ :=
  a - ((N : ℤ) + 1) + (i.val : ℤ)

private theorem coverIndex_dist {a : ℤ} {N : ℕ} (i : Fin (2*N+3)) :
    |coverIndex a i - a| ≤ ((N : ℤ) + 1) := by
  rw [abs_le]
  have hi := i.isLt
  unfold coverIndex
  omega

private theorem grid_cover (n : ℕ) (a r : ℝ) (N : ℕ) (hr : r * (4 : ℝ)^n ≤ N) :
    periodicMeasure (Icc (a - r) (a + r)) ≤
      ∑ i : Fin (2*N+3), periodicMeasure (cell n (coverIndex (gridIndex n a) i)) := by
  apply (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  intro x hx
  have hdist := abs_le.mp (gridIndex_dist N hr hx)
  let j : ℤ := gridIndex n x - gridIndex n a + ((N : ℤ) + 1)
  have hj : 0 ≤ j := by dsimp [j]; omega
  let i : Fin (2*N+3) := ⟨j.toNat, by dsimp [j]; omega⟩
  have hi : coverIndex (gridIndex n a) i = gridIndex n x := by
    have heq : (i.val : ℤ) = j := Int.toNat_of_nonneg hj
    simp only [coverIndex, heq, j]
    omega
  exact Set.mem_iUnion.mpr ⟨i, hi ▸ mem_cell_gridIndex n x⟩

private theorem periodicMeasure_Icc_lt_top (a r : ℝ) :
    periodicMeasure (Icc (a - r) (a + r)) < ⊤ := by
  have hr : r * (4 : ℝ)^0 ≤ (⌈r⌉₊ : ℝ) := by simpa using Nat.le_ceil r
  apply (grid_cover 0 a r ⌈r⌉₊ hr).trans_lt
  simp [periodicMeasure_cell, cellAmplitude]
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.natCast_lt_top _)

private instance : IsLocallyFiniteMeasure periodicMeasure := by
  constructor
  intro x
  exact ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith),
    periodicMeasure_Icc_lt_top x 1⟩

private theorem choose_scale (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ n : ℕ, 1 / (4 : ℝ)^n ≤ r ∧ r * (4 : ℝ)^n ≤ 4 := by
  have hs : ∃ n : ℕ, 1 / (4 : ℝ)^n ≤ r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (4 : ℝ)⁻¹ < 1)
    exact ⟨n, by simpa only [one_div, inv_pow] using hn.le⟩
  refine ⟨Nat.find hs, Nat.find_spec hs, ?_⟩
  cases h : Nat.find hs with
  | zero => norm_num; linarith
  | succ n =>
    have hprev : ¬ 1 / (4 : ℝ)^n ≤ r := Nat.find_min hs (by omega)
    have hn : r * (4 : ℝ)^n < 1 :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4^n)).mp (lt_of_not_ge hprev)
    rw [pow_succ, ← mul_assoc]
    linarith

private theorem cellAmplitude_positive (n : ℕ) (k : ℤ) : 0 < cellAmplitude n k := by
  induction n generalizing k with
  | zero => simp [cellAmplitude]
  | succ n ih =>
    rw [cellAmplitude]
    exact mul_pos (ih _) (lt_of_lt_of_le (by norm_num) (amplitude_bounds _).1)

private theorem periodicMeasure_ball_pos (a r : ℝ) (hr : 0 < r) :
    0 < periodicMeasure (Icc (a - r) (a + r)) := by
  obtain ⟨n, hn, _⟩ := choose_scale (min r 1) (lt_min hr zero_lt_one) (min_le_right _ _)
  apply lt_of_lt_of_le ?_ (measure_mono (cell_gridIndex_subset (hn.trans (min_le_left _ _))))
  rw [periodicMeasure_cell]
  exact ENNReal.pow_pos (by exact_mod_cast cellAmplitude_positive n (gridIndex n a)) _

private noncomputable def doublingConst : ℝ≥0∞ := 19 * 49^9

set_option maxHeartbeats 800000 in
private theorem small_ball_bound (n : ℕ) (a r : ℝ) (hr : 2 * r * (4 : ℝ)^n ≤ 8) :
    periodicMeasure (Icc (a - 2*r) (a + 2*r)) ≤
      doublingConst * periodicMeasure (cell n (gridIndex n a)) := by
  calc
    _ ≤ ∑ i : Fin 19, periodicMeasure (cell n (coverIndex (gridIndex n a) (N := 8) i)) :=
      grid_cover n a (2*r) 8 (by exact_mod_cast hr)
    _ ≤ ∑ _ : Fin 19, 49^9 * periodicMeasure (cell n (gridIndex n a)) :=
      Finset.sum_le_sum fun i _ => cell_mass_le n 9 (coverIndex_dist (N := 8) i)
    _ = _ := by simp [doublingConst, nsmul_eq_mul, mul_assoc]

private theorem unitIntervals_mass (k : ℤ) (n : ℕ) :
    periodicMeasure (Ico (k : ℝ) ((k : ℝ) + (n : ℝ))) = (n : ℝ≥0∞) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let l : ℝ := (k : ℝ)
    let m : ℝ := l + n
    let r : ℝ := m + 1
    have htarget : (k : ℝ) + ((n+1 : ℕ) : ℝ) = r := by simp [m, r, l, add_assoc]
    have hdisj : Disjoint (Ico l m) (Ico m r) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy.1) hx.2
    have hcell : Icc m r = cell 0 (k + (n : ℤ)) := by simp [cell, l, m, r]
    have hm : periodicMeasure (Ico m r) = 1 := by
      rw [measure_congr (μ := periodicMeasure) Ico_ae_eq_Icc, hcell,
        periodicMeasure_cell, cellAmplitude]
      simp
    rw [htarget, ← Set.Ico_union_Ico_eq_Ico (show l ≤ m by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) n])
      (show m ≤ r by dsimp only [r]; linarith), measure_union hdisj measurableSet_Ico, hm]
    change periodicMeasure (Ico (k : ℝ) ((k : ℝ) + (n : ℝ))) + 1 = _
    simpa only [Nat.cast_succ] using congrArg (fun x : ℝ≥0∞ => x + 1) ih

private theorem periodicMeasure_doubling (a r : ℝ) (hr : 0 < r) :
    periodicMeasure (Icc (a - 2*r) (a + 2*r)) ≤
      doublingConst * periodicMeasure (Icc (a - r) (a + r)) := by
  by_cases hs : r ≤ 1
  · obtain ⟨n, hn, hn'⟩ := choose_scale r hr hs
    exact (small_ball_bound n a r (by linarith)).trans
      (by gcongr; exact cell_gridIndex_subset hn)
  · have hr₁ : 1 ≤ r := (lt_of_not_ge hs).le
    let m := ⌊r⌋₊
    let k := ⌊a⌋
    have hm : 1 ≤ m := Nat.le_floor (by exact_mod_cast hr₁)
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hbelow : (m : ℝ) ≤ r := Nat.floor_le hr.le
    have habove : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
    have hμlower : (m : ℝ≥0∞) ≤ periodicMeasure (Icc (a - r) (a + r)) := by
      rw [← unitIntervals_mass k m]
      apply measure_mono
      intro x hx
      have hk := Int.floor_le a
      have hk' := Int.lt_floor_add_one a
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hrad : 2 * r * (4 : ℝ)^0 ≤ ((4*m : ℕ) : ℝ) := by
      push_cast
      norm_num
      linarith
    have hcount : (2*(4*m)+3 : ℕ) ≤ 11 * m := by omega
    have hD : (11 : ℝ≥0∞) ≤ doublingConst := by norm_num [doublingConst]
    calc
      _ ≤ ∑ i : Fin (2*(4*m)+3),
            periodicMeasure (cell 0 (coverIndex (gridIndex 0 a) i)) :=
        grid_cover 0 a (2*r) (4*m) hrad
      _ = ((2*(4*m)+3 : ℕ) : ℝ≥0∞) := by simp [periodicMeasure_cell, cellAmplitude]
      _ ≤ 11 * (m : ℝ≥0∞) := by exact_mod_cast hcount
      _ ≤ _ := by gcongr

-- Discard a small open neighborhood of cells of excessive density.
private noncomputable def badCell {n : ℕ} (w : Word n) : Set ℝ :=
  if (9 / 20 : ℝ≥0)^n < wordAmplitude w then
    Ioo (((wordIndex n w).val - (1 : ℝ)) / 4^n)
      (((wordIndex n w).val + (2 : ℝ)) / 4^n)
  else ∅

private noncomputable def badLevel (n : ℕ) : Set ℝ :=
  ⋃ w : Word n, badCell w

private theorem isOpen_badLevel (n : ℕ) : IsOpen (badLevel n) := by
  apply isOpen_iUnion
  intro w
  unfold badCell
  split
  · exact isOpen_Ioo
  · exact isOpen_empty

private theorem badCell_bound {n : ℕ} (w : Word n) :
    volume (badCell w) ≤ (((3 * (5 / 9)^n * wordAmplitude w : ℝ≥0)) : ℝ≥0∞) := by
  unfold badCell
  split
  · rename_i hbad
    rw [Real.volume_Ioo]
    have hlen :
        ((wordIndex n w).val + (2 : ℝ)) / 4^n -
          ((wordIndex n w).val - (1 : ℝ)) / 4^n = 3 / 4^n := by ring
    rw [hlen, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have ha : (9 / 20 : ℝ)^n ≤ (wordAmplitude w : ℝ) := by exact_mod_cast hbad.le
    push_cast
    calc
      (3 : ℝ) / 4^n = 3 * (5 / 9)^n * (9 / 20)^n := by
        rw [mul_assoc, ← mul_pow, show (5 / 9 : ℝ) * (9 / 20) = 1 / 4 by norm_num,
          div_pow, one_pow, mul_one_div]
      _ ≤ _ := by gcongr
  · simp

private theorem badLevel_bound (n : ℕ) :
    volume (badLevel n) ≤ (((3 * (8 / 9)^n : ℝ≥0)) : ℝ≥0∞) := by
  calc
    _ ≤ ∑ w : Word n, volume (badCell w) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ w : Word n, ((3 * (5 / 9)^n * wordAmplitude w : ℝ≥0) : ℝ≥0∞) :=
      Finset.sum_le_sum fun w _ => badCell_bound w
    _ = _ := by
      rw [← ENNReal.ofNNReal_finsetSum, ← Finset.mul_sum, wordAmplitude_sum,
        mul_assoc, ← mul_pow]
      congr 3
      norm_num

private noncomputable def retained (N : ℕ) : Set ℝ :=
  Icc (1 / 4 : ℝ) (3 / 4) \ ⋃ n : ℕ, badLevel (n + N)

private theorem retained_compact (N : ℕ) : IsCompact (retained N) :=
  isCompact_Icc.diff (isOpen_iUnion fun n => isOpen_badLevel (n + N))

private theorem exists_retained_pos : ∃ N : ℕ, 0 < volume (retained N) := by
  let b : ℝ≥0∞ := ((8 / 9 : ℝ≥0) : ℝ≥0∞)
  have hb : b < 1 := by
    change ((8 / 9 : ℝ≥0) : ℝ≥0∞) < 1
    exact_mod_cast (show (8 / 9 : ℝ≥0) < 1 by norm_num)
  have hl : Tendsto (fun n : ℕ => b^n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hb
  have htail : (∑' n : ℕ, b^n) = 9 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 - (8 / 9 : ℝ≥0)) = 1 / 9 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by exact_mod_cast (show (8 / 9 : ℝ) ≤ 1 by norm_num))]
      push_cast
      norm_num
    change (1 - ((8 / 9 : ℝ≥0) : ℝ≥0∞))⁻¹ = 9
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hsub, ENNReal.coe_div] <;> norm_num
  have hlim : Tendsto (fun n : ℕ => 27 * b^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hl (by norm_num : (0 : ℝ≥0∞) ≠ 0 ∨
      (27 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const (show (0 : ℝ≥0∞) < 1 / 2 by norm_num)).exists
  have hsmall : volume (⋃ n : ℕ, badLevel (n + N)) < (1 / 2 : ℝ≥0∞) := by
    calc
      _ ≤ ∑' n : ℕ, volume (badLevel (n + N)) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, 3 * b^(n + N) := ENNReal.tsum_le_tsum (fun n => by
        exact_mod_cast badLevel_bound (n + N))
      _ = 27 * b^N := by
        simp_rw [pow_add, ← mul_assoc]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, htail]
        norm_num
      _ < _ := hN
  refine ⟨N, ?_⟩
  by_contra! hz
  have hcover : Icc (1 / 4 : ℝ) (3 / 4) ⊆ retained N ∪ ⋃ n : ℕ, badLevel (n + N) := by
    intro x hx
    by_cases h : x ∈ ⋃ n : ℕ, badLevel (n + N)
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have hvol := (measure_mono (μ := volume) hcover).trans (measure_union_le _ _)
  have ha : volume (Icc (1 / 4 : ℝ) (3 / 4)) = (1 / 2 : ℝ≥0∞) := by
    rw [Real.volume_Icc, show (3 / 4 : ℝ) - 1 / 4 = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [ha, le_antisymm hz bot_le, zero_add] at hvol
  exact (not_lt_of_ge hvol) hsmall

private theorem retained_good {N n : ℕ} (hn : N ≤ n) {x : ℝ} (hx : x ∈ retained N)
    {w : Word n} (hcell : x ∈ cell n ((wordIndex n w).val : ℤ)) :
    wordAmplitude w ≤ (9 / 20 : ℝ≥0)^n := by
  by_contra! hbad
  apply hx.2
  apply Set.mem_iUnion.mpr
  refine ⟨n - N, ?_⟩
  rw [Nat.sub_add_cancel hn]
  apply Set.mem_iUnion.mpr
  refine ⟨w, ?_⟩
  rw [badCell, if_pos hbad]
  have hp : (0 : ℝ) < 4^n := by positivity
  have hlo := hcell.1
  have hhi := hcell.2
  simp only [Int.cast_natCast] at hlo hhi
  exact ⟨(div_lt_div_iff_of_pos_right hp).mpr (by linarith) |>.trans_le hlo,
    hhi.trans_lt ((div_lt_div_iff_of_pos_right hp).mpr (by linarith))⟩

private theorem retained_cell {N n : ℕ} {x : ℝ} (hx : x ∈ retained N) :
    ∃ w : Word n, ((wordIndex n w).val : ℤ) = gridIndex n x := by
  have hx₀ : 0 ≤ x := by linarith [hx.1.1]
  have hx₁ : x < 1 := by linarith [hx.1.2]
  let k : ℤ := gridIndex n x
  have hk₀ : 0 ≤ k := Int.le_floor.mpr (by simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ 4^n) hx₀)
  have hk₁ : k < (4 : ℤ)^n := Int.floor_lt.mpr (by
    have h := mul_lt_mul_of_pos_left hx₁ (by positivity : (0 : ℝ) < 4^n)
    simpa using h)
  let i : Fin (4^n) := ⟨k.toNat, by
    have hk : (k.toNat : ℤ) < ((4^n : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hk₀]
      simpa using hk₁
    exact_mod_cast hk⟩
  refine ⟨(wordIndex n).symm i, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact Int.toNat_of_nonneg hk₀

private theorem periodic_word_mass {n : ℕ} (w : Word n) :
    periodicMeasure (cell n ((wordIndex n w).val : ℤ)) =
      (wordAmplitude w : ℝ≥0∞)^2 := by
  simpa only [zero_mul, zero_add] using periodicMeasure_cell_word n 0 w

private noncomputable def goodCell {n : ℕ} (w : Word n) : Set ℝ :=
  if wordAmplitude w ≤ (9 / 20 : ℝ≥0)^n then cell n ((wordIndex n w).val : ℤ) else ∅

private theorem retained_mass_le {N n : ℕ} (hn : N ≤ n) :
    periodicMeasure (retained N) ≤ (((81 / 100 : ℝ≥0)^n) : ℝ≥0∞) := by
  have hcover : retained N ⊆ ⋃ w : Word n, goodCell w := by
    intro x hx
    obtain ⟨w, hw⟩ := retained_cell (n := n) hx
    have hcell : x ∈ cell n ((wordIndex n w).val : ℤ) := hw ▸ mem_cell_gridIndex n x
    exact Set.mem_iUnion.mpr ⟨w, by simpa only [goodCell, if_pos (retained_good hn hx hcell)] using hcell⟩
  calc
    _ ≤ ∑ w : Word n, periodicMeasure (goodCell w) :=
      (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : Word n, (((9 / 20 : ℝ≥0)^n) : ℝ≥0∞)^2 := by
      apply Finset.sum_le_sum
      intro w _
      unfold goodCell
      split
      · rename_i h
        rw [periodic_word_mass]
        gcongr
        exact_mod_cast h
      · simp
    _ = _ := by
      have hcard : Fintype.card (Word n) = 4^n := by
        rw [Fintype.card_congr (wordIndex n), Fintype.card_fin]
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← pow_mul]
      rw [Nat.mul_comm n 2, pow_mul, ← mul_pow, ← ENNReal.coe_pow]
      congr 1
      have hnum : (4 : ℝ≥0) * (9 / 20)^2 = 81 / 100 := by
        apply NNReal.coe_injective
        push_cast
        norm_num
      rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_mul, hnum]

private theorem retained_null (N : ℕ) : periodicMeasure (retained N) = 0 := by
  have hlim : Tendsto (fun n : ℕ => (((81 / 100 : ℝ≥0)^n) : ℝ≥0∞)) atTop (𝓝 0) := by
    apply ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    exact_mod_cast (show (81 / 100 : ℝ≥0) < 1 by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨N, fun n hn => retained_mass_le hn⟩)) bot_le

private theorem doublingConst_finite : doublingConst ≠ ⊤ := by
  simp [doublingConst, ENNReal.mul_ne_top]

private theorem retained_uniform_density (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ retained N, ∀ r : ℝ, 0 < r → r < δ →
      (periodicMeasure (Icc (x - r) (x + r))).toReal ≤ ε * r := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (show 0 < doublingConst.toReal + 1 by positivity))
    (by norm_num : (81 / 100 : ℝ) < 1)
  let L := max M N
  let δ : ℝ := 1 / (4 : ℝ)^L
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    exact one_le_pow₀ (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro x hx r hr hrδ
  obtain ⟨n, hscale, hscale'⟩ := choose_scale (r / 2) (by linarith) (by linarith)
  have hLn : L ≤ n := by
    by_contra! h
    have hh : (4 : ℝ)^n ≤ 4^L := pow_le_pow_right₀ (by norm_num) h.le
    have hδ' : δ ≤ 1 / (4 : ℝ)^n := by
      dsimp [δ]
      exact one_div_le_one_div_of_le (by positivity) hh
    linarith
  have hnN : N ≤ n := (le_max_right M N).trans hLn
  have hnM : M ≤ n := (le_max_left M N).trans hLn
  obtain ⟨w, hw⟩ := retained_cell (n := n) hx
  have hcell : x ∈ cell n ((wordIndex n w).val : ℤ) := hw ▸ mem_cell_gridIndex n x
  have ha := retained_good hnN hx hcell
  have hμ : periodicMeasure (Icc (x - r) (x + r)) ≤
      doublingConst * ((wordAmplitude w : ℝ≥0∞)^2) := by
    have h := small_ball_bound n x (r / 2) (by nlinarith [hscale'])
    rw [← hw, periodic_word_mass] at h
    simpa only [show (2 * (r / 2) : ℝ) = r by ring] using h
  have hmass := ENNReal.toReal_mono
    (ENNReal.mul_ne_top doublingConst_finite (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hμ
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at hmass
  have ha' : (wordAmplitude w : ℝ) ≤ (9 / 20 : ℝ)^n := by exact_mod_cast ha
  have hnle : (81 / 100 : ℝ)^n ≤ (81 / 100)^M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hnM
  have hfactor : (((9 / 20 : ℝ)^n)^2) = (81 / 100 : ℝ)^n / 4^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← div_pow]
    norm_num
  calc
    _ ≤ doublingConst.toReal * (wordAmplitude w : ℝ)^2 := hmass
    _ ≤ doublingConst.toReal * ((9 / 20 : ℝ)^n)^2 := by gcongr
    _ = (doublingConst.toReal * (81 / 100 : ℝ)^n) * (1 / (4 : ℝ)^n) := by
      rw [hfactor]
      ring
    _ ≤ ε * r := by
      gcongr
      · calc
          _ ≤ (doublingConst.toReal + 1) * (81 / 100 : ℝ)^n := by gcongr; linarith
          _ ≤ (doublingConst.toReal + 1) * (81 / 100 : ℝ)^M := by gcongr
          _ ≤ _ := by
            have hh := (lt_div_iff₀ (show 0 < doublingConst.toReal + 1 by positivity)).mp hM
            nlinarith
      · linarith

end DoublingDigits

namespace DoublingSmoothing

open MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable def kernel (s : ℝ → ℝ) (x y : ℝ) : ℝ≥0∞ :=
  if 0 < s x ∧ |x - y| ≤ s x then (ENNReal.ofReal (2 * s x))⁻¹ else 0

lemma measurable_kernel {s : ℝ → ℝ} (hs : Continuous s) :
    Measurable (Function.uncurry (kernel s)) := by
  change Measurable (fun xy : ℝ × ℝ ↦
    if 0 < s xy.1 ∧ |xy.1 - xy.2| ≤ s xy.1 then (ENNReal.ofReal (2 * s xy.1))⁻¹ else 0)
  exact Measurable.ite
    ((measurableSet_lt measurable_const (hs.measurable.comp measurable_fst)).inter
      (measurableSet_le (by fun_prop) (hs.measurable.comp measurable_fst)))
    (by fun_prop) measurable_const

lemma kernel_lintegral {s : ℝ → ℝ} {x : ℝ} (hx : 0 < s x) (μ : Measure ℝ) :
    (∫⁻ y, kernel s x y ∂μ) =
      (ENNReal.ofReal (2 * s x))⁻¹ * μ (Icc (x - s x) (x + s x)) := by
  have heq : kernel s x = (Icc (x - s x) (x + s x)).indicator
      (fun _ ↦ (ENNReal.ofReal (2 * s x))⁻¹) := by
    funext y
    have hh : |x - y| ≤ s x ↔ y ∈ Icc (x - s x) (x + s x) := by
      rw [abs_le, mem_Icc]
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    by_cases hy : y ∈ Icc (x - s x) (x + s x)
    · rw [kernel, if_pos ⟨hx, hh.mpr hy⟩, indicator_of_mem hy]
    · rw [kernel, if_neg (fun h ↦ hy (hh.mp h.2)), indicator_of_notMem hy]
  rw [heq, lintegral_indicator_const measurableSet_Icc]

lemma kernel_zero {s : ℝ → ℝ} {x : ℝ} (hx : s x ≤ 0) (y : ℝ) : kernel s x y = 0 :=
  if_neg (fun h ↦ (not_lt_of_ge hx) h.1)

noncomputable def smoothed (s : ℝ → ℝ) (μ : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ∫⁻ y, kernel s x y ∂μ)

lemma mass_eq {s : ℝ → ℝ} (hs : Continuous s) {μ : Measure ℝ} [SFinite μ]
    {I : Set ℝ} (hI : MeasurableSet I) :
    smoothed s μ I = ∫⁻ y, ∫⁻ x in I, kernel s x y ∂volume ∂μ := by
  unfold smoothed
  rw [withDensity_apply _ hI]
  exact lintegral_lintegral_swap (measurable_kernel hs).aemeasurable

variable {s : ℝ → ℝ}

lemma center_shift_le (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8) {x y : ℝ}
    (h : |x - y| ≤ s x) : s x / 2 ≤ s y ∧ s y ≤ 2 * s x := by
  have h' := abs_le.mp (hl x y)
  exact ⟨by linarith [h'.2], by linarith [h'.1]⟩

lemma around_y_shift (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8) {x y : ℝ}
    (hy : 0 < s y) (h : |x - y| ≤ s y / 2) :
    0 < s x ∧ |x - y| ≤ s x ∧ s x ≤ 2 * s y := by
  have h' := abs_le.mp (hl x y)
  exact ⟨by linarith [h'.1], by linarith [h'.1], by linarith [h'.2]⟩

lemma kernel_column_le (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8) (y : ℝ) :
    (∫⁻ x, kernel s x y ∂volume) ≤ 4 := by
  by_cases hy : 0 < s y
  · let I := Icc (y - 2 * s y) (y + 2 * s y)
    have hpoint : ∀ x, kernel s x y ≤ I.indicator (fun _ ↦ (ENNReal.ofReal (s y))⁻¹) x := by
      intro x
      unfold kernel
      split
      · rename_i h
        have hxy := center_shift_le (s := s) hl h.2
        have hxx := abs_le.mp h.2
        have hxI : x ∈ I := ⟨by linarith [hxy.1, hxx.1], by linarith [hxy.1, hxx.2]⟩
        rw [indicator_of_mem hxI]
        exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hxy.2)
      · exact bot_le
    calc
      _ ≤ ∫⁻ x, I.indicator (fun _ ↦ (ENNReal.ofReal (s y))⁻¹) x ∂volume :=
        lintegral_mono hpoint
      _ = 4 := by
        rw [lintegral_indicator_const measurableSet_Icc]
        simp only [Real.volume_Icc]
        rw [show y + 2 * s y - (y - 2 * s y) = 4 * s y by ring,
          ENNReal.ofReal_mul (by norm_num), mul_left_comm,
          ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
        norm_num
  · have heq : ∀ x, kernel s x y = 0 := by
      intro x
      unfold kernel
      apply if_neg
      intro h
      have := (center_shift_le (s := s) hl h.2).1
      linarith [h.1, not_lt.mp hy]
    simp only [heq, lintegral_zero]
    exact bot_le

lemma kernel_near_y_ge (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8)
    {x y : ℝ} (hy : 0 < s y) (h : |x - y| ≤ s y / 2) :
    (ENNReal.ofReal (4 * s y))⁻¹ ≤ kernel s x y := by
  obtain ⟨hx, hxy, hcomp⟩ := around_y_shift hl hy h
  rw [kernel, if_pos ⟨hx, hxy⟩]
  exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith))

lemma kernel_column_lower (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8)
    {y : ℝ} (hy : 0 < s y) :
    (1 / 4 : ℝ≥0∞) ≤ ∫⁻ x in Icc (y - s y / 2) (y + s y / 2), kernel s x y ∂volume := by
  let I := Icc (y - s y / 2) (y + s y / 2)
  calc
    (1 / 4 : ℝ≥0∞) = ∫⁻ _ in I, (ENNReal.ofReal (4 * s y))⁻¹ ∂volume := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      simp only [I, Real.volume_Icc]
      rw [show y + s y / 2 - (y - s y / 2) = s y by ring,
        ENNReal.ofReal_mul (by norm_num),
        ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
        mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
      norm_num [div_eq_mul_inv]
    _ ≤ ∫⁻ x in I, kernel s x y ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := y - s y / 2)
        (b := y + s y / 2))] with x hx
      exact kernel_near_y_ge hl hy (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)

private abbrev interval (a r : ℝ) : Set ℝ := Icc (a - r) (a + r)

private theorem mem_interval {a r x : ℝ} : x ∈ interval a r ↔ |x - a| ≤ r := by
  rw [Set.mem_Icc, abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem interval_subset {x y r R : ℝ} (h : |x - y| + r ≤ R) :
    interval x r ⊆ interval y R := by
  intro z hz
  apply mem_interval.mpr
  have htri := abs_sub_le z x y
  linarith [mem_interval.mp hz]

private noncomputable def density (s : ℝ → ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, kernel s x y ∂μ

private theorem mass_as_density {s : ℝ → ℝ} {μ : Measure ℝ} (a r : ℝ) :
    smoothed s μ (interval a r) = ∫⁻ x in interval a r, density s μ x ∂volume :=
  withDensity_apply _ measurableSet_Icc

private theorem interval_volume (a r : ℝ) : volume (interval a r) = ENNReal.ofReal (2*r) := by
  rw [Real.volume_Icc, show a + r - (a - r) = 2*r by ring]

private theorem doubling_iterate {μ : Measure ℝ} {C : ℝ≥0∞}
    (hd : ∀ a r : ℝ, 0 < r → μ (interval a (2*r)) ≤ C * μ (interval a r))
    (n : ℕ) (a r : ℝ) (hr : 0 < r) :
    μ (interval a ((2:ℝ)^n*r)) ≤ C^n * μ (interval a r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = μ (interval a (2 * ((2:ℝ)^n*r))) := by rw [pow_succ', mul_assoc]
      _ ≤ C * μ (interval a ((2:ℝ)^n*r)) := hd _ _ (by positivity)
      _ ≤ _ := by rw [pow_succ', mul_assoc]; gcongr

private theorem near_upper {s : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] (hs : Continuous s)
    (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8) {a r : ℝ} (ha : s a ≤ r / 2) :
    smoothed s μ (interval a (2*r)) ≤ 4 * μ (interval a (3*r)) := by
  rw [mass_eq hs (measurableSet_Icc : MeasurableSet (interval a (2*r)))]
  calc
    _ ≤ ∫⁻ y, (interval a (3*r)).indicator (fun _ => (4 : ℝ≥0∞)) y ∂μ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ interval a (3*r)
      · rw [indicator_of_mem hy]
        exact (setLIntegral_le_lintegral _ _).trans (kernel_column_le hl y)
      · rw [indicator_of_notMem hy]
        have hzero : ∫⁻ x in interval a (2*r), kernel s x y ∂volume = 0 := by
          apply lintegral_eq_zero_of_ae_eq_zero
          filter_upwards [ae_restrict_mem (μ := volume)
            (measurableSet_Icc : MeasurableSet (interval a (2*r)))] with x hx
          unfold kernel
          apply if_neg
          intro hk
          have hx' := mem_interval.mp hx
          have hsx := (abs_le.mp (hl x a)).2
          have hxy : |y - x| ≤ s x := by simpa only [abs_sub_comm y x] using hk.2
          apply hy
          apply mem_interval.mpr
          have htri := abs_sub_le y x a
          linarith
        exact hzero.le
    _ = _ := lintegral_indicator_const measurableSet_Icc 4

private theorem near_lower {s : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] (hs : Continuous s)
    (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8) {E : Set ℝ} (hE : MeasurableSet E)
    (hnull : μ E = 0) (hpos : ∀ y ∉ E, 0 < s y) {a r : ℝ} (ha : s a ≤ r / 2) :
    (1 / 4 : ℝ≥0∞) * μ (interval a (r / 2)) ≤ smoothed s μ (interval a r) := by
  let J := interval a (r / 2) \ E
  have hJ : MeasurableSet J := measurableSet_Icc.diff hE
  rw [mass_eq hs (measurableSet_Icc : MeasurableSet (interval a r))]
  calc
    _ = ∫⁻ y, J.indicator (fun _ => (1 / 4 : ℝ≥0∞)) y ∂μ := by
      rw [lintegral_indicator_const hJ, show μ J = μ (interval a (r / 2)) from measure_sdiff_null hnull]
    _ ≤ _ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ J
      · rw [indicator_of_mem hy]
        have hy' := mem_interval.mp hy.1
        have hsy := (abs_le.mp (hl y a)).2
        have hsub : interval y (s y / 2) ⊆ interval a r := interval_subset (by linarith [abs_nonneg (y - a)])
        exact (kernel_column_lower hl (hpos y hy.2)).trans (lintegral_mono_set hsub)
      · rw [indicator_of_notMem hy]
        exact bot_le

private theorem near_doubling {s : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] (hs : Continuous s)
    (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8)
    {E : Set ℝ} (hE : MeasurableSet E) (hnull : μ E = 0) (hpos : ∀ y ∉ E, 0 < s y)
    {C : ℝ≥0∞} (hd : ∀ a r : ℝ, 0 < r → μ (interval a (2*r)) ≤ C * μ (interval a r))
    {a r : ℝ} (hr : 0 < r) (ha : s a ≤ r / 2) :
    smoothed s μ (interval a (2*r)) ≤ (16 * C^3) * smoothed s μ (interval a r) := by
  have hupper := near_upper (μ := μ) hs hl ha
  have hlower := near_lower hs hl hE hnull hpos ha
  have h3 : μ (interval a (3*r)) ≤ C^3 * μ (interval a (r/2)) := by
    apply (measure_mono (interval_subset (x := a) (y := a) (r := 3*r)
      (R := (2:ℝ)^3*(r/2)) (by norm_num; linarith))).trans
    exact doubling_iterate hd 3 a (r/2) (by positivity)
  have hm : μ (interval a (r/2)) ≤ 4 * smoothed s μ (interval a r) := by
    calc
      _ = 4 * ((1/4 : ℝ≥0∞) * μ (interval a (r/2))) := by
        rw [← mul_assoc, show (4 : ℝ≥0∞) * (1/4) = 1 by rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)], one_mul]
      _ ≤ _ := by gcongr
  calc
    _ ≤ 4 * μ (interval a (3*r)) := hupper
    _ ≤ 4 * (C^3 * μ (interval a (r/2))) := by gcongr
    _ ≤ 4 * (C^3 * (4 * smoothed s μ (interval a r))) := by gcongr
    _ = _ := by ring

private theorem inverse_scale {x y : ℝ} (hxy : y ≤ 2 * x) :
    (ENNReal.ofReal x)⁻¹ ≤ 2 * (ENNReal.ofReal y)⁻¹ := by
  calc
    _ ≤ (ENNReal.ofReal (y / 2))⁻¹ :=
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith))
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
          (Or.inl (by norm_num : ENNReal.ofReal 2 ≠ 0))]
      norm_num [div_eq_mul_inv]

private theorem far_compare {s : ℝ → ℝ} {μ : Measure ℝ}
    (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8)
    {C : ℝ≥0∞} (hd : ∀ a r : ℝ, 0 < r → μ (interval a (2*r)) ≤ C * μ (interval a r))
    {a r x : ℝ} (hr : 0 < r) (ha : r / 2 < s a) (hx : x ∈ interval a (2*r)) :
    density s μ x ≤ (2 * C^3) * density s μ a ∧
      density s μ a ≤ (2 * C^4) * density s μ x := by
  have hx' := mem_interval.mp hx
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp (hl x a)
  have hsa : 0 < s a := by linarith
  have hsx : 0 < s x := by linarith
  have h₁ : μ (interval x (s x)) ≤ C^3 * μ (interval a (s a)) := by
    apply (measure_mono (interval_subset (x := x) (y := a)
      (r := s x) (R := (2:ℝ)^3*s a) (by norm_num; linarith))).trans
    exact doubling_iterate hd 3 a (s a) hsa
  have h₂ : μ (interval a (s a)) ≤ C^4 * μ (interval x (s x)) := by
    apply (measure_mono (interval_subset (x := a) (y := x)
      (r := s a) (R := (2:ℝ)^4*s x) (by rw [abs_sub_comm a x]; norm_num; linarith))).trans
    exact doubling_iterate hd 4 x (s x) hsx
  have hinv₁ := inverse_scale (x := 2*s x) (y := 2*s a) (by linarith)
  have hinv₂ := inverse_scale (x := 2*s a) (y := 2*s x) (by linarith)
  unfold density
  rw [kernel_lintegral hsx μ, kernel_lintegral hsa μ]
  constructor
  · calc
      _ ≤ (2 * (ENNReal.ofReal (2*s a))⁻¹) * (C^3 * μ (interval a (s a))) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (2 * (ENNReal.ofReal (2*s x))⁻¹) * (C^4 * μ (interval x (s x))) := by gcongr
      _ = _ := by ring

private theorem far_doubling {s : ℝ → ℝ} {μ : Measure ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8)
    (hd : ∀ a r : ℝ, 0 < r → μ (interval a (2*r)) ≤ C * μ (interval a r))
    {a r : ℝ} (hr : 0 < r) (ha : r / 2 < s a) :
    smoothed s μ (interval a (2*r)) ≤ (8 * C^7) * smoothed s μ (interval a r) := by
  have hsmall : density s μ a * ENNReal.ofReal (2*r) ≤
      (2 * C^4) * smoothed s μ (interval a r) := by
    calc
      _ = ∫⁻ _ in interval a r, density s μ a ∂volume := by
        rw [lintegral_const, Measure.restrict_apply_univ, interval_volume]
      _ ≤ ∫⁻ x in interval a r, (2*C^4) * density s μ x ∂volume := by
        apply setLIntegral_mono' measurableSet_Icc
        intro x hx
        exact (far_compare hl hd hr ha
          (interval_subset (x := a) (y := a) (r := r) (R := 2*r)
            (by simp; linarith) hx)).2
      _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC)),
          mass_as_density]
  calc
    _ = ∫⁻ x in interval a (2*r), density s μ x ∂volume := mass_as_density a (2*r)
    _ ≤ ∫⁻ _ in interval a (2*r), (2*C^3) * density s μ a ∂volume := by
      apply setLIntegral_mono' measurableSet_Icc
      intro x hx
      exact (far_compare hl hd hr ha hx).1
    _ = (4*C^3) * (density s μ a * ENNReal.ofReal (2*r)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, interval_volume, ← mul_assoc (2:ℝ) 2 r,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
      ring
    _ ≤ (4*C^3) * ((2*C^4) * smoothed s μ (interval a r)) := by gcongr
    _ = _ := by ring

private theorem continuous_interval_mass {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [NullSingletonClass μ] {s : ℝ → ℝ} (hs : Continuous s) (hs₀ : ∀ x, 0 ≤ s x) :
    Continuous (fun x => (μ (interval x (s x))).toReal) := by
  let F : ℝ → ℝ := fun t => ∫ _ in 0..t, (1 : ℝ) ∂μ
  have hint (a b : ℝ) : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) μ a b :=
    intervalIntegrable_const
  have hF : Continuous F := intervalIntegral.continuous_primitive hint 0
  have hmass (a b : ℝ) (hab : a ≤ b) : (μ (Icc a b)).toReal = F b - F a := by
    change (μ (Icc a b)).toReal = (∫ _ in 0..b, (1 : ℝ) ∂μ) - ∫ _ in 0..a, (1 : ℝ) ∂μ
    rw [intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a),
      intervalIntegral.integral_const']
    have hI : Ioc b a = ∅ := Set.Ioc_eq_empty_of_le hab
    simp only [hI, measureReal_empty, sub_zero, smul_eq_mul, mul_one]
    rw [measureReal_def, measure_congr (μ := μ) Ioc_ae_eq_Icc]
  convert (hF.comp (continuous_id.add hs)).sub (hF.comp (continuous_id.sub hs)) using 1
  funext x
  exact hmass _ _ (by linarith [hs₀ x])

private theorem density_finite {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (s : ℝ → ℝ) (x : ℝ) : density s μ x ≠ ⊤ := by
  by_cases hx : 0 < s x
  · unfold density
    rw [kernel_lintegral hx]
    apply ENNReal.mul_ne_top
    · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    · exact (isCompact_Icc.measure_lt_top (μ := μ)).ne
  · simp [density, kernel_zero (le_of_not_gt hx)]

private theorem density_real_pos_radius {μ : Measure ℝ} {s : ℝ → ℝ}
    {x : ℝ} (hx : 0 < s x) :
    (density s μ x).toReal = (μ (interval x (s x))).toReal / (2*s x) := by
  unfold density
  rw [kernel_lintegral hx, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * s x), div_eq_inv_mul]

private theorem density_eq_zero {μ : Measure ℝ} {s : ℝ → ℝ} {x : ℝ} (hx : s x = 0) :
    density s μ x = 0 := by
  simp [density, kernel_zero hx.le]

private theorem construct_weight {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [NullSingletonClass μ] {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hd : ∀ a r : ℝ, 0 < r → μ (interval a (2*r)) ≤ C * μ (interval a r))
    (hfull : ∀ a r : ℝ, 0 < r → 0 < μ (interval a r))
    {E : Set ℝ} (hEc : IsCompact E) (hEv : 0 < volume E) (hEμ : μ E = 0)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < δ →
      (μ (interval x r)).toReal ≤ ε*r) :
    ∃ (w : ℝ → ℝ≥0) (K : ℝ≥0), Continuous w ∧
      (volume.withDensity (fun x => (w x : ℝ≥0∞))) ≠ 0 ∧
      (∀ a r : ℝ, 0 < r →
        (volume.withDensity (fun x => (w x : ℝ≥0∞))) (interval a (2*r)) ≤
          (K : ℝ≥0∞) * (volume.withDensity (fun x => (w x : ℝ≥0∞))) (interval a r)) ∧
      0 < volume {x : ℝ | w x = 0} := by
  let s : ℝ → ℝ := fun x => Metric.infDist x E / 8
  let ρ : ℝ → ℝ≥0∞ := density s μ
  let w : ℝ → ℝ≥0 := fun x => (ρ x).toNNReal
  let K : ℝ≥0 := (16 * C^3 + 8 * C^7).toNNReal
  have hK : (K : ℝ≥0∞) = 16 * C^3 + 8 * C^7 := by
    apply ENNReal.coe_toNNReal
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC),
        ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC)⟩
  have hne : E.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro h
    simp [h] at hEv
  have hslip := Metric.lipschitz_infDist_pt E
  have hs : Continuous s := hslip.continuous.div_const 8
  have hs₀ (x : ℝ) : 0 ≤ s x := by
    dsimp [s]
    exact div_nonneg Metric.infDist_nonneg (by norm_num)
  have hl (x y : ℝ) : |s x - s y| ≤ |x - y| / 8 := by
    have h := hslip.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
    dsimp only [s]
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    gcongr
  have hszero {x : ℝ} (hx : x ∈ E) : s x = 0 := by
    simp [s, Metric.infDist_zero_of_mem hx]
  have hspos (x : ℝ) (hx : x ∉ E) : 0 < s x :=
    div_pos ((hEc.isClosed.notMem_iff_infDist_pos hne).mp hx) (by norm_num)
  have hρzero {x : ℝ} (hx : x ∈ E) : ρ x = 0 := density_eq_zero (hszero hx)
  have hρfinite (x : ℝ) : ρ x ≠ ⊤ := density_finite s x
  have hcast (x : ℝ) : ((w x : ℝ≥0) : ℝ≥0∞) = ρ x := ENNReal.coe_toNNReal (hρfinite x)
  have hν : (volume.withDensity (fun x => (w x : ℝ≥0∞))) = smoothed s μ := by
    change volume.withDensity (fun x => ((w x : ℝ≥0) : ℝ≥0∞)) = volume.withDensity ρ
    exact congrArg (fun f => volume.withDensity f) (funext hcast)
  have hcont : Continuous (fun x => (ρ x).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ E
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hu (ε / 9) (by positivity)
      refine ⟨δ / 2, by positivity, ?_⟩
      intro y hy
      rw [hρzero hx, ENNReal.toReal_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hyE : y ∈ E
      · simpa only [hρzero hyE, ENNReal.toReal_zero] using hε
      · have hsy := hspos y hyE
        have hsy_upper : s y ≤ |y - x| / 8 := by
          dsimp only [s]
          gcongr
          simpa only [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := y) hx
        have hyr : 9 * s y < δ := by
          rw [Real.dist_eq] at hy
          linarith
        obtain ⟨e, heE, he⟩ := hEc.exists_infDist_eq_dist hne y
        have hdye : |y - e| = 8 * s y := by
          dsimp only [s]
          rw [he, Real.dist_eq]
          ring
        have hincl : interval y (s y) ⊆ interval e (9*s y) :=
          interval_subset (by rw [hdye]; linarith)
        have hm := ENNReal.toReal_mono (isCompact_Icc.measure_lt_top (μ := μ)).ne
          (measure_mono (μ := μ) hincl)
        have he' := hbound e heE (9*s y) (by positivity) hyr
        rw [density_real_pos_radius hsy]
        apply (div_lt_iff₀ (by positivity : 0 < 2*s y)).mpr
        nlinarith
    · have hsx := hspos x hx
      have h₁ := continuous_interval_mass (μ := μ) hs hs₀
      have h₂ : ContinuousAt (fun y => (μ (interval y (s y))).toReal / (2*s y)) x :=
        h₁.continuousAt.div (continuous_const.mul hs).continuousAt (by positivity : 2*s x ≠ 0)
      apply h₂.congr
      have hnear : ∀ᶠ y in 𝓝 x, s y ∈ Ioi 0 :=
        (hs.continuousAt : ContinuousAt s x) (Ioi_mem_nhds hsx)
      filter_upwards [hnear] with y hy
      exact (density_real_pos_radius hy).symm
  have hw : Continuous w := continuous_induced_rng.mpr hcont
  refine ⟨w, K, hw, ?_, ?_, ?_⟩
  · rw [hν]
    intro hz
    obtain ⟨a, ha⟩ := hne
    have h := near_lower hs hl hEc.measurableSet hEμ hspos
      (a := a) (r := 1) (by rw [hszero ha]; norm_num)
    rw [hz] at h
    simp only [Measure.coe_zero, Pi.zero_apply] at h
    have hp : 0 < (1/4 : ℝ≥0∞) * μ (interval a (1/2)) :=
      ENNReal.mul_pos (by norm_num) (hfull a (1/2) (by norm_num)).ne'
    exact (not_le_of_gt hp) h
  · intro a r hr
    rw [hν, hK]
    by_cases ha : s a ≤ r/2
    · exact (near_doubling hs hl hEc.measurableSet hEμ hspos hd hr ha).trans
        (by gcongr; exact le_add_right le_rfl)
    · exact (far_doubling hC hl hd hr (lt_of_not_ge ha)).trans
        (by gcongr; exact le_add_left le_rfl)
  · apply hEv.trans_le
    apply measure_mono
    intro x hx
    change (ρ x).toNNReal = 0
    rw [hρzero hx, ENNReal.toNNReal_zero]

end DoublingSmoothing

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_252839.main := by
  obtain ⟨N, hN⟩ := DoublingDigits.exists_retained_pos
  obtain ⟨w, K, hw, hnonzero, hdoubling, hzero⟩ :=
    DoublingSmoothing.construct_weight (μ := DoublingDigits.periodicMeasure)
      DoublingDigits.doublingConst_finite DoublingDigits.periodicMeasure_doubling
      DoublingDigits.periodicMeasure_ball_pos (DoublingDigits.retained_compact N) hN
      (DoublingDigits.retained_null N) (DoublingDigits.retained_uniform_density N)
  refine ⟨w, hw, ⟨hnonzero, ?_, K, hdoubling⟩, hzero⟩
  exact IsLocallyFiniteMeasure.withDensity_coe (μ := volume) hw
