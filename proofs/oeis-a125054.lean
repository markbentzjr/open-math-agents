import OMAStatements.S_oeis_a125054

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a125054_Proof

open OMA.S_oeis_a125054 PowerSeries Finset

noncomputable section

private abbrev PS := PowerSeries ℚ

/-! ### Part 1: Basic `PowerSeries ℚ` inverse and formal derivative helpers -/

private lemma ps_mul_inv_cancel {f : PS} (hf : constantCoeff f = 1) :
    f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero)

private lemma ps_inv_mul_cancel {f : PS} (hf : constantCoeff f = 1) :
    f⁻¹ * f = 1 := by
  rw [mul_comm]
  exact ps_mul_inv_cancel hf

private lemma ps_inv_eq_of_mul_eq_one {u v : PS}
    (hu : constantCoeff u = 1) (huv : u * v = 1) : u⁻¹ = v := by
  calc u⁻¹ = u⁻¹ * (u * v) := by rw [huv, mul_one]
    _ = (u⁻¹ * u) * v := by rw [mul_assoc]
    _ = v := by rw [ps_inv_mul_cancel hu, one_mul]

private lemma constantCoeff_inv_eq_one {f : PS} (hf : constantCoeff f = 1) :
    constantCoeff f⁻¹ = 1 := by
  have h := congr_arg constantCoeff (ps_mul_inv_cancel hf)
  rw [map_mul, map_one, hf, one_mul] at h
  exact h

private lemma coeff_mul_eq_sum_range (f g : PS) (n : ℕ) :
    coeff n (f * g) = ∑ i ∈ range (n + 1), coeff i f * coeff (n - i) g := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g) n

private lemma coeff_inv_congr {f g : PS} {d : ℕ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (h : ∀ k ≤ d, coeff k f = coeff k g) :
    ∀ k ≤ d, coeff k f⁻¹ = coeff k g⁻¹ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, constantCoeff_inv_eq_one hf, constantCoeff_inv_eq_one hg]
    | succ k =>
      have h1 := congr_arg (coeff (k + 1)) (ps_mul_inv_cancel hf)
      have h2 := congr_arg (coeff (k + 1)) (ps_mul_inv_cancel hg)
      rw [coeff_one, if_neg (Nat.succ_ne_zero k), coeff_mul_eq_sum_range,
        Finset.sum_range_succ'] at h1 h2
      simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff, hf, hg, one_mul] at h1 h2
      have hsum :
          ∑ i ∈ range (k + 1), coeff (i + 1) f * coeff (k - i) f⁻¹ =
            ∑ i ∈ range (k + 1), coeff (i + 1) g * coeff (k - i) g⁻¹ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [h (i + 1) (by omega), ih (k - i) (by omega) (by omega)]
      have hsub : ∀ i ∈ range (k + 1), k + 1 - (i + 1) = k - i := fun i _ => by omega
      have h1' : (∑ i ∈ range (k + 1), coeff (i + 1) f * coeff (k - i) f⁻¹) +
          coeff (k + 1) f⁻¹ = 0 := by
        convert h1 using 2
        exact Finset.sum_congr rfl fun i hi => by rw [hsub i hi]
      have h2' : (∑ i ∈ range (k + 1), coeff (i + 1) g * coeff (k - i) g⁻¹) +
          coeff (k + 1) g⁻¹ = 0 := by
        convert h2 using 2
        exact Finset.sum_congr rfl fun i hi => by rw [hsub i hi]
      linarith

private def D (f : PS) : PS :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f

private lemma coeff_D (f : PS) (n : ℕ) :
    coeff n (D f) = ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f := by
  simp [D]

private lemma D_zero : D 0 = 0 := by
  ext n; simp [coeff_D]

private lemma D_one : D 1 = 0 := by
  ext n; simp [coeff_D, coeff_one]

private lemma D_add (f g : PS) : D (f + g) = D f + D g := by
  ext n; simp [coeff_D, mul_add]

private lemma D_neg (f : PS) : D (-f) = -D f := by
  ext n; simp [coeff_D]

private lemma D_C_mul (r : ℚ) (f : PS) : D (C r * f) = C r * D f := by
  ext n; simp [coeff_D, coeff_C_mul]; ring

private lemma D_mul (f g : PS) : D (f * g) = D f * g + f * D g := by
  ext n
  rw [coeff_D, map_add, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
  have h1 :
      ((n + 1 : ℕ) : ℚ) * ∑ i ∈ range (n + 2), coeff i f * coeff (n + 1 - i) g =
        (∑ i ∈ range (n + 2), ((i : ℚ) * coeff i f) * coeff (n + 1 - i) g) +
        (∑ i ∈ range (n + 2), coeff i f * (((n + 1 - i : ℕ) : ℚ) * coeff (n + 1 - i) g)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcast : ((n + 1 : ℕ) : ℚ) = (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le hi').symm
    rw [hcast]
    ring
  rw [h1]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_D, show n + 1 - (i + 1) = n - i by omega]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [coeff_D, show n + 1 - i = (n - i) + 1 by omega]

private lemma D_pow (f : PS) (k : ℕ) :
    D (f ^ (k + 1)) = C ((k + 1 : ℕ) : ℚ) * f ^ k * D f := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, D_mul, ih]
    have hC : C (((k + 1 + 1 : ℕ) : ℚ)) = C ((k + 1 : ℕ) : ℚ) + 1 := by
      rw [← map_one C, ← map_add]
      congr 1
      push_cast
      ring
    rw [hC]
    ring

private lemma eq_of_D_eq {f g : PS} (hD : D f = D g) (h0 : constantCoeff f = constantCoeff g) :
    f = g := by
  ext n
  cases n with
  | zero =>
    simpa [coeff_zero_eq_constantCoeff] using h0
  | succ n =>
    have hn := congr_arg (coeff n) hD
    rw [coeff_D, coeff_D] at hn
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne hn

/-! ### Part 2: From Entringer numbers to `D Tan = 1 + Tan ^ 2` -/

private def cosCoeff (m : ℕ) : ℚ :=
  if m % 2 = 0 then (-1 : ℚ) ^ (m / 2) else 0

private def sinCoeff (m : ℕ) : ℚ :=
  if m % 2 = 1 then (-1 : ℚ) ^ (m / 2) else 0

private lemma cosCoeff_eq_sinCoeff_succ (m : ℕ) : cosCoeff m = sinCoeff (m + 1) := by
  unfold cosCoeff sinCoeff
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) % 2 = 0 := by omega
    have h2 : (k + k + 1) % 2 = 1 := by omega
    have h3 : (k + k) / 2 = k := by omega
    have h4 : (k + k + 1) / 2 = k := by omega
    simp [h1, h2, h3, h4]
  · have h2 : (2 * k + 1 + 1) % 2 ≠ 1 := by omega
    simp [h2]

private lemma cosCoeff_succ_add_sinCoeff (m : ℕ) : cosCoeff (m + 1) + sinCoeff m = 0 := by
  unfold cosCoeff sinCoeff
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) % 2 ≠ 0 := by omega
    have h2 : (k + k) % 2 ≠ 1 := by omega
    simp [h1, h2]
  · have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    have h3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h4 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2, h3, h4, pow_succ]

private def entSum (a b : ℕ) : ℚ :=
  ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
    (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
      (entringer (a + b - i - j) (a - i) : ℚ)

private lemma entSum_zero_left (b : ℕ) : entSum 0 b = cosCoeff b := by
  unfold entSum
  simp only [range_one, sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, zero_add,
    Nat.sub_zero]
  rw [Finset.sum_eq_single b]
  · simp [entringer]
  · intro j hj hjb
    have hlt : j < b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hjb
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b - j ≠ 0)
    rw [hm]
    simp [entringer]
  · intro hb
    exact absurd (mem_range.mpr (Nat.lt_succ_self b)) hb

private lemma entSum_diff (a b : ℕ) :
    entSum (a + 1) b - entSum a (b + 1) = entSum b a := by
  have hL :
      entSum (a + 1) b =
        (∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
          (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
            (entringer (a + b - i - j + 1) (a - i + 1) : ℚ)) +
        (∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
          (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j + 1) *
            (entringer (a + b - i - j) (a - i) : ℚ)) := by
    unfold entSum
    rw [Finset.sum_range_succ']
    have hsplit :
        ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
            ((a + 1).choose (i + 1) : ℚ) * (b.choose j : ℚ) * cosCoeff (i + 1 + j) *
              (entringer (a + 1 + b - (i + 1) - j) (a + 1 - (i + 1)) : ℚ) =
          (∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
            (a.choose (i + 1) : ℚ) * (b.choose j : ℚ) * cosCoeff (i + 1 + j) *
              (entringer (a + b - i - j) (a - i) : ℚ)) +
          (∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
            (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j + 1) *
              (entringer (a + b - i - j) (a - i) : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, Nat.cast_add,
        show a + 1 + b - (i + 1) - j = a + b - i - j by omega,
        show a + 1 - (i + 1) = a - i by omega,
        show i + 1 + j = i + j + 1 by omega]
      ring
    rw [hsplit]
    have hfirst :
        (∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
            (a.choose (i + 1) : ℚ) * (b.choose j : ℚ) * cosCoeff (i + 1 + j) *
              (entringer (a + b - i - j) (a - i) : ℚ)) +
          (∑ j ∈ range (b + 1),
            ((a + 1).choose 0 : ℚ) * (b.choose j : ℚ) * cosCoeff (0 + j) *
              (entringer (a + 1 + b - 0 - j) (a + 1 - 0) : ℚ)) =
        ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
          (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
            (entringer (a + b - i - j + 1) (a - i + 1) : ℚ) := by
      rw [Finset.sum_range_succ (n := a), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)]
      simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_range_succ' (n := a)]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < a := mem_range.mp hi
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [show a + b - (i + 1) - j + 1 = a + b - i - j by omega,
          show a - (i + 1) + 1 = a - i by omega]
      · apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
        simp only [Nat.choose_zero_right, Nat.sub_zero, zero_add]
        rw [show a + 1 + b - j = a + b - j + 1 by omega]
    linarith
  have hR :
      entSum a (b + 1) =
        (∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
          (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
            (entringer (a + b - i - j + 1) (a - i) : ℚ)) +
        (∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
          (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j + 1) *
            (entringer (a + b - i - j) (a - i) : ℚ)) := by
    unfold entSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Finset.sum_range_succ']
    have hsplit :
        ∑ j ∈ range (b + 1),
            (a.choose i : ℚ) * ((b + 1).choose (j + 1) : ℚ) * cosCoeff (i + (j + 1)) *
              (entringer (a + (b + 1) - i - (j + 1)) (a - i) : ℚ) =
          (∑ j ∈ range (b + 1),
            (a.choose i : ℚ) * (b.choose (j + 1) : ℚ) * cosCoeff (i + (j + 1)) *
              (entringer (a + b - i - j) (a - i) : ℚ)) +
          (∑ j ∈ range (b + 1),
            (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j + 1) *
              (entringer (a + b - i - j) (a - i) : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, Nat.cast_add,
        show a + (b + 1) - i - (j + 1) = a + b - i - j by omega,
        show i + (j + 1) = i + j + 1 by omega]
      ring
    rw [hsplit]
    have hfirst :
        (∑ j ∈ range (b + 1),
            (a.choose i : ℚ) * (b.choose (j + 1) : ℚ) * cosCoeff (i + (j + 1)) *
              (entringer (a + b - i - j) (a - i) : ℚ)) +
          (a.choose i : ℚ) * ((b + 1).choose 0 : ℚ) * cosCoeff (i + 0) *
            (entringer (a + (b + 1) - i - 0) (a - i) : ℚ) =
        ∑ j ∈ range (b + 1),
          (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
            (entringer (a + b - i - j + 1) (a - i) : ℚ) := by
      rw [Finset.sum_range_succ (n := b), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ' (n := b)]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hj' : j < b := mem_range.mp hj
        rw [show a + b - i - (j + 1) + 1 = a + b - i - j by omega]
      · simp only [Nat.choose_zero_right, Nat.sub_zero, add_zero]
        rw [show a + (b + 1) - i = a + b - i + 1 by omega]
    linarith
  rw [hL, hR]
  have hcancel :
      (∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
          (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
            (entringer (a + b - i - j + 1) (a - i + 1) : ℚ)) -
        (∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
          (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
            (entringer (a + b - i - j + 1) (a - i) : ℚ)) =
      entSum b a := by
    rw [← Finset.sum_sub_distrib]
    unfold entSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hent :
        (entringer (a + b - i - j + 1) (a - i + 1) : ℚ) -
          (entringer (a + b - i - j + 1) (a - i) : ℚ) =
        (entringer (b + a - j - i) (b - j) : ℚ) := by
      have hrec : entringer ((a + b - i - j) + 1) ((a - i) + 1) =
          entringer ((a + b - i - j) + 1) (a - i) +
          entringer (a + b - i - j) ((a + b - i - j) - (a - i)) := by
        simp [entringer]
      have h1 : (a + b - i - j) - (a - i) = b - j := by omega
      have h2 : b + a - j - i = a + b - i - j := by omega
      rw [h1] at hrec
      rw [h2]
      have hq : (entringer (a + b - i - j + 1) (a - i + 1) : ℚ) =
          (entringer (a + b - i - j + 1) (a - i) : ℚ) +
          (entringer (a + b - i - j) (b - j) : ℚ) := by exact_mod_cast hrec
      linarith
    rw [show j + i = i + j by omega]
    calc
      (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
          (entringer (a + b - i - j + 1) (a - i + 1) : ℚ) -
        (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
          (entringer (a + b - i - j + 1) (a - i) : ℚ)
          = (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
              ((entringer (a + b - i - j + 1) (a - i + 1) : ℚ) -
                (entringer (a + b - i - j + 1) (a - i) : ℚ)) := by ring
      _ = (a.choose i : ℚ) * (b.choose j : ℚ) * cosCoeff (i + j) *
            (entringer (b + a - j - i) (b - j) : ℚ) := by rw [hent]
      _ = (b.choose j : ℚ) * (a.choose i : ℚ) * cosCoeff (i + j) *
            (entringer (b + a - j - i) (b - j) : ℚ) := by ring
  linarith

private lemma entSum_eq (n : ℕ) :
    ∀ a b, a + b = n →
      entSum a b = (if a = 0 then cosCoeff b else 0) + (if b = 0 then sinCoeff a else 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a
    induction a with
    | zero =>
      intro b _
      simp [entSum_zero_left, sinCoeff]
    | succ a iha =>
      intro b hab
      have hdiff := entSum_diff a b
      have h1 := iha (b + 1) (by omega)
      have h2 := ih (a + b) (by omega) b a (by omega)
      have hcalc : entSum (a + 1) b = entSum a (b + 1) + entSum b a := by linarith
      rw [hcalc, h1, h2]
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · subst ha; subst hb
        simp [cosCoeff, sinCoeff]
      · subst ha
        simp only [↓reduceIte, Nat.succ_ne_zero, hb, add_zero, zero_add]
        exact cosCoeff_succ_add_sinCoeff b
      · subst hb
        simp only [ha, ↓reduceIte, Nat.succ_ne_zero, zero_add, add_zero]
        exact cosCoeff_eq_sinCoeff_succ a
      · simp [ha, hb]

private def Cos : PS := PowerSeries.mk fun n => cosCoeff n / (n.factorial : ℚ)
private def Sin : PS := PowerSeries.mk fun n => sinCoeff n / (n.factorial : ℚ)
private def Zps : PS := PowerSeries.mk fun n => (entringer n n : ℚ) / (n.factorial : ℚ)
private def Tan : PS := PowerSeries.mk fun n =>
  if n % 2 = 1 then (entringer n n : ℚ) / (n.factorial : ℚ) else 0

private lemma constantCoeff_Cos : constantCoeff Cos = 1 := by
  simp [Cos, cosCoeff]

private lemma constantCoeff_Sin : constantCoeff Sin = 0 := by
  simp [Sin, sinCoeff]

private lemma constantCoeff_Tan : constantCoeff Tan = 0 := by
  simp [Tan]

private lemma D_Cos : D Cos = -Sin := by
  ext n
  rw [coeff_D, map_neg, Cos, Sin, coeff_mk, coeff_mk]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ n
  have hcs := cosCoeff_succ_add_sinCoeff n
  rw [hfac]
  field_simp
  linarith

private lemma D_Sin : D Sin = Cos := by
  ext n
  rw [coeff_D, Cos, Sin, coeff_mk, coeff_mk]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ n
  rw [hfac, ← cosCoeff_eq_sinCoeff_succ n]
  field_simp

private lemma Cos_sq_add_Sin_sq : Cos ^ 2 + Sin ^ 2 = 1 := by
  apply eq_of_D_eq
  · rw [D_add, D_one, show (2 : ℕ) = 1 + 1 from rfl, D_pow, D_pow, D_Cos, D_Sin]
    ring
  · simp [constantCoeff_Cos, constantCoeff_Sin]

private lemma Cos_mul_Zps : Cos * Zps = 1 + Sin := by
  ext n
  rw [coeff_mul_eq_sum_range, map_add, coeff_one, Sin, coeff_mk]
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := by positivity
  have hsum :
      ∑ i ∈ range (n + 1), coeff i Cos * coeff (n - i) Zps =
        entSum n 0 / (n.factorial : ℚ) := by
    unfold entSum
    simp only [zero_add, range_one, sum_singleton, Nat.choose_self, Nat.cast_one, mul_one,
      add_zero, Nat.sub_zero]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp only [Cos, Zps, coeff_mk]
    have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
    have hfi : (i.factorial : ℚ) ≠ 0 := by positivity
    have hfni : ((n - i).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    linear_combination (cosCoeff i * (entringer (n - i) (n - i) : ℚ)) * hch.symm
  rw [hsum, entSum_eq n n 0 (add_zero n)]
  cases n with
  | zero =>
    simp [cosCoeff, sinCoeff]
  | succ n =>
    simp

private lemma Cos_mul_Tan : Cos * Tan = Sin := by
  ext n
  have hZ := congr_arg (coeff n) Cos_mul_Zps
  rw [coeff_mul_eq_sum_range] at hZ ⊢
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hsin : coeff (k + k) Sin = 0 := by
      simp [Sin, sinCoeff, show (k + k) % 2 ≠ 1 by omega]
    rw [hsin]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i ≤ k + k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases him : i % 2 = 0
    · have hrem : (k + k - i) % 2 ≠ 1 := by omega
      simp [Tan, hrem]
    · simp [Cos, cosCoeff, him]
  · have h1 : coeff (2 * k + 1) (1 + Sin) = coeff (2 * k + 1) Sin := by
      simp [coeff_one]
    rw [← h1, ← hZ]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases him : i % 2 = 0
    · have hrem : (2 * k + 1 - i) % 2 = 1 := by omega
      simp [Tan, Zps, hrem]
    · simp [Cos, cosCoeff, him]

private lemma D_Tan : D Tan = 1 + Tan ^ 2 := by
  have h1 : D (Cos * Tan) = D Sin := congr_arg D Cos_mul_Tan
  rw [D_mul, D_Cos, D_Sin] at h1
  have h2 : Cos ^ 2 * D Tan = Cos ^ 2 * (1 + Tan ^ 2) := by
    calc
      Cos ^ 2 * D Tan = Cos * (Cos * D Tan) := by ring
      _ = Cos * (Cos + Sin * Tan) := by
            have h1' : Cos * D Tan = Cos + Sin * Tan := by linear_combination h1
            rw [h1']
      _ = Cos ^ 2 + Sin * (Cos * Tan) := by ring
      _ = Cos ^ 2 + Sin ^ 2 := by rw [Cos_mul_Tan]; ring
      _ = 1 := Cos_sq_add_Sin_sq
      _ = Cos ^ 2 + Sin ^ 2 := Cos_sq_add_Sin_sq.symm
      _ = Cos ^ 2 + (Cos * Tan) ^ 2 := by rw [Cos_mul_Tan]
      _ = Cos ^ 2 * (1 + Tan ^ 2) := by ring
  have hc2 : constantCoeff (Cos ^ 2) = 1 := by
    simp [constantCoeff_Cos]
  calc
    D Tan = ((Cos ^ 2)⁻¹ * Cos ^ 2) * D Tan := by rw [ps_inv_mul_cancel hc2, one_mul]
    _ = (Cos ^ 2)⁻¹ * (Cos ^ 2 * D Tan) := by rw [mul_assoc]
    _ = (Cos ^ 2)⁻¹ * (Cos ^ 2 * (1 + Tan ^ 2)) := by rw [h2]
    _ = ((Cos ^ 2)⁻¹ * Cos ^ 2) * (1 + Tan ^ 2) := by rw [← mul_assoc]
    _ = 1 + Tan ^ 2 := by rw [ps_inv_mul_cancel hc2, one_mul]

/-! ### Part 3: Stieltjes array `A n k` and Stieltjes CF for tangent numbers -/

private def A : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => A n k + (k + 1) * (k + 2) * A n (k + 2)

private lemma A_eq_zero_of_lt : ∀ n k, n < k → A n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [A]
      rw [ih k (by omega), ih (k + 2) (by omega)]
      simp

private lemma A_diag : ∀ k, A k k = 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [A, ih, A_eq_zero_of_lt k (k + 2) (by omega), mul_zero, add_zero]

private def hTan (k : ℕ) : PS :=
  C ((k.factorial : ℚ)⁻¹) * Tan ^ k

private lemma D_hTan_succ (k : ℕ) :
    D (hTan (k + 1)) = hTan k + C (((k + 1) * (k + 2) : ℕ) : ℚ) * hTan (k + 2) := by
  unfold hTan
  rw [D_C_mul, D_pow, D_Tan]
  have h1 : C (((k + 1).factorial : ℚ)⁻¹) * C ((k + 1 : ℕ) : ℚ) = C ((k.factorial : ℚ)⁻¹) := by
    rw [← map_mul]
    congr 1
    have hfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [hfac]
    field_simp
  have h2 : C (((k + 1).factorial : ℚ)⁻¹) * C ((k + 1 : ℕ) : ℚ) =
      C (((k + 1) * (k + 2) : ℕ) : ℚ) * C (((k + 2).factorial : ℚ)⁻¹) := by
    rw [← map_mul, ← map_mul]
    congr 1
    have hfac1 : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ k
    have hfac2 : ((k + 2).factorial : ℚ) = ((k + 2 : ℕ) : ℚ) * ((k + 1).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [hfac2, hfac1]
    push_cast
    field_simp
  calc
    C (((k + 1).factorial : ℚ)⁻¹) * (C ((k + 1 : ℕ) : ℚ) * Tan ^ k * (1 + Tan ^ 2))
        = (C (((k + 1).factorial : ℚ)⁻¹) * C ((k + 1 : ℕ) : ℚ)) * Tan ^ k +
          (C (((k + 1).factorial : ℚ)⁻¹) * C ((k + 1 : ℕ) : ℚ)) * Tan ^ (k + 2) := by
            rw [pow_add]; ring
    _ = C ((k.factorial : ℚ)⁻¹) * Tan ^ k +
          C (((k + 1) * (k + 2) : ℕ) : ℚ) * (C (((k + 2).factorial : ℚ)⁻¹) * Tan ^ (k + 2)) := by
            congr 1
            · rw [h1]
            · rw [h2, mul_assoc]

private lemma coeff_hTan_mul_fact :
    ∀ n k, coeff n (hTan k) * (n.factorial : ℚ) = (A n k : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      simp [hTan, A]
    | succ k =>
      simp [hTan, A, coeff_zero_eq_constantCoeff, constantCoeff_Tan]
  | succ n ih =>
    intro k
    have hstep : coeff (n + 1) (hTan k) * ((n + 1).factorial : ℚ) =
        coeff n (D (hTan k)) * (n.factorial : ℚ) := by
      rw [coeff_D]
      have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ n
      rw [hfac]
      ring
    rw [hstep]
    cases k with
    | zero =>
      have h0 : hTan 0 = 1 := by simp [hTan]
      rw [h0, D_one]
      simp [A]
    | succ k =>
      rw [D_hTan_succ, map_add, coeff_C_mul, add_mul, mul_assoc, ih k, ih (k + 2)]
      simp only [A]
      push_cast
      ring

private lemma tangent_eq_A (m : ℕ) : (tangent m : ℚ) = (A (2 * m + 1) 1 : ℚ) := by
  have h := coeff_hTan_mul_fact (2 * m + 1) 1
  have h1 : hTan 1 = Tan := by simp [hTan]
  rw [h1] at h
  have hodd : (2 * m + 1) % 2 = 1 := by omega
  have hne : ((2 * m + 1).factorial : ℚ) ≠ 0 := by positivity
  simp only [Tan, coeff_mk, hodd, ↓reduceIte] at h
  rw [div_mul_cancel₀ _ hne] at h
  exact h

private def H (k : ℕ) : PS :=
  PowerSeries.mk fun m => (A (2 * m + k) k : ℚ)

private lemma H_zero : H 0 = 1 := by
  ext m
  cases m with
  | zero => simp [H, A]
  | succ m =>
    simp only [H, coeff_mk, coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    have h0 : A (2 * (m + 1) + 0) 0 = 0 := by
      rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by omega]
      rfl
    exact_mod_cast h0

private lemma constantCoeff_H (k : ℕ) : constantCoeff (H k) = 1 := by
  simp [H, A_diag]

private lemma coeff_H_one (m : ℕ) : coeff m (H 1) = (tangent m : ℚ) := by
  simp [H, tangent_eq_A]

private lemma H_rec (k : ℕ) :
    H (k + 1) = H k + C (((k + 1) * (k + 2) : ℕ) : ℚ) * X * H (k + 2) := by
  ext m
  cases m with
  | zero =>
    simp [H, A_diag, mul_assoc]
  | succ m =>
    rw [map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    simp only [H, coeff_mk]
    have hidx : 2 * (m + 1) + (k + 1) = (2 * m + k + 2) + 1 := by omega
    have h1 : 2 * (m + 1) + k = 2 * m + k + 2 := by omega
    have h2 : 2 * m + (k + 2) = 2 * m + k + 2 := by omega
    have hA : A ((2 * m + k + 2) + 1) (k + 1) =
        A (2 * m + k + 2) k + (k + 1) * (k + 2) * A (2 * m + k + 2) (k + 2) := rfl
    rw [hidx, hA, h1, h2]
    push_cast
    ring

private def Sst (k : ℕ) : PS := H (k + 1) * (H k)⁻¹
private def Pst (k : ℕ) : PS := H k * (H (k + 1))⁻¹

private lemma constantCoeff_Sst (k : ℕ) : constantCoeff (Sst k) = 1 := by
  simp [Sst, constantCoeff_H]

private lemma constantCoeff_Pst (k : ℕ) : constantCoeff (Pst k) = 1 := by
  simp [Pst, constantCoeff_H]

private lemma Sst_zero : Sst 0 = H 1 := by
  simp [Sst, H_zero]

private lemma Pst_mul_Sst (k : ℕ) : Pst k * Sst k = 1 := by
  unfold Pst Sst
  calc
    H k * (H (k + 1))⁻¹ * (H (k + 1) * (H k)⁻¹)
        = (H k * (H k)⁻¹) * ((H (k + 1))⁻¹ * H (k + 1)) := by ring
    _ = 1 * 1 := by
          rw [ps_mul_inv_cancel (constantCoeff_H k), ps_inv_mul_cancel (constantCoeff_H (k + 1))]
    _ = 1 := one_mul 1

private lemma Pst_rec (k : ℕ) :
    Pst k = 1 - C (((k + 1) * (k + 2) : ℕ) : ℚ) * X * Sst (k + 1) := by
  unfold Pst Sst
  have hrec := H_rec k
  calc
    H k * (H (k + 1))⁻¹
        = (H (k + 1) - C (((k + 1) * (k + 2) : ℕ) : ℚ) * X * H (k + 2)) * (H (k + 1))⁻¹ := by
            congr 1; linear_combination -hrec
    _ = H (k + 1) * (H (k + 1))⁻¹ -
          C (((k + 1) * (k + 2) : ℕ) : ℚ) * X * (H (k + 2) * (H (k + 1))⁻¹) := by ring
    _ = 1 - C (((k + 1) * (k + 2) : ℕ) : ℚ) * X * (H (k + 2) * (H (k + 1))⁻¹) := by
          rw [ps_mul_inv_cancel (constantCoeff_H (k + 1))]

/-! ### Part 4: Binomial transform and exact contraction to Bala's CF -/

private def geom : PS := (1 - X)⁻¹

private lemma constantCoeff_one_sub_X : constantCoeff (1 - X : PS) = 1 := by
  simp

private lemma one_sub_X_mul_geom : (1 - X : PS) * geom = 1 :=
  ps_mul_inv_cancel constantCoeff_one_sub_X

private lemma hasSubst_X_mul_geom : HasSubst (X * geom) := by
  apply HasSubst.of_constantCoeff_zero
  rw [map_mul, mul_eq_zero]
  left
  exact PowerSeries.constantCoeff_X

private lemma coeff_geom (n : ℕ) : coeff n geom = 1 := by
  have hrel : geom = 1 + X * geom := by
    linear_combination one_sub_X_mul_geom
  induction n with
  | zero =>
    have h0 := congr_arg (coeff 0) hrel
    simp [map_add, coeff_zero_eq_constantCoeff, constantCoeff_X] at h0
    rw [coeff_zero_eq_constantCoeff]
    exact h0
  | succ k ih =>
    have hk := congr_arg (coeff (k + 1)) hrel
    simp [map_add, coeff_one, coeff_succ_X_mul] at hk
    rw [hk, ih]

private lemma coeff_geom_mul_pow (j k : ℕ) :
    coeff k (geom * (X * geom) ^ j) = (k.choose j : ℚ) := by
  induction j generalizing k with
  | zero =>
    simp [coeff_geom]
  | succ j ih =>
    have hrel : geom * (X * geom) ^ (j + 1) =
        X * (geom * (X * geom) ^ (j + 1)) + X * (geom * (X * geom) ^ j) := by
      have h1 : (1 - X) * (geom * (X * geom) ^ (j + 1)) = X * (geom * (X * geom) ^ j) := by
        calc
          (1 - X) * (geom * (X * geom) ^ (j + 1))
              = ((1 - X) * geom) * (X * (geom * (X * geom) ^ j)) := by ring
          _ = 1 * (X * (geom * (X * geom) ^ j)) := by rw [one_sub_X_mul_geom]
          _ = X * (geom * (X * geom) ^ j) := one_mul _
      linear_combination h1
    induction k with
    | zero =>
      simp [coeff_zero_eq_constantCoeff, constantCoeff_X]
    | succ k ihk =>
      have hk := congr_arg (coeff (k + 1)) hrel
      simp [map_add, coeff_succ_X_mul] at hk
      rw [hk, ihk, ih k, Nat.choose_succ_succ, Nat.cast_add, add_comm]

private lemma coeff_X_pow_mul_eq_zero {j k : ℕ} (h : k < j) (f : PS) :
    coeff k (X ^ j * f) = 0 := by
  rw [coeff_mul_eq_sum_range]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i < j := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) h
  rw [coeff_X_pow, if_neg (ne_of_lt hi'), zero_mul]

private lemma coeff_binom (f : PS) (n : ℕ) :
    coeff n (geom * subst (X * geom) f) =
      ∑ j ∈ range (n + 1), (n.choose j : ℚ) * coeff j f := by
  rw [coeff_mul_eq_sum_range]
  have hsub : ∀ i ∈ range (n + 1),
      coeff (n - i) (subst (X * geom) f) =
        ∑ j ∈ range (n + 1), coeff j f * coeff (n - i) ((X * geom) ^ j) := by
    intro i _
    have hcs : coeff (n - i) (subst (X * geom) f) =
        ∑ᶠ j : ℕ, coeff j f * coeff (n - i) ((X * geom) ^ j) := by
      simpa [PowerSeries.coeff, smul_eq_mul] using
        PowerSeries.coeff_subst hasSubst_X_mul_geom f (Finsupp.single () (n - i))
    rw [hcs]
    rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
    intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.mem_coe, mem_range]
    by_contra hlt
    have hge : n + 1 ≤ j := Nat.le_of_not_lt hlt
    have hp2 : n - i < j := by omega
    have hz : coeff (n - i) ((X * geom) ^ j) = 0 := by
      rw [mul_pow]
      exact coeff_X_pow_mul_eq_zero hp2 _
    exact hj (by rw [hz, mul_zero])
  calc
    ∑ i ∈ range (n + 1), coeff i geom * coeff (n - i) (subst (X * geom) f)
        = ∑ i ∈ range (n + 1), coeff i geom *
            ∑ j ∈ range (n + 1), coeff j f * coeff (n - i) ((X * geom) ^ j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hsub i hi]
    _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          coeff j f * (coeff i geom * coeff (n - i) ((X * geom) ^ j)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1),
          coeff j f * (coeff i geom * coeff (n - i) ((X * geom) ^ j)) := Finset.sum_comm
    _ = ∑ j ∈ range (n + 1), coeff j f * coeff n (geom * (X * geom) ^ j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum, ← coeff_mul_eq_sum_range]
    _ = ∑ j ∈ range (n + 1), (n.choose j : ℚ) * coeff j f := by
          apply Finset.sum_congr rfl
          intro j _
          rw [coeff_geom_mul_pow, mul_comm]

private def φ : PS →ₐ[ℚ] PS := substAlgHom (R := ℚ) hasSubst_X_mul_geom

private lemma φ_apply (f : PS) : φ f = subst (X * geom) f :=
  congr_fun (PowerSeries.coe_substAlgHom (R := ℚ) hasSubst_X_mul_geom) f

private lemma φ_C (r : ℚ) : φ (C r) = C r := by
  simpa [φ] using (substAlgHom (R := ℚ) hasSubst_X_mul_geom).commutes r

private lemma φ_X : φ X = X * geom := by
  rw [φ_apply, subst_X hasSubst_X_mul_geom]

private lemma constantCoeff_φ (f : PS) : constantCoeff (φ f) = constantCoeff f := by
  rw [φ_apply, ← coeff_zero_eq_constantCoeff]
  have hcs : coeff 0 (subst (X * geom) f) =
      ∑ᶠ j : ℕ, coeff j f * coeff 0 ((X * geom) ^ j) := by
    simpa [PowerSeries.coeff, smul_eq_mul] using
      PowerSeries.coeff_subst hasSubst_X_mul_geom f (Finsupp.single () 0)
  rw [hcs, finsum_eq_single _ 0]
  · simp
  · intro j hj
    have hz : coeff 0 ((X * geom) ^ j) = 0 := by
      rw [mul_pow]
      exact coeff_X_pow_mul_eq_zero (Nat.pos_of_ne_zero hj) _
    rw [hz, mul_zero]

private def P (k : ℕ) : PS := φ (Pst k)
private def Q (k : ℕ) : PS := (1 - X) * P k

private lemma constantCoeff_P (k : ℕ) : constantCoeff (P k) = 1 := by
  rw [P, constantCoeff_φ, constantCoeff_Pst]

private lemma constantCoeff_Q (k : ℕ) : constantCoeff (Q k) = 1 := by
  simp [Q, constantCoeff_P]

private lemma P_mul_φ_Sst (k : ℕ) : P k * φ (Sst k) = 1 := by
  rw [P, ← map_mul, Pst_mul_Sst, map_one]

private lemma Q_inv_eq (k : ℕ) : (Q k)⁻¹ = geom * φ (Sst k) := by
  apply ps_inv_eq_of_mul_eq_one (constantCoeff_Q k)
  unfold Q
  calc
    (1 - X) * P k * (geom * φ (Sst k))
        = ((1 - X) * geom) * (P k * φ (Sst k)) := by ring
    _ = 1 * 1 := by rw [one_sub_X_mul_geom, P_mul_φ_Sst]
    _ = 1 := one_mul 1

private lemma P_rec (k : ℕ) :
    P k = 1 - C (((k + 1) * (k + 2) : ℕ) : ℚ) * X * (Q (k + 1))⁻¹ := by
  have h := congr_arg φ (Pst_rec k)
  simp only [map_sub, map_one, map_mul, φ_C, φ_X] at h
  rw [P, h, Q_inv_eq]
  ring

private lemma P_mul_Q (k : ℕ) :
    P k * Q (k + 1) = Q (k + 1) - C (((k + 1) * (k + 2) : ℕ) : ℚ) * X := by
  calc
    P k * Q (k + 1)
        = (1 - C (((k + 1) * (k + 2) : ℕ) : ℚ) * X * (Q (k + 1))⁻¹) * Q (k + 1) := by
            rw [P_rec]
    _ = Q (k + 1) - C (((k + 1) * (k + 2) : ℕ) : ℚ) * X * ((Q (k + 1))⁻¹ * Q (k + 1)) := by
          ring
    _ = Q (k + 1) - C (((k + 1) * (k + 2) : ℕ) : ℚ) * X := by
          rw [ps_inv_mul_cancel (constantCoeff_Q (k + 1)), mul_one]

private def Tinf (j : ℕ) : PS :=
  if j % 2 = 0 then
    Q (j + 1) - C ((j + 2 : ℕ) : ℚ) * X
  else
    1 - C (c j : ℚ) * X * (Q (j + 2) - C ((j + 3 : ℕ) : ℚ) * X)⁻¹

private lemma Tinf_even (m : ℕ) :
    Tinf (2 * m) = Q (2 * m + 1) - C ((2 * m + 2 : ℕ) : ℚ) * X := by
  have h : (2 * m) % 2 = 0 := by omega
  simp [Tinf, h]

private lemma Tinf_odd (m : ℕ) :
    Tinf (2 * m + 1) = 1 - C (c (2 * m + 1) : ℚ) * X * (Tinf (2 * m + 2))⁻¹ := by
  have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * m + 2) % 2 = 0 := by omega
  simp only [Tinf, h1, h2, ↓reduceIte]

private lemma constantCoeff_Tinf (j : ℕ) : constantCoeff (Tinf j) = 1 := by
  unfold Tinf
  split_ifs
  · simp [constantCoeff_Q]
  · simp [mul_assoc]

private lemma c_even (m : ℕ) : (c (2 * m) : ℚ) = ((2 * m + 3 : ℕ) : ℚ) ^ 2 := by
  unfold c
  have h1 : (2 * m) / 2 = m := by omega
  have h2 : (2 * m) % 2 = 0 := by omega
  rw [h1, h2, Nat.sub_zero]
  push_cast
  ring

private lemma c_odd (m : ℕ) :
    (c (2 * m + 1) : ℚ) = ((2 * m + 2 : ℕ) : ℚ) * ((2 * m + 4 : ℕ) : ℚ) := by
  unfold c
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  rw [h1, h2]
  have hge : 1 ≤ (2 * m + 3) ^ 2 := by nlinarith
  rw [Nat.cast_sub hge]
  push_cast
  ring

private lemma Tinf_rec (j : ℕ) :
    Tinf j = 1 - C (c j : ℚ) * X * (Tinf (j + 1))⁻¹ := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega]
    set a : ℚ := ((2 * m + 2 : ℕ) : ℚ)
    set b : ℚ := ((2 * m + 3 : ℕ) : ℚ)
    set d : ℚ := ((2 * m + 4 : ℕ) : ℚ)
    have hba : b = a + 1 := by simp only [a, b]; push_cast; ring
    have hce : (c (2 * m) : ℚ) = b ^ 2 := c_even m
    have hco : (c (2 * m + 1) : ℚ) = a * d := c_odd m
    have hU2 : Q (2 * m + 3) = Tinf (2 * m + 2) + C d * X := by
      have h := Tinf_even (m + 1)
      rw [show 2 * (m + 1) = 2 * m + 2 by omega] at h
      rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega,
        show 2 * m + 2 + 2 = 2 * m + 4 by omega] at h
      linear_combination -h
    have hT1_mul : Tinf (2 * m + 1) * Tinf (2 * m + 2) = Tinf (2 * m + 2) - C (a * d) * X := by
      rw [Tinf_odd, hco]
      calc
        (1 - C (a * d) * X * (Tinf (2 * m + 2))⁻¹) * Tinf (2 * m + 2)
            = Tinf (2 * m + 2) - C (a * d) * X * ((Tinf (2 * m + 2))⁻¹ * Tinf (2 * m + 2)) := by
              ring
        _ = Tinf (2 * m + 2) - C (a * d) * X := by
              rw [ps_inv_mul_cancel (constantCoeff_Tinf (2 * m + 2)), mul_one]
    have hPQ2 : P (2 * m + 2) * Q (2 * m + 3) = Tinf (2 * m + 1) * Tinf (2 * m + 2) := by
      have h := P_mul_Q (2 * m + 2)
      have hcast : (((2 * m + 2 + 1) * (2 * m + 2 + 2) : ℕ) : ℚ) = b * d := by
        simp only [b, d]; push_cast; ring
      rw [hcast] at h
      rw [h, hU2, hT1_mul]
      have hC : C d - C (b * d) = -C (a * d) := by
        rw [← map_sub, ← map_neg]; congr 1; rw [hba]; ring
      linear_combination X * hC
    have hT0_P : Tinf (2 * m) * P (2 * m + 2) =
        (1 - C b * X) * P (2 * m + 2) - C (a * b) * X := by
      have hP1 := P_mul_Q (2 * m + 1)
      have hcast : (((2 * m + 1 + 1) * (2 * m + 1 + 2) : ℕ) : ℚ) = a * b := by
        simp only [a, b]; push_cast; ring
      rw [hcast] at hP1
      have hQ1 : Q (2 * m + 1) * P (2 * m + 2) =
          (1 - X) * P (2 * m + 2) - C (a * b) * X := by
        have hQ2_def : Q (2 * m + 2) = (1 - X) * P (2 * m + 2) := rfl
        have h1 : (1 - X) * (P (2 * m + 1) * Q (2 * m + 2)) =
            (1 - X) * (Q (2 * m + 2) - C (a * b) * X) := congr_arg ((1 - X) * ·) hP1
        have h2 : (1 - X) * (Q (2 * m + 1) * P (2 * m + 2)) =
            (1 - X) * ((1 - X) * P (2 * m + 2) - C (a * b) * X) := by
          calc
            (1 - X) * (Q (2 * m + 1) * P (2 * m + 2))
                = (1 - X) * (((1 - X) * P (2 * m + 1)) * P (2 * m + 2)) := rfl
            _ = (1 - X) * (P (2 * m + 1) * ((1 - X) * P (2 * m + 2))) := by ring
            _ = (1 - X) * (P (2 * m + 1) * Q (2 * m + 2)) := by rw [← hQ2_def]
            _ = (1 - X) * (Q (2 * m + 2) - C (a * b) * X) := h1
            _ = (1 - X) * ((1 - X) * P (2 * m + 2) - C (a * b) * X) := by rw [hQ2_def]
        calc
          Q (2 * m + 1) * P (2 * m + 2)
              = (geom * (1 - X)) * (Q (2 * m + 1) * P (2 * m + 2)) := by
                  rw [mul_comm geom, one_sub_X_mul_geom, one_mul]
          _ = geom * ((1 - X) * (Q (2 * m + 1) * P (2 * m + 2))) := by rw [mul_assoc]
          _ = geom * ((1 - X) * ((1 - X) * P (2 * m + 2) - C (a * b) * X)) := by rw [h2]
          _ = (geom * (1 - X)) * ((1 - X) * P (2 * m + 2) - C (a * b) * X) := by rw [← mul_assoc]
          _ = (1 - X) * P (2 * m + 2) - C (a * b) * X := by
                rw [mul_comm geom, one_sub_X_mul_geom, one_mul]
      rw [Tinf_even, sub_mul, hQ1]
      have hC : C b = 1 + C a := by
        rw [← map_one C, ← map_add]; congr 1; rw [hba]; ring
      rw [hC]
      ring
    have hmain : Tinf (2 * m) * (Tinf (2 * m + 1) * Tinf (2 * m + 2)) =
        (Tinf (2 * m + 1) - C (b ^ 2) * X) * Tinf (2 * m + 2) := by
      calc
        Tinf (2 * m) * (Tinf (2 * m + 1) * Tinf (2 * m + 2))
            = Tinf (2 * m) * (P (2 * m + 2) * Q (2 * m + 3)) := by rw [hPQ2]
        _ = (Tinf (2 * m) * P (2 * m + 2)) * Q (2 * m + 3) := by ring
        _ = ((1 - C b * X) * P (2 * m + 2) - C (a * b) * X) * Q (2 * m + 3) := by rw [hT0_P]
        _ = (1 - C b * X) * (P (2 * m + 2) * Q (2 * m + 3)) -
              C (a * b) * X * Q (2 * m + 3) := by ring
        _ = (1 - C b * X) * (Tinf (2 * m + 2) - C (a * d) * X) -
              C (a * b) * X * (Tinf (2 * m + 2) + C d * X) := by rw [hPQ2, hT1_mul, hU2]
        _ = (Tinf (2 * m + 2) - C (a * d) * X) -
              (C b + C (a * b)) * X * Tinf (2 * m + 2) +
              (C b * C (a * d) - C (a * b) * C d) * X ^ 2 := by ring
        _ = Tinf (2 * m + 1) * Tinf (2 * m + 2) -
              C (b ^ 2) * X * Tinf (2 * m + 2) + 0 * X ^ 2 := by
            rw [← hT1_mul]
            have hC1 : C b + C (a * b) = C (b ^ 2) := by
              rw [← map_add]; congr 1; rw [hba]; ring
            have hC2 : C b * C (a * d) - C (a * b) * C d = 0 := by
              rw [← map_mul, ← map_mul, ← map_sub]; simp [show b * (a * d) - a * b * d = 0 by ring]
            rw [hC1, hC2]
        _ = (Tinf (2 * m + 1) - C (b ^ 2) * X) * Tinf (2 * m + 2) := by ring
    have hstep : Tinf (2 * m) * Tinf (2 * m + 1) = Tinf (2 * m + 1) - C (b ^ 2) * X := by
      calc
        Tinf (2 * m) * Tinf (2 * m + 1)
            = Tinf (2 * m) * (Tinf (2 * m + 1) * Tinf (2 * m + 2)) * (Tinf (2 * m + 2))⁻¹ := by
                rw [mul_assoc, mul_assoc, ps_mul_inv_cancel (constantCoeff_Tinf (2 * m + 2)),
                  mul_one]
        _ = (Tinf (2 * m + 1) - C (b ^ 2) * X) * Tinf (2 * m + 2) * (Tinf (2 * m + 2))⁻¹ := by
              rw [hmain]
        _ = Tinf (2 * m + 1) - C (b ^ 2) * X := by
              rw [mul_assoc, ps_mul_inv_cancel (constantCoeff_Tinf (2 * m + 2)), mul_one]
    rw [hce]
    calc
      Tinf (2 * m)
          = (Tinf (2 * m) * Tinf (2 * m + 1)) * (Tinf (2 * m + 1))⁻¹ := by
              rw [mul_assoc, ps_mul_inv_cancel (constantCoeff_Tinf (2 * m + 1)), mul_one]
      _ = (Tinf (2 * m + 1) - C (b ^ 2) * X) * (Tinf (2 * m + 1))⁻¹ := by rw [hstep]
      _ = Tinf (2 * m + 1) * (Tinf (2 * m + 1))⁻¹ - C (b ^ 2) * X * (Tinf (2 * m + 1))⁻¹ := by
            ring
      _ = 1 - C (b ^ 2) * X * (Tinf (2 * m + 1))⁻¹ := by
            rw [ps_mul_inv_cancel (constantCoeff_Tinf (2 * m + 1))]
  · exact Tinf_odd m

private def Ginf : PS := geom * (1 + C (2 : ℚ) * X * (Tinf 0)⁻¹)

private lemma Ginf_eq_binom : Ginf = geom * subst (X * geom) (Sst 0) := by
  unfold Ginf
  congr 1
  rw [← φ_apply]
  have hT0 : Tinf 0 = P 0 * Q 1 := by
    have h1 := Tinf_even 0
    have h2 := P_mul_Q 0
    simp only [mul_zero, zero_add, Nat.cast_ofNat] at h1
    simp only [zero_add, one_mul, Nat.cast_ofNat] at h2
    rw [h1, h2]
  have hQ1 : Tinf 0 + C (2 : ℚ) * X = Q 1 := by
    have h1 := Tinf_even 0
    simp only [mul_zero, zero_add, Nat.cast_ofNat] at h1
    linear_combination h1
  have hmul : P 0 * (1 + C (2 : ℚ) * X * (Tinf 0)⁻¹) = 1 := by
    calc
      P 0 * (1 + C (2 : ℚ) * X * (Tinf 0)⁻¹)
          = P 0 * ((Tinf 0 + C (2 : ℚ) * X) * (Tinf 0)⁻¹) := by
              have hinv := ps_mul_inv_cancel (constantCoeff_Tinf 0)
              linear_combination -P 0 * hinv
      _ = (P 0 * Q 1) * (Tinf 0)⁻¹ := by rw [hQ1, mul_assoc]
      _ = Tinf 0 * (Tinf 0)⁻¹ := by rw [← hT0]
      _ = 1 := ps_mul_inv_cancel (constantCoeff_Tinf 0)
  have hinv := P_mul_φ_Sst 0
  calc
    1 + C (2 : ℚ) * X * (Tinf 0)⁻¹
        = (φ (Sst 0) * P 0) * (1 + C (2 : ℚ) * X * (Tinf 0)⁻¹) := by
            rw [mul_comm (φ (Sst 0)), hinv, one_mul]
    _ = φ (Sst 0) * (P 0 * (1 + C (2 : ℚ) * X * (Tinf 0)⁻¹)) := by rw [mul_assoc]
    _ = φ (Sst 0) := by rw [hmul, mul_one]

private lemma coeff_Ginf (n : ℕ) : coeff n Ginf = (a n : ℚ) := by
  rw [Ginf_eq_binom, coeff_binom]
  simp only [a, Nat.cast_sum, Nat.cast_mul, Sst_zero, coeff_H_one]

/-! ### Part 5: Convergence of the depth-`d` truncation `G d` -/

private lemma constantCoeff_T : ∀ d j, constantCoeff (T d j) = 1 := by
  intro d
  induction d with
  | zero => intro j; simp [T]
  | succ d _ => intro j; simp [T, mul_assoc]

private lemma coeff_T_eq_Tinf :
    ∀ d j k, k ≤ d → coeff k (T d j) = coeff k (Tinf j) := by
  intro d
  induction d with
  | zero =>
    intro j k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [coeff_zero_eq_constantCoeff, constantCoeff_T, constantCoeff_Tinf]
  | succ d ih =>
    intro j k hk
    rw [T, Tinf_rec j]
    cases k with
    | zero =>
      simp [mul_assoc]
    | succ k =>
      simp only [map_sub, coeff_one, Nat.succ_ne_zero, ↓reduceIte, mul_assoc,
        coeff_C_mul, coeff_succ_X_mul]
      have hinv := coeff_inv_congr (constantCoeff_T d (j + 1)) (constantCoeff_Tinf (j + 1))
        (fun i hi => ih (j + 1) i hi) k (by omega)
      rw [hinv]

private lemma coeff_G_eq_Ginf (n d : ℕ) (hd : n ≤ d) :
    coeff n (G d) = coeff n Ginf := by
  unfold G Ginf geom
  rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  cases h : n - i with
  | zero =>
    simp [mul_assoc]
  | succ k =>
    simp only [map_add, coeff_one, Nat.succ_ne_zero, ↓reduceIte, mul_assoc,
      coeff_C_mul, coeff_succ_X_mul]
    have hinv := coeff_inv_congr (constantCoeff_T d 0) (constantCoeff_Tinf 0)
      (fun j hj => coeff_T_eq_Tinf d 0 j (le_trans hj hd)) k (by omega)
    rw [hinv]

end

end OMA.S_oeis_a125054_Proof

open OMA.S_oeis_a125054 OMA.S_oeis_a125054_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a125054.main := by
  intro n
  refine ⟨n, fun d hd => ?_⟩
  rw [coeff_G_eq_Ginf n d hd, coeff_Ginf]
