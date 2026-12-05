import OMAStatements.S_mo_431075
import Mathlib

/-!
# A counterexample to the coefficient-count conjecture

Use radix 1024 and take the weights in pairs. The first weight of pair n is
1024^n. The second is the degree of the product so far minus H(n+1), where
H(k) = 100*5^k - k^2*(Im (2+i)^k)^2.

Negative H separates the shifted copies of the product, multiplying its
number of unit coefficients by 1024. Nonnegative H creates an overlap at
the second weight. The radix weights supply all positions at the top of
the old product that this overlap can require, and the shifted constant
term then loses a unit coefficient.

The input weights obey a constant-coefficient recurrence. For the output,
arbitrarily late, arbitrarily long zero blocks of the difference between
the odd count times 1024 and the even count would force an eventual zero
tail if the series were rational. The Gaussian powers give both such
blocks and nonzero differences arbitrarily late.
-/

namespace MO431075

private def gaussianPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (2 * (gaussianPair n).1 - (gaussianPair n).2,
      (gaussianPair n).1 + 2 * (gaussianPair n).2)

def gaussianIm (n : ℕ) : ℤ := (gaussianPair n).2

@[simp] lemma gaussianIm_zero : gaussianIm 0 = 0 := rfl
@[simp] lemma gaussianIm_one : gaussianIm 1 = 1 := rfl

lemma gaussianIm_recurrence (n : ℕ) :
    gaussianIm (n + 2) = 4 * gaussianIm (n + 1) - 5 * gaussianIm n := by
  simp only [gaussianIm, gaussianPair]
  ring

private lemma gaussianIm_not_dvd (n : ℕ) : ¬ 5 ∣ gaussianIm (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    change ¬ 5 ∣ gaussianIm (n + 2)
    intro h
    apply ih
    have h4 := dvd_add h (dvd_mul_right (5 : ℤ) (gaussianIm n))
    rw [gaussianIm_recurrence, sub_add_cancel] at h4
    have h5 := dvd_mul_right (5 : ℤ) (gaussianIm (n + 1))
    have hsub := dvd_sub h5 h4
    have heq : 5 * gaussianIm (n + 1) - 4 * gaussianIm (n + 1) = gaussianIm (n + 1) := by
      ring
    rwa [heq] at hsub

private lemma gaussianIm_ne_zero {n : ℕ} (hn : 0 < n) : gaussianIm n ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro h
  exact gaussianIm_not_dvd k (h ▸ dvd_zero 5)

private def generator : ℂ := ⟨2, 1⟩

private lemma generator_pow (n : ℕ) :
    generator ^ n = ⟨((gaussianPair n).1 : ℝ), (gaussianIm n : ℝ)⟩ := by
  induction n with
  | zero => norm_num [gaussianPair, gaussianIm, Complex.ext_iff]
  | succ n ih =>
    rw [pow_succ, ih]
    apply Complex.ext <;>
      simp only [gaussianIm, gaussianPair, generator, Complex.mul_re, Complex.mul_im,
        Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat] <;> ring

private lemma generator_norm : ‖generator‖ = Real.sqrt 5 := by
  norm_num [Complex.norm_def, Complex.normSq_apply, generator]

private lemma sqrt_five_pow_sq (n : ℕ) : ((Real.sqrt 5) ^ n) ^ 2 = (5 : ℝ) ^ n := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]

lemma gaussianIm_sq_le (n : ℕ) : gaussianIm n ^ 2 ≤ (5 : ℤ) ^ n := by
  have h := Complex.sq_norm_sub_sq_re (generator ^ n)
  rw [norm_pow, generator_norm, sqrt_five_pow_sq, generator_pow] at h
  change (5 : ℝ) ^ n - ((gaussianPair n).1 : ℝ) ^ 2 = (gaussianIm n : ℝ) ^ 2 at h
  exact_mod_cast (show (gaussianIm n : ℝ) ^ 2 ≤ (5 : ℝ) ^ n by
    linarith [sq_nonneg ((gaussianPair n).1 : ℝ)])

private noncomputable def unitPhase : ℂ := generator / (Real.sqrt 5 : ℂ)

private lemma sqrt_five_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

private lemma unitPhase_norm : ‖unitPhase‖ = 1 := by
  rw [unitPhase, norm_div, generator_norm, Complex.norm_of_nonneg sqrt_five_pos.le,
    div_self sqrt_five_pos.ne']

private lemma unitPhase_pow_norm (n : ℕ) : ‖unitPhase ^ n‖ = 1 := by
  rw [norm_pow, unitPhase_norm, one_pow]

private lemma unitPhase_im_pow (n : ℕ) :
    (unitPhase ^ n).im = (gaussianIm n : ℝ) / (Real.sqrt 5) ^ n := by
  rw [unitPhase, div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_im, generator_pow]

private noncomputable def deviation (n : ℕ) : ℝ := |(unitPhase ^ n).im|

private lemma deviation_nonneg (n : ℕ) : 0 ≤ deviation n := abs_nonneg _

private lemma deviation_pos {n : ℕ} (hn : 0 < n) : 0 < deviation n := by
  rw [deviation, unitPhase_im_pow, abs_pos]
  exact div_ne_zero (by exact_mod_cast gaussianIm_ne_zero hn)
    (pow_ne_zero _ sqrt_five_pos.ne')

def imbalance (n : ℕ) : ℤ := 100 * 5 ^ n - (n : ℤ) ^ 2 * gaussianIm n ^ 2

private lemma imbalance_nonneg_iff (n : ℕ) :
    0 ≤ imbalance n ↔ (n : ℝ) * deviation n ≤ 10 := by
  have hs : 0 < Real.sqrt 5 ^ n := pow_pos sqrt_five_pos _
  have hc : ((imbalance n : ℤ) : ℝ) =
      (Real.sqrt 5 ^ n) ^ 2 * (100 - ((n : ℝ) * deviation n) ^ 2) := by
    rw [deviation, unitPhase_im_pow, mul_pow, sq_abs, div_pow, imbalance]
    push_cast
    rw [← sqrt_five_pow_sq]
    field_simp
  rw [← Int.cast_nonneg_iff (R := ℝ), hc, mul_nonneg_iff_of_pos_left (pow_pos hs _),
    sub_nonneg]
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num]
  exact sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) (deviation_nonneg n)) (by norm_num)

private lemma deviation_lower_bound (L : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 0 < d → d ≤ L → ε ≤ deviation d := by
  induction L with
  | zero => exact ⟨1, zero_lt_one, fun _ h hd => False.elim (by omega)⟩
  | succ L ih =>
    obtain ⟨ε, hε, h⟩ := ih
    refine ⟨min ε (deviation (L + 1)), lt_min hε (deviation_pos (Nat.succ_pos L)), ?_⟩
    intro d hd hdL
    by_cases hd' : d ≤ L
    · exact (min_le_left _ _).trans (h d hd hd')
    · have he : d = L + 1 := by omega
      subst d
      exact min_le_right _ _

private lemma unitPhase_im_pow_eq_sin (k : ℕ) :
    (unitPhase ^ k).im = Real.sin ((k : ℝ) * unitPhase.arg) := by
  have h : Complex.exp ((unitPhase.arg : ℂ) * Complex.I) = unitPhase := by
    simpa [unitPhase_norm] using Complex.norm_mul_exp_arg_mul_I unitPhase
  calc
    (unitPhase ^ k).im =
        (Complex.exp ((k : ℂ) * ((unitPhase.arg : ℂ) * Complex.I))).im := by
      rw [Complex.exp_nat_mul, h]
    _ = Real.sin ((k : ℝ) * unitPhase.arg) := by
      rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.exp_ofReal_mul_I_im]

private lemma deviation_le_approx (k : ℕ) (a : ℤ) :
    deviation k ≤ Real.pi * |(k : ℝ) * (unitPhase.arg / Real.pi) - (a : ℝ)| := by
  let x : ℝ := Real.pi * ((k : ℝ) * (unitPhase.arg / Real.pi) - (a : ℝ))
  have hx : x + (a : ℝ) * Real.pi = (k : ℝ) * unitPhase.arg := by
    dsimp [x]
    field_simp [Real.pi_ne_zero]
    ring
  rw [deviation, unitPhase_im_pow_eq_sin, ← hx, Real.sin_add_int_mul_pi,
    abs_mul, abs_neg_one_zpow, one_mul]
  exact Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos Real.pi_pos])

private lemma dirichlet_deviation (Q : ℕ) (hQ : 0 < Q) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Q ∧ deviation k ≤ Real.pi / ((Q : ℝ) + 1) := by
  obtain ⟨k, hk, hkQ, ha⟩ :=
    Real.exists_nat_abs_mul_sub_round_le (unitPhase.arg / Real.pi) hQ
  refine ⟨k, hk, hkQ, ?_⟩
  calc
    deviation k ≤ _ := deviation_le_approx k _
    _ ≤ Real.pi * (1 / ((Q : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left ha Real.pi_pos.le
    _ = Real.pi / ((Q : ℝ) + 1) := by ring

lemma imbalance_unbounded (N : ℕ) : ∃ n ≥ N, 0 ≤ imbalance n := by
  obtain ⟨ε, hε, hsmall⟩ := deviation_lower_bound N
  obtain ⟨Q, hQ⟩ := exists_nat_gt (Real.pi / ε)
  have hQpos : 0 < Q := by
    exact_mod_cast (div_pos Real.pi_pos hε).trans hQ
  have hbound : Real.pi / ((Q : ℝ) + 1) < ε := by
    apply (div_lt_iff₀ (by positivity)).2
    have h : Real.pi < (Q : ℝ) * ε := (div_lt_iff₀ hε).1 hQ
    nlinarith
  obtain ⟨k, hk, hkQ, hdev⟩ := dirichlet_deviation Q hQpos
  refine ⟨k, ?_, (imbalance_nonneg_iff k).2 ?_⟩
  · by_contra! h
    exact (not_lt_of_ge (hsmall k hk h.le)) (hdev.trans_lt hbound)
  · have hq : 0 < (Q : ℝ) + 1 := by positivity
    have hkp : (k : ℝ) ≤ (Q : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hkQ
    calc
      (k : ℝ) * deviation k ≤ ((Q : ℝ) + 1) * deviation k :=
        mul_le_mul_of_nonneg_right hkp (deviation_nonneg k)
      _ ≤ Real.pi := by
        rw [mul_comm]
        exact (le_div_iff₀ hq).1 hdev
      _ ≤ 10 := by linarith [Real.pi_lt_four]

private lemma deviation_add_gap (n d : ℕ) : deviation d ≤ deviation n + deviation (n + d) := by
  have hconj : starRingEnd ℂ (unitPhase ^ n) * unitPhase ^ n = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, unitPhase_pow_norm]
    norm_num
  have heq : starRingEnd ℂ (unitPhase ^ n) * unitPhase ^ (n + d) = unitPhase ^ d := by
    rw [pow_add, ← mul_assoc, hconj, one_mul]
  have hreal (k : ℕ) : |(unitPhase ^ k).re| ≤ 1 := by
    simpa only [unitPhase_pow_norm] using Complex.abs_re_le_norm (unitPhase ^ k)
  calc
    deviation d = |(unitPhase ^ n).re * (unitPhase ^ (n + d)).im -
        (unitPhase ^ n).im * (unitPhase ^ (n + d)).re| := by
      rw [deviation, ← heq, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      congr 1
      ring
    _ ≤ _ := abs_sub _ _
    _ = |(unitPhase ^ n).re| * deviation (n + d) +
        deviation n * |(unitPhase ^ (n + d)).re| := by simp only [deviation, abs_mul]
    _ ≤ deviation n + deviation (n + d) := by
      simpa only [one_mul, mul_one, add_comm] using
        add_le_add (mul_le_mul_of_nonneg_right (hreal n) (deviation_nonneg (n + d)))
          (mul_le_mul_of_nonneg_left (hreal (n + d)) (deviation_nonneg n))

lemma imbalance_negative_block (N L : ℕ) :
    ∃ n ≥ N, ∀ j < L, imbalance (n + j) < 0 := by
  obtain ⟨ε, hε, hsmall⟩ := deviation_lower_bound L
  obtain ⟨Q, hQ⟩ := exists_nat_gt (20 / ε)
  obtain ⟨k, hk, hpos⟩ := imbalance_unbounded (max N Q)
  refine ⟨k + 1, by omega, ?_⟩
  intro j hj
  have hd : j + 1 ≤ L := by omega
  rw [show k + 1 + j = k + (j + 1) by omega]
  by_contra! hpos'
  have hk' : (Q : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show Q ≤ k by omega)
  have hsum := mul_le_mul_of_nonneg_left
    ((hsmall (j + 1) (Nat.succ_pos j) hd).trans (deviation_add_gap k (j + 1)))
    (Nat.cast_nonneg k)
  have hn := (imbalance_nonneg_iff k).1 hpos
  have hnd := (imbalance_nonneg_iff (k + (j + 1))).1 hpos'
  have hlast : (k : ℝ) * deviation (k + (j + 1)) ≤ 10 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right k (j + 1))
      (deviation_nonneg _)).trans hnd
  have hq' : 20 < (Q : ℝ) * ε := (div_lt_iff₀ hε).1 hQ
  have hkε := hq'.trans_le (mul_le_mul_of_nonneg_right hk' hε.le)
  linarith only [hsum, hn, hlast, hkε]

end MO431075

namespace OMA.S_mo_431075

open Polynomial Finset

noncomputable def digitFactor (r a : ℕ) : Polynomial ℕ :=
  ∑ j ∈ range (r + 1), X ^ (j * a)

theorem partialProduct_succ_digit (G : ℕ → ℕ) (r n : ℕ) :
    partialProduct G r (n + 1) = partialProduct G r n * digitFactor r (G (n + 1)) := by
  exact Finset.prod_range_succ _ _

private theorem coeff_mul_digit (p : Polynomial ℕ) (r a e : ℕ) :
    (p * digitFactor r a).coeff e =
      ∑ j ∈ range (r + 1), if j * a ≤ e then p.coeff (e - j * a) else 0 := by
  rw [digitFactor, mul_sum]
  change Polynomial.lcoeff ℕ e (∑ j ∈ range (r + 1), p * X ^ (j * a)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_mul_X_pow']

theorem coeff_digit_le (p : Polynomial ℕ) {r a j e : ℕ} (hj : j ≤ r) :
    p.coeff e ≤ (p * digitFactor r a).coeff (e + j * a) := by
  rw [coeff_mul_digit]
  have h := Finset.single_le_sum
    (f := fun i : ℕ => if i * a ≤ e + j * a then p.coeff (e + j * a - i * a) else 0)
    (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega : j < r + 1))
  simpa using h

theorem degBound_mul_digit {p : Polynomial ℕ} {d r a : ℕ}
    (hp : ∀ e > d, p.coeff e = 0) :
    ∀ e > d + r * a, (p * digitFactor r a).coeff e = 0 := by
  intro e he
  rw [coeff_mul_digit]
  apply Finset.sum_eq_zero
  intro j hj
  have hja : j * a ≤ r * a := Nat.mul_le_mul_right a (by
    have := mem_range.mp hj
    omega)
  split
  · exact hp _ (by omega)
  · rfl

theorem constCoeff_mul_digit {p : Polynomial ℕ} {r a : ℕ} (ha : 0 < a) :
    (p * digitFactor r a).coeff 0 = p.coeff 0 := by
  rw [coeff_mul_digit, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have : 0 < j * a := Nat.mul_pos (Nat.pos_of_ne_zero hj) ha
    simp [not_le.mpr this]
  · simp

def unitExponents (p : Polynomial ℕ) : Finset ℕ :=
  p.support.filter fun e => p.coeff e = 1

private theorem mem_unitExponents {p : Polynomial ℕ} {e : ℕ} :
    e ∈ unitExponents p ↔ p.coeff e = 1 := by
  simp only [unitExponents, mem_filter, mem_support_iff]
  exact ⟨And.right, fun h => ⟨by omega, h⟩⟩

private def shiftedUnits (p : Polynomial ℕ) (a j : ℕ) : Finset ℕ :=
  (unitExponents p).image fun e => e + j * a

private def allShiftedUnits (p : Polynomial ℕ) (r a : ℕ) : Finset ℕ :=
  (range (r + 1)).biUnion (shiftedUnits p a)

private theorem mem_shiftedUnits {p : Polynomial ℕ} {a j e : ℕ} :
    e ∈ shiftedUnits p a j ↔ ∃ x, p.coeff x = 1 ∧ x + j * a = e := by
  simp [shiftedUnits, mem_unitExponents]

private theorem mem_allShiftedUnits {p : Polynomial ℕ} {r a e : ℕ} :
    e ∈ allShiftedUnits p r a ↔
      ∃ j ≤ r, ∃ x, p.coeff x = 1 ∧ x + j * a = e := by
  simp only [allShiftedUnits, mem_biUnion, mem_range, mem_shiftedUnits]
  simp only [Nat.lt_succ_iff]

private theorem exists_eq_one_of_sum_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, f i = 1 := by
  classical
  by_contra! none
  have hz : ∀ i ∈ s, f i = 0 := by
    intro i hi
    have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi
    rw [h] at hle
    have hne := none i hi
    omega
  rw [Finset.sum_eq_zero hz] at h
  omega

private theorem unitExponents_subset (p : Polynomial ℕ) (r a : ℕ) :
    unitExponents (p * digitFactor r a) ⊆ allShiftedUnits p r a := by
  intro e he
  rw [mem_unitExponents, coeff_mul_digit] at he
  obtain ⟨j, hj, h⟩ := exists_eq_one_of_sum_eq_one _ _ he
  rw [mem_range, Nat.lt_succ_iff] at hj
  split at h
  · rename_i hja
    exact mem_allShiftedUnits.mpr ⟨j, hj, e - j * a, h, by omega⟩
  · omega

private theorem shiftedUnits_card_le (p : Polynomial ℕ) (r a : ℕ) :
    (allShiftedUnits p r a).card ≤ (r + 1) * (unitExponents p).card := by
  classical
  calc
    _ ≤ ∑ j ∈ range (r + 1), (shiftedUnits p a j).card := Finset.card_biUnion_le
    _ = _ := by
      simp [shiftedUnits, Finset.card_image_of_injective _ (add_left_injective _)]

theorem unitCount_eq_mul_when_disjoint {p : Polynomial ℕ} {d r a : ℕ}
    (bound : ∀ e > d, p.coeff e = 0) (ha : d < a) :
    (unitExponents (p * digitFactor r a)).card = (r + 1) * (unitExponents p).card := by
  classical
  have sep : ∀ {x y i j : ℕ}, x ≤ d → y ≤ d → x + i * a = y + j * a → i = j := by
    intro x y i j hx hy eq
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hmul := Nat.mul_le_mul_right a (show i + 1 ≤ j by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rfl
    · have hmul := Nat.mul_le_mul_right a (show j + 1 ≤ i by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have fromShift : allShiftedUnits p r a ⊆ unitExponents (p * digitFactor r a) := by
    intro e he
    obtain ⟨j, hj, x, hx, rfl⟩ := mem_allShiftedUnits.mp he
    have hxd : x ≤ d := by
      by_contra! h
      rw [bound x h] at hx
      omega
    rw [mem_unitExponents, coeff_mul_digit, Finset.sum_eq_single j]
    · simpa [show j * a ≤ x + j * a by omega] using hx
    · intro i hi hij
      split
      · rename_i hie
        apply bound
        by_contra! hd
        exact hij (sep hd hxd (by omega))
      · rfl
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  rw [Finset.Subset.antisymm (unitExponents_subset p r a) fromShift, allShiftedUnits,
    Finset.card_biUnion]
  · simp [shiftedUnits, Finset.card_image_of_injective _ (add_left_injective _)]
  · intro i hi j hj hij
    change Disjoint (shiftedUnits p a i) (shiftedUnits p a j)
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, hx, hxe⟩ := mem_shiftedUnits.mp he
    obtain ⟨y, hy, hye⟩ := mem_shiftedUnits.mp he'
    have hxd : x ≤ d := by
      by_contra! h
      rw [bound x h] at hx
      omega
    have hyd : y ≤ d := by
      by_contra! h
      rw [bound y h] at hy
      omega
    exact hij (sep hxd hyd (hxe.trans hye.symm))

theorem unitCount_lt_mul_when_overlap {p : Polynomial ℕ} {r a : ℕ}
    (hr : 0 < r) (hp : p.coeff 0 = 1) (ha : 0 < p.coeff a) :
    (unitExponents (p * digitFactor r a)).card < (r + 1) * (unitExponents p).card := by
  classical
  have inShift : a ∈ allShiftedUnits p r a :=
    mem_allShiftedUnits.mpr ⟨1, by omega, 0, hp, by simp⟩
  have notUnit : a ∉ unitExponents (p * digitFactor r a) := by
    intro h
    rw [mem_unitExponents, coeff_mul_digit] at h
    let f : ℕ → ℕ := fun i => if i * a ≤ a then p.coeff (a - i * a) else 0
    have hle : ∑ i ∈ ({0, 1} : Finset ℕ), f i ≤ ∑ i ∈ range (r + 1), f i :=
      Finset.sum_le_sum_of_subset (by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact mem_range.mpr (by omega))
    change ∑ i ∈ range (r + 1), f i = 1 at h
    rw [h] at hle
    norm_num [f, hp] at hle
    omega
  have proper : unitExponents (p * digitFactor r a) ⊂ allShiftedUnits p r a := by
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨unitExponents_subset p r a, fun heq => notUnit (heq ▸ inShift)⟩
  exact (Finset.card_lt_card proper).trans_le (shiftedUnits_card_le p r a)

/-- A polynomial contains every exponent within `width - 1` of its top exponent. -/
def HasTopInterval (p : Polynomial ℕ) (d width : ℕ) : Prop :=
  width ≤ d + 1 ∧ ∀ t < width, 0 < p.coeff (d - t)

/-- The base-`r+1` digit factor expands a top interval by the full radix. -/
theorem topInterval_expand {p : Polynomial ℕ} {d r a : ℕ}
    (ha : 0 < a) (h : HasTopInterval p d a) :
    HasTopInterval (p * digitFactor r a) (d + r * a) ((r + 1) * a) := by
  rcases h with ⟨hda, hpos⟩
  rw [HasTopInterval, Nat.add_mul, Nat.one_mul]
  refine ⟨by omega, ?_⟩
  intro t ht
  have hq : t / a ≤ r := by
    have hh : t < (r + 1) * a := by
      rw [Nat.add_mul, Nat.one_mul]
      exact ht
    have := (Nat.div_lt_iff_lt_mul ha).mpr hh
    omega
  have hm := Nat.mod_lt t ha
  have hmod := Nat.mod_add_div t a
  have hmul := Nat.sub_mul r (t / a) a
  rw [Nat.mul_comm a (t / a)] at hmod
  have hmle := Nat.mul_le_mul_right a hq
  have he : d + r * a - t = (d - t % a) + (r - t / a) * a := by omega
  rw [he]
  exact (hpos (t % a) hm).trans_le (coeff_digit_le p (Nat.sub_le _ _))

theorem topInterval_shift {p : Polynomial ℕ} {d r a width : ℕ}
    (h : HasTopInterval p d width) :
    HasTopInterval (p * digitFactor r a) (d + r * a) width := by
  refine ⟨by have := h.1; omega, ?_⟩
  intro t ht
  have he : d + r * a - t = (d - t) + r * a := by
    have := h.1
    omega
  rw [he]
  exact (h.2 t ht).trans_le (coeff_digit_le p (le_refl _))

end OMA.S_mo_431075

namespace OMA.S_mo_431075

open Filter Polynomial

/-- The accumulated degree after `n` pairs of factors. -/
def pairDegree (h : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let d := pairDegree h n + 1023 * 1024 ^ n
    d + 1023 * ((d : ℤ) - h (n + 1)).toNat

def oddDegree (h : ℕ → ℤ) (n : ℕ) : ℕ :=
  pairDegree h n + 1023 * 1024 ^ n

def secondExponent (h : ℕ → ℤ) (n : ℕ) : ℕ :=
  ((oddDegree h n : ℤ) - h (n + 1)).toNat

def exponents (h : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if m % 2 = 0 then 1024 ^ (m / 2) else secondExponent h (m / 2)

theorem exponents_odd (h : ℕ → ℤ) (n : ℕ) :
    exponents h (2 * n + 1) = 1024 ^ n := by
  rw [exponents]
  simp [show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega]

theorem exponents_even (h : ℕ → ℤ) (n : ℕ) :
    exponents h (2 * n + 2) = secondExponent h n := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, exponents]
  simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

theorem pairDegree_succ (h : ℕ → ℤ) (n : ℕ) :
    pairDegree h (n + 1) = oddDegree h n + 1023 * secondExponent h n := rfl

theorem secondExponent_cast (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (n : ℕ) :
    (secondExponent h n : ℤ) = (oddDegree h n : ℤ) - h (n + 1) := by
  unfold secondExponent
  apply Int.toNat_of_nonneg
  have hbound := upper n
  have hprev : 0 ≤ (pairDegree h n : ℤ) := Int.natCast_nonneg _
  have hpow : 0 ≤ (1024 : ℤ)^n := by positivity
  unfold oddDegree
  push_cast
  linarith

theorem secondExponent_at_least (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (n : ℕ) :
    1024^n ≤ secondExponent h n := by
  have hcast := secondExponent_cast h upper n
  have hn : ((1024^n : ℕ) : ℤ) ≤ (secondExponent h n : ℤ) := by
    rw [hcast]
    have hbound := upper n
    have hprev : 0 ≤ (pairDegree h n : ℤ) := Int.natCast_nonneg _
    have hpow : 0 ≤ (1024 : ℤ)^n := by positivity
    unfold oddDegree
    push_cast
    linarith
  exact_mod_cast hn

theorem exponents_lower (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (m : ℕ) :
    1024^(m / 2) ≤ exponents h (m + 1) := by
  rw [exponents]
  split
  · rfl
  · exact secondExponent_at_least h upper _

theorem exponents_pos (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) :
    ∀ n, 0 < n → 0 < exponents h n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (pow_pos (by decide : 0 < (1024 : ℕ)) _).trans_le (exponents_lower h upper m)

theorem exponents_tendsto (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) :
    Tendsto (exponents h) atTop atTop := by
  refine tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨2*b+1, ?_⟩
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have lower := exponents_lower h upper n
  have hb : b ≤ n / 2 := by omega
  have hx : n / 2 ≤ (1024 : ℕ)^(n / 2) := by
    generalize n / 2 = x
    induction x with
    | zero => simp
    | succ x ih =>
      rw [pow_succ]
      have hp : 0 < (1024 : ℕ)^x := by positivity
      omega
  exact hb.trans (hx.trans lower)

theorem secondExponent_recurrence (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (n : ℕ) :
    (secondExponent h (n + 1) : ℤ) =
      1024 * (secondExponent h n : ℤ) +
        1023 * (1024 : ℤ)^(n + 1) + h (n + 1) - h (n + 2) := by
  have hold := secondExponent_cast h upper n
  rw [secondExponent_cast h upper (n + 1)]
  unfold oddDegree
  rw [pairDegree_succ]
  push_cast
  linarith

private def Good (p : Polynomial ℕ) (d w : ℕ) : Prop :=
  p.coeff 0 = 1 ∧ (∀ e > d, p.coeff e = 0) ∧ HasTopInterval p d w

private theorem parityProducts (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (n : ℕ) :
    Good (partialProduct (exponents h) 1023 (2 * n)) (pairDegree h n) (1024^n) ∧
      Good (partialProduct (exponents h) 1023 (2 * n + 1))
        (oddDegree h n) (1024^(n + 1)) := by
  have expand (i : ℕ)
      (he : Good (partialProduct (exponents h) 1023 (2 * i)) (pairDegree h i) (1024^i)) :
      Good (partialProduct (exponents h) 1023 (2 * i + 1))
        (oddDegree h i) (1024^(i + 1)) := by
    rw [partialProduct_succ_digit, exponents_odd]
    have hp : 0 < (1024 : ℕ)^i := by positivity
    refine ⟨(constCoeff_mul_digit hp).trans he.1, degBound_mul_digit he.2.1, ?_⟩
    rw [pow_succ']
    exact topInterval_expand hp he.2.2
  induction n with
  | zero =>
    have h₀ : Good (partialProduct (exponents h) 1023 (2 * 0)) (pairDegree h 0) (1024^0) := by
      change Good 1 0 1
      refine ⟨by simp, fun e he => ?_, by simp [HasTopInterval]⟩
      rw [Polynomial.coeff_one, if_neg (by omega)]
    exact ⟨h₀, expand 0 h₀⟩
  | succ n ih =>
    have he : Good (partialProduct (exponents h) 1023 (2 * (n+1)))
        (pairDegree h (n+1)) (1024^(n+1)) := by
      rw [show 2 * (n + 1) = (2*n+1) + 1 by omega, partialProduct_succ_digit]
      rw [show 2*n+1+1 = 2*n+2 by omega, exponents_even, pairDegree_succ]
      have hpos := exponents_pos h upper (2*n+2) (by omega)
      rw [exponents_even] at hpos
      exact ⟨(constCoeff_mul_digit hpos).trans ih.2.1,
        degBound_mul_digit ih.2.2.1, topInterval_shift ih.2.2.2⟩
    exact ⟨he, expand (n+1) he⟩

theorem output_gap_zero_iff (h : ℕ → ℤ)
    (upper : ∀ n, h (n + 1) ≤ 505 * (1024 : ℤ)^n) (n : ℕ) :
    (1024 : ℚ) * (coefficientCount (exponents h) 1023 1 (2*n+1) : ℚ) -
      (coefficientCount (exponents h) 1023 1 (2*n+2) : ℚ) = 0 ↔ h (n + 1) < 0 := by
  let p := partialProduct (exponents h) 1023 (2*n+1)
  let a := secondExponent h n
  have hn := (parityProducts h upper n).2
  have ha := secondExponent_cast h upper n
  change (a : ℤ) = (oddDegree h n : ℤ) - h (n + 1) at ha
  have hrw : partialProduct (exponents h) 1023 (2*n+2) = p * digitFactor 1023 a := by
    rw [show 2*n+2 = (2*n+1)+1 by omega, partialProduct_succ_digit]
    rw [show 2*n+1+1 = 2*n+2 by omega, exponents_even]
  unfold coefficientCount
  rw [hrw]
  change (1024 : ℚ) * ((unitExponents p).card : ℚ) -
    ((unitExponents (p * digitFactor 1023 a)).card : ℚ) = 0 ↔ _
  by_cases hh : h (n + 1) < 0
  · have da : oddDegree h n < a := by omega
    have heq := unitCount_eq_mul_when_disjoint (r := 1023) hn.2.1 da
    simp only [Nat.reduceAdd] at heq
    change (unitExponents (p * digitFactor 1023 a)).card = 1024 * (unitExponents p).card at heq
    rw [heq]
    push_cast
    simp [hh]
  · have nonneg : 0 ≤ h (n + 1) := by omega
    have htop : (h (n+1)).toNat < 1024^(n+1) := by
      have hp : 0 < (1024 : ℤ)^n := by positivity
      have hcast := Int.toNat_of_nonneg nonneg
      have hu := upper n
      have ht : ((h (n+1)).toNat : ℤ) < ((1024^(n+1) : ℕ) : ℤ) := by
        rw [hcast]
        push_cast
        rw [pow_succ]
        linarith
      exact_mod_cast ht
    have eqa : a = oddDegree h n - (h (n+1)).toNat := by
      have := Int.toNat_of_nonneg nonneg
      omega
    have hcoeff : 0 < p.coeff a := by rw [eqa]; exact hn.2.2.2 _ htop
    have hlt := unitCount_lt_mul_when_overlap (r := 1023) (by decide) hn.1 hcoeff
    have hlt' : ((unitExponents (p * digitFactor 1023 a)).card : ℚ) <
        (1024 : ℚ) * ((unitExponents p).card : ℚ) := by
      exact_mod_cast hlt
    exact iff_of_false (by linarith) hh

end OMA.S_mo_431075

namespace OMA.S_mo_431075

open MO431075
open Finset

theorem imbalance_upper (n : ℕ) : imbalance (n + 1) ≤ 505 * (1024 : ℤ)^n := by
  have hpow : (5 : ℤ)^n ≤ (1024 : ℤ)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hp : 0 ≤ (1024 : ℤ)^n := by positivity
  have hsq : 0 ≤ ((n + 1 : ℕ) : ℤ)^2 * gaussianIm (n + 1)^2 := by positivity
  unfold imbalance
  rw [pow_succ]
  linarith

/-- The polynomial is `((T-5)*(T^2-6*T+25))^3`. -/
private theorem imbalance_annihilated (n : ℕ) :
    -1953125 * imbalance n + 2578125 * imbalance (n + 1) - 1650000 * imbalance (n + 2) + 667000 * imbalance (n + 3) - 186450 * imbalance (n + 4) + 37290 * imbalance (n + 5) - 5336 * imbalance (n + 6) + 528 * imbalance (n + 7) - 33 * imbalance (n + 8) + imbalance (n + 9) = 0 := by
  have h2 : gaussianIm (n + 2) = (4) * gaussianIm (n + 1) + (-5) * gaussianIm n := by
    rw [show n + 2 = n + 2 by omega, gaussianIm_recurrence]
    ring
  have h3 : gaussianIm (n + 3) = (11) * gaussianIm (n + 1) + (-20) * gaussianIm n := by
    rw [show n + 3 = (n + 1) + 2 by omega, gaussianIm_recurrence]
    change 4 * gaussianIm (n + 2) - 5 * gaussianIm (n + 1) = _
    rw [h2]
    ring
  have h4 : gaussianIm (n + 4) = (24) * gaussianIm (n + 1) + (-55) * gaussianIm n := by
    rw [show n + 4 = (n + 2) + 2 by omega, gaussianIm_recurrence]
    change 4 * gaussianIm (n + 3) - 5 * gaussianIm (n + 2) = _
    rw [h3, h2]
    ring
  have h5 : gaussianIm (n + 5) = (41) * gaussianIm (n + 1) + (-120) * gaussianIm n := by
    rw [show n + 5 = (n + 3) + 2 by omega, gaussianIm_recurrence]
    change 4 * gaussianIm (n + 4) - 5 * gaussianIm (n + 3) = _
    rw [h4, h3]
    ring
  have h6 : gaussianIm (n + 6) = (44) * gaussianIm (n + 1) + (-205) * gaussianIm n := by
    rw [show n + 6 = (n + 4) + 2 by omega, gaussianIm_recurrence]
    change 4 * gaussianIm (n + 5) - 5 * gaussianIm (n + 4) = _
    rw [h5, h4]
    ring
  have h7 : gaussianIm (n + 7) = (-29) * gaussianIm (n + 1) + (-220) * gaussianIm n := by
    rw [show n + 7 = (n + 5) + 2 by omega, gaussianIm_recurrence]
    change 4 * gaussianIm (n + 6) - 5 * gaussianIm (n + 5) = _
    rw [h6, h5]
    ring
  have h8 : gaussianIm (n + 8) = (-336) * gaussianIm (n + 1) + (145) * gaussianIm n := by
    rw [show n + 8 = (n + 6) + 2 by omega, gaussianIm_recurrence]
    change 4 * gaussianIm (n + 7) - 5 * gaussianIm (n + 6) = _
    rw [h7, h6]
    ring
  have h9 : gaussianIm (n + 9) = (-1199) * gaussianIm (n + 1) + (1680) * gaussianIm n := by
    rw [show n + 9 = (n + 7) + 2 by omega, gaussianIm_recurrence]
    change 4 * gaussianIm (n + 8) - 5 * gaussianIm (n + 7) = _
    rw [h8, h7]
    ring
  unfold imbalance
  rw [h9, h8, h7, h6, h5, h4, h3, h2]
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

private theorem second_residual (n : ℕ) :
    (secondExponent imbalance (n+2) : ℤ) -
      2048 * (secondExponent imbalance (n+1) : ℤ) +
      1048576 * (secondExponent imbalance n : ℤ) =
        1025 * imbalance (n+2) - imbalance (n+3) - 1024 * imbalance (n+1) := by
  have h₀ := secondExponent_recurrence imbalance imbalance_upper n
  have h₁ := secondExponent_recurrence imbalance imbalance_upper (n + 1)
  rw [pow_succ (1024 : ℤ) (n + 1)] at h₁
  linear_combination h₁ - 1024 * h₀

/-- The additional factor of `(T-1024)^2` eliminates the first-order
recursion and the powers of the radix in its forcing term. -/
private theorem second_annihilated (n : ℕ) :
    -2048000000000 * (secondExponent imbalance n : ℤ) + 2707360000000 * (secondExponent imbalance (n + 1) : ℤ) - 1735432353125 * (secondExponent imbalance (n + 2) : ℤ) + 702781970125 * (secondExponent imbalance (n + 3) : ℤ) - 196874661200 * (secondExponent imbalance (n + 4) : ℤ) + 39483915640 * (secondExponent imbalance (n + 5) : ℤ) - 5671757906 * (secondExponent imbalance (n + 6) : ℤ) + 564613546 * (secondExponent imbalance (n + 7) : ℤ) - 35689688 * (secondExponent imbalance (n + 8) : ℤ) + 1116688 * (secondExponent imbalance (n + 9) : ℤ) - 2081 * (secondExponent imbalance (n + 10) : ℤ) + (secondExponent imbalance (n + 11) : ℤ) = 0 := by
  linear_combination -1953125 * second_residual n + 2578125 * second_residual (n + 1) - 1650000 * second_residual (n + 2) + 667000 * second_residual (n + 3) - 186450 * second_residual (n + 4) + 37290 * second_residual (n + 5) - 5336 * second_residual (n + 6) + 528 * second_residual (n + 7) - 33 * second_residual (n + 8) + second_residual (n + 9) +
    1025 * imbalance_annihilated (n+2) - imbalance_annihilated (n+3) -
    1024 * imbalance_annihilated (n+1)

private theorem first_annihilated (n : ℕ) :
    -2048000000000 * (1024 : ℤ)^n + 2707360000000 * (1024 : ℤ)^(n + 1) - 1735432353125 * (1024 : ℤ)^(n + 2) + 702781970125 * (1024 : ℤ)^(n + 3) - 196874661200 * (1024 : ℤ)^(n + 4) + 39483915640 * (1024 : ℤ)^(n + 5) - 5671757906 * (1024 : ℤ)^(n + 6) + 564613546 * (1024 : ℤ)^(n + 7) - 35689688 * (1024 : ℤ)^(n + 8) + 1116688 * (1024 : ℤ)^(n + 9) - 2081 * (1024 : ℤ)^(n + 10) + (1024 : ℤ)^(n + 11) = 0 := by
  simp only [pow_add]
  ring

private def recurrenceCoefficients : Fin 12 → ℤ :=
  ![-2048000000000, 2707360000000, -1735432353125, 702781970125, -196874661200, 39483915640, -5671757906, 564613546, -35689688, 1116688, -2081, 1]

private theorem exponents_annihilated (n : ℕ) (hn : 0 < n) :
    ∑ j : Fin 12, recurrenceCoefficients j * (exponents imbalance (n + 2 * j.val) : ℤ) = 0 := by
  let m := (n-1)/2
  have he : n = 2*m+1 ∨ n = 2*m+2 := by dsimp [m]; omega
  rcases he with he | he
  · rw [he]
    have odd (j : Fin 12) :
        exponents imbalance (2*m+1+2*j.val) = 1024^(m+j.val) := by
      rw [show 2*m+1+2*j.val = 2*(m+j.val)+1 by omega, exponents_odd]
    simp only [odd, Nat.cast_pow, Nat.cast_ofNat, recurrenceCoefficients, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_succ, Fin.val_zero,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    linear_combination first_annihilated m
  · rw [he]
    have even (j : Fin 12) :
        exponents imbalance (2*m+2+2*j.val) = secondExponent imbalance (m+j.val) := by
      rw [show 2*m+2+2*j.val = 2*(m+j.val)+2 by omega, exponents_even]
    simp only [even, recurrenceCoefficients, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_succ, Fin.val_zero,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    linear_combination second_annihilated m

open Polynomial

private noncomputable def inputDenominator : Polynomial ℚ :=
  ∑ j : Fin 12, Polynomial.monomial (2 * (11 - j.val)) (recurrenceCoefficients j : ℚ)

private theorem inputDenominator_const : inputDenominator.coeff 0 ≠ 0 := by
  unfold inputDenominator
  change Polynomial.lcoeff ℚ 0
    (∑ j : Fin 12, Polynomial.monomial (2 * (11 - j.val)) (recurrenceCoefficients j : ℚ)) ≠ 0
  rw [map_sum, Finset.sum_eq_single (11 : Fin 12)]
  · norm_num [Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
      show recurrenceCoefficients (11 : Fin 12) = 1 by decide]
  · intro j _ hj
    have hj' : j.val ≠ 11 := fun h => hj (Fin.ext (by simpa using h))
    have hlt := j.isLt
    have hpos : 2 * (11 - j.val) ≠ 0 := by omega
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hpos]
  · simp

noncomputable def inputSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (exponents imbalance n : ℚ))

private theorem inputProduct_coeff (n : ℕ) (hn : 23 ≤ n) :
    PowerSeries.coeff n ((inputDenominator : PowerSeries ℚ) * inputSeries) = 0 := by
  have hsum : (inputDenominator : PowerSeries ℚ) =
      ∑ j : Fin 12, PowerSeries.monomial (2*(11-j.val)) (recurrenceCoefficients j : ℚ) := by
    unfold inputDenominator
    change (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
      (∑ j : Fin 12, Polynomial.monomial (2*(11-j.val)) (recurrenceCoefficients j : ℚ)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Polynomial.coe_monomial _ _
  rw [hsum, Finset.sum_mul, map_sum]
  have hm (j : Fin 12) : PowerSeries.coeff n
      (PowerSeries.monomial (2 * (11-j.val)) (recurrenceCoefficients j : ℚ) * inputSeries) =
      (recurrenceCoefficients j : ℚ) * (exponents imbalance ((n-22) + 2*j.val) : ℚ) := by
    have jlt := j.isLt
    have hle : 2 * (11-j.val) ≤ n := by omega
    rw [← Polynomial.coe_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      mul_assoc, mul_comm (_ ^ _) inputSeries,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', if_pos hle,
      inputSeries, PowerSeries.coeff_mk]
    rw [show n - 2 * (11 - j.val) = (n - 22) + 2 * j.val by omega]
  simp only [hm]
  exact_mod_cast exponents_annihilated (n-22) (by omega)

theorem inputSeries_rational : IsRational inputSeries := by
  classical
  let t := (inputDenominator : PowerSeries ℚ) * inputSeries
  refine ⟨PowerSeries.trunc 23 t, inputDenominator, inputDenominator_const, ?_⟩
  change t = (PowerSeries.trunc 23 t : PowerSeries ℚ)
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split
  · rfl
  · rename_i h
    exact inputProduct_coeff n (by omega)

end OMA.S_mo_431075

namespace MO431075Recurrence

open OMA.S_mo_431075 (IsRational)
open scoped BigOperators

private theorem coeff_reflect (p : Polynomial ℚ) (n : ℕ) :
    (p.comp (-Polynomial.X)).coeff n = p.coeff n * (-1 : ℚ) ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial k a =>
    have hx : (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X := by simp
    have hpow : (-Polynomial.X : Polynomial ℚ) ^ k =
        Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ k := by
      rw [hx, mul_pow, map_pow]
    rw [Polynomial.monomial_comp, hpow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial]
    by_cases h : k = n <;> simp [Polynomial.coeff_monomial, h]

private theorem mul_mk_coeff (q : Polynomial ℚ) (f : ℕ → ℚ) {n : ℕ}
    (hn : q.natDegree ≤ n) :
    PowerSeries.coeff n ((q : PowerSeries ℚ) * PowerSeries.mk f) =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * f (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro i hi hnot
  have hdeg : q.natDegree < i := by
    simp only [Finset.mem_range, not_lt] at hnot
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]

/-- The rational denominator can be made even by multiplying by its reflection at zero.
This gives an eventual homogeneous recurrence for a linear combination of the odd and even
decimations. A zero block of the recurrence's order then forces an identically zero tail. -/
theorem eventuallyZeroOfZeroBlocks (f : ℕ → ℚ) (c : ℚ)
    (hf : IsRational (PowerSeries.mk f))
    (hblocks : ∀ d B : ℕ, ∃ m : ℕ, B ≤ m ∧
      ∀ j < d, c * f (2 * (m + j) + 1) - f (2 * (m + j) + 2) = 0) :
    ∃ M : ℕ, ∀ n ≥ M, c * f (2 * n + 1) - f (2 * n + 2) = 0 := by
  obtain ⟨p, q, hq, heq⟩ := hf
  let w := q * q.comp (-Polynomial.X)
  let v := q.comp (-Polynomial.X) * p
  let d := w.natDegree
  let B := d + v.natDegree + 1
  let g (n : ℕ) := c * f (2 * n + 1) - f (2 * n + 2)
  have h0 : w.coeff 0 ≠ 0 := by
    simpa [w, Polynomial.mul_coeff_zero, coeff_reflect] using mul_ne_zero hq hq
  have hreflect : w.comp (-Polynomial.X) = w := by
    unfold w
    rw [Polynomial.mul_comp_neg_X, Polynomial.comp_neg_X_comp_neg_X, mul_comm]
  have hodd (i : ℕ) (hi : Odd i) : w.coeff i = 0 := by
    have h := congrArg (fun q : Polynomial ℚ => q.coeff i) hreflect
    change (w.comp (-Polynomial.X)).coeff i = w.coeff i at h
    rw [coeff_reflect, hi.neg_one_pow, mul_neg_one] at h
    linarith
  have hseries : (w : PowerSeries ℚ) * PowerSeries.mk f = (v : PowerSeries ℚ) := by
    unfold w v
    rw [mul_comm q, Polynomial.coe_mul, mul_assoc, heq, Polynomial.coe_mul]
  have hsum (n : ℕ) (hd : d ≤ n) (hn : v.natDegree < n) :
      ∑ i ∈ Finset.range (d + 1), w.coeff i * f (n - i) = 0 := by
    rw [← mul_mk_coeff w f hd, hseries, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt hn]
  have hforce (n : ℕ) (hn : B ≤ n)
      (hprev : ∀ j, 0 < j → j ≤ d → g (n - j) = 0) : g n = 0 := by
    have hd : d ≤ n := by dsimp [B] at hn; omega
    have hv : v.natDegree < n := by dsimp [B] at hn; omega
    have hrec :
        ∑ i ∈ Finset.range (d + 1), w.coeff i *
          (c * f (2 * n + 1 - i) - f (2 * n + 2 - i)) = 0 := by
      calc
        _ = c * (∑ i ∈ Finset.range (d + 1), w.coeff i * f (2 * n + 1 - i)) -
              ∑ i ∈ Finset.range (d + 1), w.coeff i * f (2 * n + 2 - i) := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = 0 := by
          rw [hsum (2 * n + 1) (by omega) (by omega),
            hsum (2 * n + 2) (by omega) (by omega), mul_zero, sub_self]
    rw [Finset.sum_eq_single 0] at hrec
    · simpa [g, h0] using hrec
    · intro i hi hi0
      have hi_le : i ≤ d := by simpa using hi
      by_cases he : Even i
      · obtain ⟨j, hj⟩ := he
        have he1 : 2 * n + 1 - i = 2 * (n - j) + 1 := by omega
        have he2 : 2 * n + 2 - i = 2 * (n - j) + 2 := by omega
        rw [he1, he2]
        change w.coeff i * g (n - j) = 0
        rw [hprev j (by omega) (by omega), mul_zero]
      · rw [hodd i (Nat.not_even_iff_odd.mp he), zero_mul]
    · simp
  obtain ⟨m, hm, hblock⟩ := hblocks d B
  refine ⟨m, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hmn
    by_cases hnd : n < m + d
    · have h := hblock (n - m) (by omega)
      rwa [Nat.add_sub_of_le hmn] at h
    · apply hforce n (hm.trans hmn)
      intro j hj0 hjd
      exact ih (n - j) (by omega) (by omega)

end MO431075Recurrence

open OMA.S_mo_431075

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431075.main) := by
  intro claim
  let G := exponents MO431075.imbalance
  have hG : IsRational (PowerSeries.mk (fun n => if n = 0 then 0 else (G n : ℚ))) := by
    have h : PowerSeries.mk (fun n => if n = 0 then 0 else (G n : ℚ)) = inputSeries := by
      apply PowerSeries.ext
      intro n
      rw [inputSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      cases n with
      | zero => simp [G, exponents]
      | succ n => simp [G]
    exact h.symm ▸ inputSeries_rational
  let f : ℕ → ℚ := fun n => (coefficientCount G 1023 1 n : ℚ)
  have hf : IsRational (PowerSeries.mk f) :=
    claim G (exponents_pos _ imbalance_upper) (exponents_tendsto _ imbalance_upper) hG
      1023 1 (by decide) (by decide)
  have gap (n : ℕ) :
      1024 * f (2*n+1) - f (2*n+2) = 0 ↔ MO431075.imbalance (n+1) < 0 :=
    output_gap_zero_iff _ imbalance_upper n
  obtain ⟨M, tail⟩ := MO431075Recurrence.eventuallyZeroOfZeroBlocks f 1024 hf (by
    intro d B
    obtain ⟨m, hm, run⟩ := MO431075.imbalance_negative_block (B+1) d
    refine ⟨m-1, by omega, fun j hj => (gap _).mpr ?_⟩
    rw [show m - 1 + j + 1 = m + j by omega]
    exact run j hj)
  obtain ⟨n, hn, hsgn⟩ := MO431075.imbalance_unbounded (M+1)
  have hneg := (gap (n-1)).mp (tail (n-1) (by omega))
  rw [show n - 1 + 1 = n by omega] at hneg
  exact (not_lt_of_ge hsgn) hneg
