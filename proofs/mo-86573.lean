import OMAStatements.S_mo_86573

open scoped BigOperators
open Polynomial

namespace OMA.Mo86573

private lemma isIntegral_of_ofReal {r : ℝ} (h : IsIntegral ℤ (r : ℂ)) : IsIntegral ℤ r := by
  rcases h with ⟨P, hP_monic, hP_eval⟩
  refine ⟨P, hP_monic, ?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  have hmap : ((Polynomial.eval₂ (algebraMap ℤ ℝ) r P : ℝ) : ℂ) =
      Polynomial.eval₂ (algebraMap ℤ ℂ) (r : ℂ) P := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    push_cast
    rfl
  rw [hmap]
  exact hP_eval

private lemma odd_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Odd p :=
  hp.odd_of_ne_two hp2

private lemma zeta_pow_p {p : ℕ} (hp : p.Prime) :
    (Complex.exp (2 * Real.pi * Complex.I / p)) ^ p = 1 := by
  rw [← Complex.exp_nat_mul]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have harg : (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I := by
    field_simp [hp0]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma isIntegral_zeta {p : ℕ} (hp : p.Prime) :
    IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / p)) := by
  refine ⟨X ^ p - 1, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
  · simp [zeta_pow_p hp]

private lemma isIntegral_I : IsIntegral ℤ (Complex.I : ℂ) := by
  refine ⟨X ^ 2 + 1, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_add_C 1 (by decide : (2 : ℕ) ≠ 0)
  · simp

private lemma isIntegral_sqrt_nat (p : ℕ) : IsIntegral ℤ ((Real.sqrt p : ℝ) : ℂ) := by
  refine ⟨X ^ 2 - C (p : ℤ), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C (p : ℤ) (by decide : (2 : ℕ) ≠ 0)
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, eq_intCast, Int.cast_natCast]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    simp

private lemma geom_alt_sum (z : ℂ) :
    ∀ n : ℕ, (z + 1) * ∑ r ∈ Finset.range n, (-z) ^ r = 1 - (-z) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_alt_sum z n]
    ring

private lemma pow_sub_one_factor {z : ℂ} (hz : IsIntegral ℤ z) :
    ∀ t : ℕ, ∃ q : ℂ, IsIntegral ℤ q ∧ z ^ t - 1 = (z - 1) * q
  | 0 => ⟨0, isIntegral_zero, by simp⟩
  | t + 1 => by
    rcases pow_sub_one_factor hz t with ⟨q, hq, hqt⟩
    refine ⟨z * q + 1, (hz.mul hq).add isIntegral_one, ?_⟩
    have hstep : z ^ (t + 1) - 1 = z * (z ^ t - 1) + (z - 1) := by ring
    rw [hstep, hqt]
    ring

private lemma eta_eq_neg_zeta_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Complex.exp (Real.pi * Complex.I / p) =
      - (Complex.exp (2 * Real.pi * Complex.I / p)) ^ ((p + 1) / 2) := by
  have hodd := odd_of_prime_ne_two hp hp2
  have h2k : 2 * ((p + 1) / 2) = p + 1 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [← Complex.exp_nat_mul]
  have harg : (((p + 1) / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / p) =
      Real.pi * Complex.I + Real.pi * Complex.I / p := by
    have h2kc : (2 : ℂ) * (((p + 1) / 2 : ℕ) : ℂ) = (p : ℂ) + 1 := by
      exact_mod_cast h2k
    field_simp [hp0]
    rw [mul_comm]
    exact h2kc
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma eta_inv_eq_neg_zeta_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Complex.exp (-(Real.pi * Complex.I / p)) =
      - (Complex.exp (2 * Real.pi * Complex.I / p)) ^ ((p - 1) / 2) := by
  have hodd := odd_of_prime_ne_two hp hp2
  have hsum : (p - 1) / 2 + (p + 1) / 2 = p := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have hmul :
      (- (Complex.exp (2 * Real.pi * Complex.I / p)) ^ ((p - 1) / 2)) *
        Complex.exp (Real.pi * Complex.I / p) = 1 := by
    rw [eta_eq_neg_zeta_pow hp hp2]
    have h1 :
        (- (Complex.exp (2 * Real.pi * Complex.I / p)) ^ ((p - 1) / 2)) *
          (- (Complex.exp (2 * Real.pi * Complex.I / p)) ^ ((p + 1) / 2)) =
        (Complex.exp (2 * Real.pi * Complex.I / p)) ^ ((p - 1) / 2 + (p + 1) / 2) := by
      rw [pow_add]
      ring
    rw [h1, hsum, zeta_pow_p hp]
  have hmul2 :
      Complex.exp (-(Real.pi * Complex.I / p)) * Complex.exp (Real.pi * Complex.I / p) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hmul2.trans hmul.symm)

private lemma zeta_sub_one_pow_p_div_p_integral {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ W : ℂ, IsIntegral ℤ W ∧
      (Complex.exp (2 * Real.pi * Complex.I / p) - 1) ^ p = (p : ℂ) * W := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ_int : IsIntegral ℤ ζ := isIntegral_zeta hp
  have hζp : ζ ^ p = 1 := zeta_pow_p hp
  have hodd := odd_of_prime_ne_two hp hp2
  have hneg1p : (-1 : ℂ) ^ p = -1 := hodd.neg_one_pow
  have hexp :
      (ζ - 1) ^ p = ∑ r ∈ Finset.range (p + 1), ζ ^ r * (-1) ^ (p - r) * (p.choose r : ℂ) := by
    rw [sub_eq_add_neg, add_pow]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, hζp] at hexp
  have hsplit : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
  rw [hsplit, Finset.sum_range_succ'] at hexp
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one] at hexp
  rw [← hsplit, hneg1p] at hexp
  have hcancel :
      (∑ k ∈ Finset.range (p - 1),
        ζ ^ (k + 1) * (-1) ^ (p - (k + 1)) * (p.choose (k + 1) : ℂ)) + -1 + 1 =
      ∑ k ∈ Finset.range (p - 1),
        ζ ^ (k + 1) * (-1) ^ (p - (k + 1)) * (p.choose (k + 1) : ℂ) := by ring
  rw [hcancel] at hexp
  refine ⟨∑ k ∈ Finset.range (p - 1),
    ζ ^ (k + 1) * (-1) ^ (p - (k + 1)) * ((p.choose (k + 1) / p : ℕ) : ℂ), ?_, ?_⟩
  · refine IsIntegral.sum _ fun k _ => ?_
    exact ((hζ_int.pow _).mul (isIntegral_one.neg.pow _)).mul (isIntegral_natCast _)
  · rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < p - 1 := Finset.mem_range.mp hk
    have hdvd : p ∣ p.choose (k + 1) :=
      hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega)
    have hch : (p.choose (k + 1) : ℂ) = (p : ℂ) * ((p.choose (k + 1) / p : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    rw [hch]
    ring

private lemma two_mul_x0_decomp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b c : ℕ → ℤ) :
    ∃ A B : ℂ, IsIntegral ℤ A ∧ IsIntegral ℤ B ∧
      ((2 * OMA.S_mo_86573.x0 p a b c : ℝ) : ℂ) =
        A * ((Real.sqrt p : ℝ) : ℂ) + B * (Complex.exp (2 * Real.pi * Complex.I / p) - 1) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  set η : ℂ := Complex.exp (Real.pi * Complex.I / p)
  set ηi : ℂ := Complex.exp (-(Real.pi * Complex.I / p))
  have hζ_int : IsIntegral ℤ ζ := isIntegral_zeta hp
  have hI_int : IsIntegral ℤ (Complex.I : ℂ) := isIntegral_I
  have hζp : ζ ^ p = 1 := zeta_pow_p hp
  have hodd := odd_of_prime_ne_two hp hp2
  have hη : η = -ζ ^ ((p + 1) / 2) := eta_eq_neg_zeta_pow hp hp2
  have hηi : ηi = -ζ ^ ((p - 1) / 2) := eta_inv_eq_neg_zeta_pow hp hp2
  have hterm : ∀ j : ℕ, ∃ Aj Bj : ℂ, IsIntegral ℤ Aj ∧ IsIntegral ℤ Bj ∧
      (2 : ℂ) * ((a j : ℂ) * ((Real.sqrt p : ℝ) : ℂ) * Complex.cos ((j : ℂ) * Real.pi / p) +
        (b j : ℂ) * Complex.sin ((j : ℂ) * Real.pi / p) +
        (c j : ℂ) * Complex.tan ((j : ℂ) * Real.pi / p)) =
      Aj * ((Real.sqrt p : ℝ) : ℂ) + Bj * (ζ - 1) := by
    intro j
    set θ : ℂ := (j : ℂ) * Real.pi / p
    have hθ_pos : Complex.exp (θ * Complex.I) = η ^ j := by
      rw [← Complex.exp_nat_mul]
      congr 1
      dsimp only [θ]
      ring
    have hθ_neg : Complex.exp (-θ * Complex.I) = ηi ^ j := by
      rw [← Complex.exp_nat_mul]
      congr 1
      dsimp only [θ]
      ring
    have hcos : 2 * Complex.cos θ = η ^ j + ηi ^ j := by
      rw [Complex.cos, hθ_pos, hθ_neg]
      ring
    have hsin : 2 * Complex.sin θ = (ηi ^ j - η ^ j) * Complex.I := by
      rw [Complex.sin, hθ_pos, hθ_neg]
      ring
    have hAj_int : IsIntegral ℤ ((a j : ℂ) * (η ^ j + ηi ^ j)) := by
      rw [hη, hηi]
      exact (isIntegral_intCast _).mul
        ((((hζ_int.pow _).neg).pow _).add (((hζ_int.pow _).neg).pow _))
    rcases pow_sub_one_factor hζ_int (j * ((p - 1) / 2)) with ⟨q1, hq1_int, hq1⟩
    rcases pow_sub_one_factor hζ_int (j * ((p + 1) / 2)) with ⟨q2, hq2_int, hq2⟩
    have hsin_fac : 2 * Complex.sin θ =
        (((-1 : ℂ) ^ j * (q1 - q2)) * Complex.I) * (ζ - 1) := by
      rw [hsin, hη, hηi]
      have hpow1 : (-ζ ^ ((p - 1) / 2)) ^ j = (-1 : ℂ) ^ j * ζ ^ (j * ((p - 1) / 2)) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm ((p - 1) / 2) j]
      have hpow2 : (-ζ ^ ((p + 1) / 2)) ^ j = (-1 : ℂ) ^ j * ζ ^ (j * ((p + 1) / 2)) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm ((p + 1) / 2) j]
      rw [hpow1, hpow2]
      have hdiff :
          (-1 : ℂ) ^ j * ζ ^ (j * ((p - 1) / 2)) - (-1 : ℂ) ^ j * ζ ^ (j * ((p + 1) / 2)) =
          (-1 : ℂ) ^ j * ((ζ ^ (j * ((p - 1) / 2)) - 1) - (ζ ^ (j * ((p + 1) / 2)) - 1)) := by
        ring
      rw [hdiff, hq1, hq2]
      ring
    have hη_mul : η * ηi = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hη_sq : η ^ 2 = ζ := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hη2j : (η ^ j) ^ 2 = ζ ^ j := by
      rw [← pow_mul, mul_comm, pow_mul, hη_sq]
    have hηi_mul : η ^ j * ηi ^ j = 1 := by
      rw [← mul_pow, hη_mul, one_pow]
    have hzj_pow_p : (ζ ^ j) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζp, one_pow]
    have hzj_alt : (ζ ^ j + 1) * ∑ r ∈ Finset.range p, (-(ζ ^ j)) ^ r = 2 := by
      rw [geom_alt_sum (ζ ^ j) p]
      have hneg : (-(ζ ^ j)) ^ p = -1 := by
        rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow, hzj_pow_p, mul_one]
      rw [hneg]
      ring
    have hzj_ne : ζ ^ j + 1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hzj_alt
      norm_num at hzj_alt
    have hcos_ne : Complex.cos θ ≠ 0 := by
      intro hc
      have h0 : η ^ j + ηi ^ j = 0 := by
        rw [← hcos, hc, mul_zero]
      have h1 : η ^ j * (η ^ j + ηi ^ j) = 0 := by rw [h0, mul_zero]
      have h2 : η ^ j * (η ^ j + ηi ^ j) = ζ ^ j + 1 := by
        rw [mul_add, ← sq, hη2j, hηi_mul]
      exact hzj_ne (h2.symm.trans h1)
    rcases pow_sub_one_factor hζ_int j with ⟨q3, hq3_int, hq3⟩
    have htan_fac : 2 * Complex.tan θ =
        ((-q3 * Complex.I) * ∑ r ∈ Finset.range p, (-(ζ ^ j)) ^ r) * (ζ - 1) := by
      rw [Complex.tan_eq_sin_div_cos]
      have hmul_cos :
          2 * (Complex.sin θ / Complex.cos θ) * (2 * Complex.cos θ) = 2 * (2 * Complex.sin θ) := by
        field_simp [hcos_ne]
      have hlhs :
          η ^ j * (2 * Complex.cos θ) = ζ ^ j + 1 := by
        rw [hcos, mul_add, ← sq, hη2j, hηi_mul]
      have hrhs :
          η ^ j * (2 * Complex.sin θ) = -(ζ ^ j - 1) * Complex.I := by
        rw [hsin]
        have hstep : η ^ j * ((ηi ^ j - η ^ j) * Complex.I) =
            (η ^ j * ηi ^ j - (η ^ j) ^ 2) * Complex.I := by ring
        rw [hstep, hηi_mul, hη2j]
        ring
      have hkey : (ζ ^ j + 1) * (2 * (Complex.sin θ / Complex.cos θ)) =
          2 * (-(ζ ^ j - 1) * Complex.I) := by
        rw [← hlhs, ← hrhs]
        have hstep : η ^ j * (2 * Complex.cos θ) * (2 * (Complex.sin θ / Complex.cos θ)) =
            η ^ j * (2 * (Complex.sin θ / Complex.cos θ) * (2 * Complex.cos θ)) := by ring
        rw [hstep, hmul_cos]
        ring
      apply mul_left_cancel₀ hzj_ne
      rw [hkey]
      calc
        2 * (-(ζ ^ j - 1) * Complex.I)
            = ((ζ ^ j + 1) * ∑ r ∈ Finset.range p, (-(ζ ^ j)) ^ r) *
                (-(ζ ^ j - 1) * Complex.I) := by rw [hzj_alt]
        _ = (ζ ^ j + 1) * (((-q3 * Complex.I) *
              ∑ r ∈ Finset.range p, (-(ζ ^ j)) ^ r) * (ζ - 1)) := by
            rw [hq3]
            ring
    refine ⟨(a j : ℂ) * (η ^ j + ηi ^ j),
      (b j : ℂ) * (((-1 : ℂ) ^ j * (q1 - q2)) * Complex.I) +
        (c j : ℂ) * ((-q3 * Complex.I) * ∑ r ∈ Finset.range p, (-(ζ ^ j)) ^ r),
      hAj_int, ?_, ?_⟩
    · refine ((isIntegral_intCast _).mul
        (((isIntegral_one.neg.pow _).mul (hq1_int.sub hq2_int)).mul hI_int)).add ?_
      refine (isIntegral_intCast _).mul ((hq3_int.neg.mul hI_int).mul ?_)
      exact IsIntegral.sum _ fun r _ => ((hζ_int.pow j).neg).pow r
    · have h1 :
          (2 : ℂ) * ((a j : ℂ) * ((Real.sqrt p : ℝ) : ℂ) * Complex.cos θ +
            (b j : ℂ) * Complex.sin θ + (c j : ℂ) * Complex.tan θ) =
          (a j : ℂ) * (2 * Complex.cos θ) * ((Real.sqrt p : ℝ) : ℂ) +
            (b j : ℂ) * (2 * Complex.sin θ) + (c j : ℂ) * (2 * Complex.tan θ) := by ring
      rw [h1, hcos, hsin_fac, htan_fac]
      ring
  choose Aj Bj hAj_int hBj_int hAjBj using hterm
  refine ⟨∑ j ∈ Finset.range p, Aj j, ∑ j ∈ Finset.range p, Bj j,
    IsIntegral.sum _ fun j _ => hAj_int j,
    IsIntegral.sum _ fun j _ => hBj_int j, ?_⟩
  rw [OMA.S_mo_86573.x0]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hAjBj j

private lemma isIntegral_two_mul_x0_and_pow_div_p
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b c : ℕ → ℤ) :
    IsIntegral ℤ (2 * OMA.S_mo_86573.x0 p a b c) ∧
      IsIntegral ℤ ((2 * OMA.S_mo_86573.x0 p a b c) ^ (p + 1) / (p : ℝ)) := by
  rcases two_mul_x0_decomp hp hp2 a b c with ⟨A, B, hA, hB, hy⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ_int : IsIntegral ℤ ζ := isIntegral_zeta hp
  have hsp_int : IsIntegral ℤ ((Real.sqrt p : ℝ) : ℂ) := isIntegral_sqrt_nat p
  have hy_int_C : IsIntegral ℤ ((2 * OMA.S_mo_86573.x0 p a b c : ℝ) : ℂ) := by
    rw [hy]
    exact (hA.mul hsp_int).add (hB.mul (hζ_int.sub isIntegral_one))
  refine ⟨isIntegral_of_ofReal hy_int_C, ?_⟩
  apply isIntegral_of_ofReal
  rcases zeta_sub_one_pow_p_div_p_integral hp hp2 with ⟨W, hW_int, hW⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsqp : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hpow :
      (((2 * OMA.S_mo_86573.x0 p a b c) ^ (p + 1) / (p : ℝ) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (p + 2),
        if 2 ≤ k then
          A ^ k * ((Real.sqrt p : ℝ) : ℂ) ^ (k - 2) *
            (B * (ζ - 1)) ^ (p + 1 - k) * ((p + 1).choose k : ℂ)
        else
          (A * ((Real.sqrt p : ℝ) : ℂ)) ^ k * B ^ (p + 1 - k) *
            W * (ζ - 1) ^ (1 - k) * ((p + 1).choose k : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, hy, add_pow]
    apply mul_left_cancel₀ hp0
    rw [mul_div_cancel₀ _ hp0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with h2
    · have hk_eq : k = 2 + (k - 2) := (Nat.add_sub_cancel' h2).symm
      have hsp_k : ((Real.sqrt p : ℝ) : ℂ) ^ k = (p : ℂ) * ((Real.sqrt p : ℝ) : ℂ) ^ (k - 2) := by
        conv_lhs => rw [hk_eq]
        rw [pow_add, hsqp]
      rw [mul_pow, hsp_k]
      ring
    · have hk_lt : k ≤ 1 := by omega
      have hsub : p + 1 - k = p + (1 - k) := by omega
      have hz_k : (ζ - 1) ^ (p + 1 - k) = (p : ℂ) * W * (ζ - 1) ^ (1 - k) := by
        rw [hsub, pow_add]
        have hW' : (ζ - 1) ^ p = (p : ℂ) * W := hW
        rw [hW']
      rw [mul_pow B (ζ - 1), hz_k]
      ring
  rw [hpow]
  refine IsIntegral.sum _ fun k _ => ?_
  split_ifs
  · exact (((hA.pow _).mul (hsp_int.pow _)).mul ((hB.mul (hζ_int.sub isIntegral_one)).pow _)).mul
      (isIntegral_natCast _)
  · exact (((((hA.mul hsp_int).pow _).mul (hB.pow _)).mul hW_int).mul
      ((hζ_int.sub isIntegral_one).pow _)).mul (isIntegral_natCast _)

private lemma monic_dvd_X_pow_eq {K : Type*} [Field K] :
    ∀ (N : ℕ) (q : Polynomial K), q.Monic → q ∣ X ^ N → q = X ^ q.natDegree
  | 0, q, hqm, hdvd => by
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqm
      (Nat.eq_zero_of_le_zero (by
        have h1 : (1 : Polynomial K) ≠ 0 := one_ne_zero
        have hle := Polynomial.natDegree_le_of_dvd hdvd h1
        simpa using hle))
    simp [hq1]
  | N + 1, q, hqm, ⟨r, hr⟩ => by
    have hX_prime : Prime (X : Polynomial K) := Polynomial.prime_X
    have hX_dvd : (X : Polynomial K) ∣ q * r := by
      rw [← hr, pow_succ']
      exact dvd_mul_right X (X ^ N)
    rcases hX_prime.dvd_or_dvd hX_dvd with ⟨q', hq'⟩ | ⟨r', hr'⟩
    · have hqr : q' * r = X ^ N := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero : (X : Polynomial K) ≠ 0)
        calc
          X * (q' * r) = (X * q') * r := by ring
          _ = q * r := by rw [← hq']
          _ = X ^ (N + 1) := hr.symm
          _ = X * X ^ N := pow_succ' X N
      have hq'm : q'.Monic := by
        have hX_m : (X : Polynomial K).Monic := Polynomial.monic_X
        have hlc : (X * q').leadingCoeff = 1 := by rw [← hq']; exact hqm
        rw [Polynomial.leadingCoeff_mul, hX_m.leadingCoeff, one_mul] at hlc
        exact hlc
      have ih := monic_dvd_X_pow_eq N q' hq'm ⟨r, hqr.symm⟩
      have hdeg : q.natDegree = q'.natDegree + 1 := by
        rw [hq', Polynomial.natDegree_X_mul hq'm.ne_zero]
      rw [hdeg, pow_succ', hq']
      exact congrArg (X * ·) ih
    · have hqr : q * r' = X ^ N := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero : (X : Polynomial K) ≠ 0)
        calc
          X * (q * r') = q * (X * r') := by ring
          _ = q * r := by rw [← hr']
          _ = X ^ (N + 1) := hr.symm
          _ = X * X ^ N := pow_succ' X N
      exact monic_dvd_X_pow_eq N q hqm ⟨r', hqr.symm⟩

private lemma minpoly_coeffs_dvd_p {p : ℕ} (hp : p.Prime) {y : ℝ}
    (hy : IsIntegral ℤ y) (hz : IsIntegral ℤ (y ^ (p + 1) / (p : ℝ))) :
    ∀ i < (minpoly ℤ y).natDegree, (p : ℤ) ∣ (minpoly ℤ y).coeff i := by
  have : Fact p.Prime := ⟨hp⟩
  set g : Polynomial ℤ := minpoly ℤ y
  have hg_monic : g.Monic := minpoly.monic hy
  rcases hz with ⟨m, hm_monic, hm_eval⟩
  set e : ℕ := m.natDegree
  set K : Polynomial ℤ :=
    ∑ j ∈ Finset.range (e + 1), C ((p : ℤ) ^ (e - j) * m.coeff j) * X ^ ((p + 1) * j)
  have hK_eval : Polynomial.aeval y K = 0 := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    set z : ℝ := y ^ (p + 1) / (p : ℝ)
    have hy_eq : y ^ (p + 1) = (p : ℝ) * z := by
      dsimp only [z]
      field_simp [hp0]
    have hsum :
        Polynomial.aeval y K =
        (p : ℝ) ^ e * ∑ j ∈ Finset.range (e + 1), (m.coeff j : ℝ) * z ^ j := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_mul, aeval_C, map_pow, aeval_X, eq_intCast]
      push_cast
      rw [pow_mul, hy_eq, mul_pow]
      have hpe : (p : ℝ) ^ (e - j) * (p : ℝ) ^ j = (p : ℝ) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      calc
        (p : ℝ) ^ (e - j) * (m.coeff j : ℝ) * ((p : ℝ) ^ j * z ^ j)
            = ((p : ℝ) ^ (e - j) * (p : ℝ) ^ j) * ((m.coeff j : ℝ) * z ^ j) := by ring
        _ = (p : ℝ) ^ e * ((m.coeff j : ℝ) * z ^ j) := by rw [hpe]
    rw [hsum]
    have hm_sum :
        ∑ j ∈ Finset.range (e + 1), (m.coeff j : ℝ) * z ^ j =
          Polynomial.eval₂ (algebraMap ℤ ℝ) z m := by
      rw [Polynomial.eval₂_eq_sum_range]
      rfl
    rw [hm_sum, hm_eval, mul_zero]
  have hg_dvd_K : g ∣ K := minpoly.isIntegrallyClosed_dvd hy hK_eval
  let φ : Polynomial ℤ →+* Polynomial (ZMod p) :=
    Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  have hφ_dvd : φ g ∣ φ K := map_dvd φ hg_dvd_K
  have hφK : φ K = X ^ ((p + 1) * e) := by
    dsimp only [K, φ]
    rw [map_sum, Finset.sum_range_succ]
    have hrest :
        ∑ j ∈ Finset.range e,
          (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
            (C ((p : ℤ) ^ (e - j) * m.coeff j) * X ^ ((p + 1) * j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < e := Finset.mem_range.mp hj
      have hpos : e - j ≠ 0 := by omega
      rw [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]
      have hc0 : (Int.castRingHom (ZMod p)) ((p : ℤ) ^ (e - j) * m.coeff j) = 0 := by
        simp [zero_pow hpos]
      rw [hc0, map_zero, zero_mul]
    rw [hrest, zero_add]
    have hme : m.coeff e = 1 := hm_monic.coeff_natDegree
    simp [hme]
  rw [hφK] at hφ_dvd
  have hφg_monic : (φ g).Monic := hg_monic.map (Int.castRingHom (ZMod p))
  have hφg_eq : φ g = X ^ (φ g).natDegree := monic_dvd_X_pow_eq _ (φ g) hφg_monic hφ_dvd
  have hφg_deg : (φ g).natDegree = g.natDegree :=
    hg_monic.natDegree_map (Int.castRingHom (ZMod p))
  intro i hi
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcoeff : ((g.coeff i : ℤ) : ZMod p) = (φ g).coeff i := by
    simp [φ]
  rw [hcoeff, hφg_eq, hφg_deg, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hi)]

end OMA.Mo86573

theorem OMA.solution : type_of% @OMA.S_mo_86573.main := by
  intro p hp hp2 a b c f hf_prim hf_root hf_deg
  set x : ℝ := OMA.S_mo_86573.x0 p a b c
  set y : ℝ := 2 * x
  have ⟨hy_int, hz_int⟩ := OMA.Mo86573.isIntegral_two_mul_x0_and_pow_div_p hp hp2 a b c
  have hg_dvd_p := OMA.Mo86573.minpoly_coeffs_dvd_p hp hy_int hz_int
  set g : Polynomial ℤ := minpoly ℤ y
  have hg_monic : g.Monic := minpoly.monic hy_int
  set d : ℕ := f.natDegree
  have hf_ne : f ≠ 0 := hf_prim.ne_zero
  set h : Polynomial ℤ :=
    ∑ k ∈ Finset.range (d + 1), C ((2 : ℤ) ^ (d - k) * f.coeff k) * X ^ k
  have hh_coeff : ∀ k : ℕ, h.coeff k = if k ≤ d then (2 : ℤ) ^ (d - k) * f.coeff k else 0 := by
    intro k
    dsimp only [h]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ≤ d
    · rw [if_pos hk, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [if_neg (Ne.symm hjk)]
      · intro hk_mem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_mem
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : k ≠ j := by omega
      rw [if_neg hne]
  have hh_deg : h.natDegree = d := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [hh_coeff k, if_neg (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hh_coeff d, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hh_ne : h ≠ 0 := by
    intro h0
    have hc := hh_coeff d
    rw [h0, Polynomial.coeff_zero, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne hc.symm
  have hh_eval : Polynomial.aeval y h = 0 := by
    have hsum :
        Polynomial.aeval y h = (2 : ℝ) ^ d * Polynomial.aeval x f := by
      dsimp only [h, y]
      rw [map_sum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [map_mul, aeval_C, map_pow, aeval_X, eq_intCast]
      push_cast
      rw [mul_pow]
      have h2d : (2 : ℝ) ^ (d - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      calc
        (2 : ℝ) ^ (d - k) * (f.coeff k : ℝ) * ((2 : ℝ) ^ k * x ^ k)
            = ((2 : ℝ) ^ (d - k) * (2 : ℝ) ^ k) * ((f.coeff k : ℝ) * x ^ k) := by ring
        _ = (2 : ℝ) ^ d * ((f.coeff k : ℝ) * x ^ k) := by rw [h2d]
    rw [hsum, hf_root, mul_zero]
  have hg_dvd_h : g ∣ h := minpoly.isIntegrallyClosed_dvd hy_int hh_eval
  have hg_deg_le : g.natDegree ≤ d := by
    rw [← hh_deg]
    exact Polynomial.natDegree_le_of_dvd hg_dvd_h hh_ne
  have hd_le_g : d ≤ g.natDegree := by
    set gQ : Polynomial ℚ := (g.map (algebraMap ℤ ℚ)).comp (C (2 : ℚ) * X)
    have hgQ_eval : Polynomial.aeval x gQ = 0 := by
      dsimp only [gQ]
      rw [Polynomial.aeval_comp, map_mul, aeval_C, aeval_X]
      have h2x : (algebraMap ℚ ℝ) 2 * x = y := by
        simp [y]
      rw [h2x, Polynomial.aeval_map_algebraMap]
      exact minpoly.aeval ℤ y
    have hgQ_deg : gQ.natDegree = g.natDegree := by
      dsimp only [gQ]
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (by norm_num : (2 : ℚ) ≠ 0),
        mul_one, hg_monic.natDegree_map]
    have hgQ_ne : gQ ≠ 0 := by
      intro h0
      have hdeg0 : g.natDegree = 0 := by rw [← hgQ_deg, h0, Polynomial.natDegree_zero]
      have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic hdeg0
      have hev := minpoly.aeval ℤ y
      change Polynomial.aeval y g = 0 at hev
      rw [hg1, map_one] at hev
      exact one_ne_zero hev
    have hmin_dvd : minpoly ℚ x ∣ gQ := minpoly.dvd ℚ x hgQ_eval
    have hle := Polynomial.natDegree_le_of_dvd hmin_dvd hgQ_ne
    rw [← hf_deg, hgQ_deg] at hle
    exact hle
  have hg_deg : g.natDegree = d := le_antisymm hg_deg_le hd_le_g
  rcases hg_dvd_h with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hh_ne hq
  have hq_deg : q.natDegree = 0 := by
    have hadd := Polynomial.natDegree_mul hg_monic.ne_zero hq_ne
    rw [← hq, hh_deg, hg_deg] at hadd
    omega
  have hq_eq : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  intro i hi
  have hci : h.coeff i = g.coeff i * q.coeff 0 := by
    conv_lhs => rw [hq, hq_eq, Polynomial.coeff_mul_C]
  have hhi : h.coeff i = (2 : ℤ) ^ (d - i) * f.coeff i := by
    rw [hh_coeff i, if_pos (Nat.le_of_lt hi)]
  have hdvd_prod : (p : ℤ) ∣ (2 : ℤ) ^ (d - i) * f.coeff i := by
    rw [← hhi, hci]
    exact dvd_mul_of_dvd_left (hg_dvd_p i (hg_deg.symm ▸ hi)) (q.coeff 0)
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_dvd_2 : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro h2
    have h2n : p ∣ 2 := Int.ofNat_dvd.mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2n
    have hge : 2 ≤ p := hp.two_le
    exact hp2 (le_antisymm hle hge)
  have hnot_dvd_pow : ¬ (p : ℤ) ∣ (2 : ℤ) ^ (d - i) := fun hpow =>
    hnot_dvd_2 (hp_int_prime.dvd_of_dvd_pow hpow)
  exact (hp_int_prime.dvd_or_dvd hdvd_prod).resolve_left hnot_dvd_pow
