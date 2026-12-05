import OMAStatements.S_mo_292841
import Mathlib.NumberTheory.Wilson

namespace OMA.P292841

open Classical OMA.S_mo_292841

private def Q (p : ℕ) [Fact (Nat.Prime p)] : Finset (ZMod p) :=
  Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ IsSquare x)

private def Q_odd (p : ℕ) [Fact (Nat.Prime p)] : Finset (ZMod p) :=
  (Q p).filter (fun x : ZMod p => x.val % 2 = 1)

private def N (p : ℕ) [Fact (Nat.Prime p)] : Finset (ZMod p) :=
  Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ ¬ IsSquare x)

private def N_odd (p : ℕ) [Fact (Nat.Prime p)] : Finset (ZMod p) :=
  (N p).filter (fun x : ZMod p => x.val % 2 = 1)

private def OddAll (p : ℕ) [Fact (Nat.Prime p)] : Finset (ZMod p) :=
  Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x.val % 2 = 1)

private lemma neg_val_of_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have h1 : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (ZMod.val_injective p (by simpa using h)))
  have h2 : x.val < p := ZMod.val_lt x
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  have h3 : 0 < (-x).val := Nat.pos_of_ne_zero (fun h => hnx (ZMod.val_injective p (by simpa using h)))
  have h4 : (-x).val < p := ZMod.val_lt (-x)
  have hadd : (x.val + (-x).val) % p = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hadd
  rcases k with _ | _ | k
  · rw [mul_zero] at hk; omega
  · rw [zero_add, mul_one] at hk; omega
  · have : p * (k + 1 + 1) ≥ 2 * p := by nlinarith
    omega

private lemma neg_val_mod_two {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p % 2 = 1)
    {x : ZMod p} (hx : x ≠ 0) : (-x).val % 2 = 1 - x.val % 2 := by
  rw [neg_val_of_ne_zero hx]
  have hlt : x.val < p := ZMod.val_lt x
  omega

private lemma isSquare_neg_iff {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) (x : ZMod p) :
    IsSquare (-x) ↔ IsSquare x := by
  have hneg1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  constructor
  · intro h
    rw [← neg_neg x, neg_eq_neg_one_mul]
    exact hneg1.mul h
  · intro h
    rw [neg_eq_neg_one_mul]
    exact hneg1.mul h

private lemma isSquare_mul_sq_iff {p : ℕ} [Fact (Nat.Prime p)] {a r : ZMod p}
    (hr0 : r ≠ 0) (hr : IsSquare r) : IsSquare (a * r) ↔ IsSquare a := by
  rcases hr with ⟨c, rfl⟩
  have hc : c ≠ 0 := by
    intro h
    apply hr0
    simp [h]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d * c⁻¹, ?_⟩
    calc
      a = a * ((c * c⁻¹) * (c * c⁻¹)) := by rw [mul_inv_cancel₀ hc, mul_one, mul_one]
      _ = a * (c * c) * (c⁻¹ * c⁻¹) := by ring
      _ = d * d * (c⁻¹ * c⁻¹) := by rw [← hd]
      _ = d * c⁻¹ * (d * c⁻¹) := by ring
  · intro ha
    exact ha.mul ⟨c, rfl⟩

private lemma nonSquare_inv_mul_nonSquare {p : ℕ} [Fact (Nat.Prime p)] {a y : ZMod p}
    (ha : a ≠ 0) (hy : y ≠ 0) (hna : ¬ IsSquare a) (hny : ¬ IsSquare y) :
    IsSquare (a⁻¹ * y) := by
  have ha_pow : a ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p ha with h | h
    · exact absurd ((ZMod.euler_criterion p ha).mpr h) hna
    · exact h
  have hy_pow : y ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hy with h | h
    · exact absurd ((ZMod.euler_criterion p hy).mpr h) hny
    · exact h
  have hay : a⁻¹ * y ≠ 0 := mul_ne_zero (inv_ne_zero ha) hy
  rw [ZMod.euler_criterion p hay, mul_pow, inv_pow, ha_pow, hy_pow]
  norm_num

private lemma neg_one_pow_nat {p : ℕ} (n : ℕ) :
    (-1 : ZMod p) ^ n = if n % 2 = 1 then -1 else 1 := by
  rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
  norm_num
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private lemma residueSum_eq_sum_Q {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) (a : ZMod p) :
    residueSum p a = ∑ r ∈ Q p, r.val * (a * r).val := by
  unfold residueSum
  refine Finset.sum_bij (fun k _ => ((k + 1 : ℕ) : ZMod p) ^ 2) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    have hlt : k + 1 < p := by omega
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    rw [Q, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, pow_ne_zero 2 hne, ⟨_, sq _⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    · have hzero : ((k₁ + 1 + (k₂ + 1) : ℕ) : ZMod p) = 0 := by
        push_cast at h ⊢
        rw [h]
        ring
      have hdvd : p ∣ (k₁ + 1 + (k₂ + 1)) := (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have hpos : 0 < k₁ + 1 + (k₂ + 1) := by omega
      have hle : k₁ + 1 + (k₂ + 1) < p := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hle)
  · intro y hy
    rw [Q, Finset.mem_filter] at hy
    rcases hy with ⟨_, hy0, z, hyz⟩
    have hz : z ≠ 0 := by
      intro h
      apply hy0
      simp [hyz, h]
    have hzpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz (ZMod.val_injective p (by simpa using h)))
    have hzlt : z.val < p := ZMod.val_lt z
    by_cases hle : z.val ≤ (p - 1) / 2
    · refine ⟨z.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hcast : ((z.val - 1 + 1 : ℕ) : ZMod p) = z := by
        rw [Nat.sub_add_cancel hzpos, ZMod.natCast_zmod_val]
      rw [hcast, sq, hyz]
    · have hnv : (-z).val = p - z.val := neg_val_of_ne_zero hz
      refine ⟨(-z).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hnvpos : 0 < (-z).val := by omega
      have hcast : (((-z).val - 1 + 1 : ℕ) : ZMod p) = -z := by
        rw [Nat.sub_add_cancel hnvpos, ZMod.natCast_zmod_val]
      rw [hcast, neg_sq, sq, hyz]
  · intro k _
    rfl

private lemma Q_card {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) :
    (Q p).card = (p - 1) / 2 := by
  symm
  rw [← Finset.card_range ((p - 1) / 2)]
  refine Finset.card_bij (fun k _ => ((k + 1 : ℕ) : ZMod p) ^ 2) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    have hlt : k + 1 < p := by omega
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    rw [Q, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, pow_ne_zero 2 hne, ⟨_, sq _⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    · have hzero : ((k₁ + 1 + (k₂ + 1) : ℕ) : ZMod p) = 0 := by
        push_cast at h ⊢
        rw [h]
        ring
      have hdvd : p ∣ (k₁ + 1 + (k₂ + 1)) := (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have hpos : 0 < k₁ + 1 + (k₂ + 1) := by omega
      have hle : k₁ + 1 + (k₂ + 1) < p := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hle)
  · intro y hy
    rw [Q, Finset.mem_filter] at hy
    rcases hy with ⟨_, hy0, z, hyz⟩
    have hz : z ≠ 0 := by
      intro h
      apply hy0
      simp [hyz, h]
    have hzpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz (ZMod.val_injective p (by simpa using h)))
    have hzlt : z.val < p := ZMod.val_lt z
    by_cases hle : z.val ≤ (p - 1) / 2
    · refine ⟨z.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hcast : ((z.val - 1 + 1 : ℕ) : ZMod p) = z := by
        rw [Nat.sub_add_cancel hzpos, ZMod.natCast_zmod_val]
      rw [hcast, sq, hyz]
    · have hnv : (-z).val = p - z.val := neg_val_of_ne_zero hz
      refine ⟨(-z).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hnvpos : 0 < (-z).val := by omega
      have hcast : (((-z).val - 1 + 1 : ℕ) : ZMod p) = -z := by
        rw [Nat.sub_add_cancel hnvpos, ZMod.natCast_zmod_val]
      rw [hcast, neg_sq, sq, hyz]

private lemma Q_odd_card {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) :
    (Q_odd p).card = (p - 1) / 4 := by
  have hp2 : p % 2 = 1 := by omega
  have hsum := Finset.card_filter_add_card_filter_not (s := Q p) (p := fun x : ZMod p => x.val % 2 = 1)
  have heq : (Q_odd p).card = ((Q p).filter (fun x : ZMod p => ¬ x.val % 2 = 1)).card := by
    refine Finset.card_bij (fun r _ => -r) ?_ ?_ ?_
    · intro r hr
      rw [Q_odd, Finset.mem_filter, Q, Finset.mem_filter] at hr
      rcases hr with ⟨⟨_, hr0, hrsq⟩, hrodd⟩
      rw [Finset.mem_filter, Q, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, neg_ne_zero.mpr hr0, (isSquare_neg_iff hp4 r).mpr hrsq⟩, ?_⟩
      rw [neg_val_mod_two hp2 hr0, hrodd]
      omega
    · intro r₁ _ r₂ _ h
      exact neg_inj.mp h
    · intro y hy
      rw [Finset.mem_filter, Q, Finset.mem_filter] at hy
      rcases hy with ⟨⟨_, hy0, hysq⟩, hynodd⟩
      refine ⟨-y, ?_, neg_neg y⟩
      rw [Q_odd, Finset.mem_filter, Q, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, neg_ne_zero.mpr hy0, (isSquare_neg_iff hp4 y).mpr hysq⟩, ?_⟩
      rw [neg_val_mod_two hp2 hy0]
      omega
  rw [Q_odd] at heq ⊢
  rw [← heq, Q_card hp4] at hsum
  omega

private lemma neg_one_pow_residueSum {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) (a : ZMod p) :
    (-1 : ZMod p) ^ residueSum p a = ∏ r ∈ Q_odd p, (-1 : ZMod p) ^ (a * r).val := by
  rw [residueSum_eq_sum_Q hp4 a, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Q p) (p := fun r : ZMod p => r.val % 2 = 1)
    (f := fun r : ZMod p => (-1 : ZMod p) ^ (r.val * (a * r).val))]
  have h1 : ∏ r ∈ (Q p).filter (fun r : ZMod p => r.val % 2 = 1), (-1 : ZMod p) ^ (r.val * (a * r).val) =
      ∏ r ∈ Q_odd p, (-1 : ZMod p) ^ (a * r).val := by
    refine Finset.prod_congr rfl ?_
    intro r hr
    rw [Q_odd, Finset.mem_filter] at hr
    rw [pow_mul, neg_one_pow_nat r.val, if_pos hr.2, neg_one_pow_nat (a * r).val]
  have h2 : ∏ r ∈ (Q p).filter (fun r : ZMod p => ¬ r.val % 2 = 1), (-1 : ZMod p) ^ (r.val * (a * r).val) = 1 := by
    refine Finset.prod_eq_one ?_
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [pow_mul, neg_one_pow_nat r.val, if_neg hr.2, one_pow]
  rw [h1, h2, mul_one]

private lemma half_fact_sq_eq_neg_one {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) :
    (((p - 1) / 2).factorial : ZMod p) ^ 2 = -1 := by
  have hp_pos : 0 < p := (Fact.out (p := Nat.Prime p)).pos
  have hw : ∏ x ∈ Finset.Ico 1 p, (x : ZMod p) = -1 := ZMod.prod_Ico_one_prime p
  have hsplit : ∏ x ∈ Finset.Ico 1 p, (x : ZMod p) =
      (∏ x ∈ Finset.Ico 1 ((p + 1) / 2), (x : ZMod p)) *
        (∏ x ∈ Finset.Ico ((p + 1) / 2) p, (x : ZMod p)) := by
    rw [Finset.prod_Ico_consecutive _ (by omega) (by omega)]
  have hfirst : ∏ x ∈ Finset.Ico 1 ((p + 1) / 2), (x : ZMod p) =
      (((p - 1) / 2).factorial : ZMod p) := by
    have hsub : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
    rw [hsub, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  have hsecond : ∏ x ∈ Finset.Ico ((p + 1) / 2) p, (x : ZMod p) =
      (((p - 1) / 2).factorial : ZMod p) := by
    have hbij : ∏ x ∈ Finset.Ico ((p + 1) / 2) p, (x : ZMod p) =
        ∏ x ∈ Finset.Ico 1 ((p + 1) / 2), (-(x : ZMod p)) := by
      symm
      refine Finset.prod_bij (fun x _ => p - x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_Ico] at hx ⊢
        omega
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Finset.mem_Ico] at hx₁ hx₂
        omega
      · intro y hy
        rw [Finset.mem_Ico] at hy
        refine ⟨p - y, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro x hx
        rw [Finset.mem_Ico] at hx
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hbij, Finset.prod_neg, hfirst]
    have hcard : (Finset.Ico 1 ((p + 1) / 2)).card = (p - 1) / 2 := by
      rw [Nat.card_Ico]
      omega
    rw [hcard, neg_one_pow_nat ((p - 1) / 2), if_neg (by omega), one_mul]
  rw [hsplit, hfirst, hsecond, ← sq] at hw
  exact hw

private lemma prod_Q_eq_neg_one {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) :
    ∏ r ∈ Q p, r = -1 := by
  have hbij : ∏ r ∈ Q p, r =
      ∏ k ∈ Finset.range ((p - 1) / 2), ((k + 1 : ℕ) : ZMod p) ^ 2 := by
    symm
    refine Finset.prod_bij (fun k _ => ((k + 1 : ℕ) : ZMod p) ^ 2) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      have hlt : k + 1 < p := by omega
      have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
        omega
      rw [Q, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, pow_ne_zero 2 hne, ⟨_, sq _⟩⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_range] at hk₁ hk₂
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
      · have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      · have hzero : ((k₁ + 1 + (k₂ + 1) : ℕ) : ZMod p) = 0 := by
          push_cast at h ⊢
          rw [h]
          ring
        have hdvd : p ∣ (k₁ + 1 + (k₂ + 1)) := (ZMod.natCast_eq_zero_iff _ _).mp hzero
        have hpos : 0 < k₁ + 1 + (k₂ + 1) := by omega
        have hle : k₁ + 1 + (k₂ + 1) < p := by omega
        exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hle)
    · intro y hy
      rw [Q, Finset.mem_filter] at hy
      rcases hy with ⟨_, hy0, z, hyz⟩
      have hz : z ≠ 0 := by
        intro h
        apply hy0
        simp [hyz, h]
      have hzpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz (ZMod.val_injective p (by simpa using h)))
      have hzlt : z.val < p := ZMod.val_lt z
      by_cases hle : z.val ≤ (p - 1) / 2
      · refine ⟨z.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hcast : ((z.val - 1 + 1 : ℕ) : ZMod p) = z := by
          rw [Nat.sub_add_cancel hzpos, ZMod.natCast_zmod_val]
        rw [hcast, sq, hyz]
      · have hnv : (-z).val = p - z.val := neg_val_of_ne_zero hz
        refine ⟨(-z).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hnvpos : 0 < (-z).val := by omega
        have hcast : (((-z).val - 1 + 1 : ℕ) : ZMod p) = -z := by
          rw [Nat.sub_add_cancel hnvpos, ZMod.natCast_zmod_val]
        rw [hcast, neg_sq, sq, hyz]
    · intro k _
      rfl
  have hfact : ∏ k ∈ Finset.range ((p - 1) / 2), ((k + 1 : ℕ) : ZMod p) =
      (((p - 1) / 2).factorial : ZMod p) := by
    rw [← Nat.cast_prod]
    congr 1
    clear hp4
    induction ((p - 1) / 2) with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
  rw [hbij, Finset.prod_pow, hfact, half_fact_sq_eq_neg_one hp4]

private lemma prod_Q_odd_sq {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) :
    (∏ r ∈ Q_odd p, r) ^ 2 = - ((-1 : ZMod p) ^ ((p - 1) / 4)) := by
  have hp2 : p % 2 = 1 := by omega
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := Q p)
    (p := fun r : ZMod p => r.val % 2 = 1) (f := fun r : ZMod p => r)
  have heven : ∏ r ∈ (Q p).filter (fun r : ZMod p => ¬ r.val % 2 = 1), r =
      ∏ r ∈ Q_odd p, (-r) := by
    symm
    refine Finset.prod_bij (fun r _ => -r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Q_odd, Finset.mem_filter, Q, Finset.mem_filter] at hr
      rcases hr with ⟨⟨_, hr0, hrsq⟩, hrodd⟩
      rw [Finset.mem_filter, Q, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, neg_ne_zero.mpr hr0, (isSquare_neg_iff hp4 r).mpr hrsq⟩, ?_⟩
      rw [neg_val_mod_two hp2 hr0, hrodd]
      omega
    · intro r₁ _ r₂ _ h
      exact neg_inj.mp h
    · intro y hy
      rw [Finset.mem_filter, Q, Finset.mem_filter] at hy
      rcases hy with ⟨⟨_, hy0, hysq⟩, hynodd⟩
      refine ⟨-y, ?_, neg_neg y⟩
      rw [Q_odd, Finset.mem_filter, Q, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, neg_ne_zero.mpr hy0, (isSquare_neg_iff hp4 y).mpr hysq⟩, ?_⟩
      rw [neg_val_mod_two hp2 hy0]
      omega
    · intro r _
      rfl
  change (∏ r ∈ Q_odd p, r) * (∏ r ∈ (Q p).filter (fun r : ZMod p => ¬ r.val % 2 = 1), r) =
      ∏ r ∈ Q p, r at hsplit
  rw [prod_Q_eq_neg_one hp4, heven, Finset.prod_neg, Q_odd_card hp4] at hsplit
  have hmul : (-1 : ZMod p) ^ ((p - 1) / 4) * (-1 : ZMod p) ^ ((p - 1) / 4) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h1 : (-1 : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 4) * (∏ r ∈ Q_odd p, r) ^ 2 := by
    calc
      (-1 : ZMod p) = (∏ r ∈ Q_odd p, r) * ((-1 : ZMod p) ^ ((p - 1) / 4) * ∏ r ∈ Q_odd p, r) := hsplit.symm
      _ = (-1 : ZMod p) ^ ((p - 1) / 4) * (∏ r ∈ Q_odd p, r) ^ 2 := by ring
  calc
    (∏ r ∈ Q_odd p, r) ^ 2 = (-1 : ZMod p) ^ ((p - 1) / 4) * ((-1 : ZMod p) ^ ((p - 1) / 4) * (∏ r ∈ Q_odd p, r) ^ 2) := by
      rw [← mul_assoc, hmul, one_mul]
    _ = (-1 : ZMod p) ^ ((p - 1) / 4) * (-1 : ZMod p) := by rw [← h1]
    _ = - ((-1 : ZMod p) ^ ((p - 1) / 4)) := by ring

private lemma two_pow_half_eq {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) :
    (2 : ZMod p) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ ((p - 1) / 4) := by
  have hp_ne_two : p ≠ 2 := by omega
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  have hleg := legendreSym.eq_pow p 2
  rw [legendreSym.at_two hp_ne_two, ZMod.χ₈_nat_eq_if_mod_eight p, hdiv] at hleg
  have h2 : ((2 : ℤ) : ZMod p) = (2 : ZMod p) := by norm_cast
  rw [h2] at hleg
  rw [← hleg]
  have hmod8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases hmod8 with h | h
  · have hodd : p % 2 ≠ 0 := by omega
    have hq : ((p - 1) / 4) % 2 = 0 := by omega
    simp [h, hodd, neg_one_pow_nat, hq]
  · have hodd : p % 2 ≠ 0 := by omega
    have hq : ((p - 1) / 4) % 2 = 1 := by omega
    simp [h, hodd, neg_one_pow_nat, hq]

private lemma prod_OddAll {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) :
    ∏ x ∈ OddAll p, x = (-1 : ZMod p) ^ ((p - 1) / 4) * (((p - 1) / 2).factorial : ZMod p) := by
  have hp2 : p % 2 = 1 := by omega
  have hbij : ∏ x ∈ OddAll p, x =
      ∏ k ∈ Finset.range ((p - 1) / 2), (-(2 : ZMod p) * ((k + 1 : ℕ) : ZMod p)) := by
    symm
    refine Finset.prod_bij (fun k _ => -((2 * (k + 1) : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      have hpos : 0 < 2 * (k + 1) := by omega
      have hlt : 2 * (k + 1) < p := by omega
      have hne : ((2 * (k + 1) : ℕ) : ZMod p) ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
        omega
      rw [OddAll, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, neg_ne_zero.mpr hne, ?_⟩
      rw [neg_val_of_ne_zero hne, ZMod.val_natCast_of_lt hlt]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_range] at hk₁ hk₂
      have heq' := neg_inj.mp heq
      have hv := congrArg ZMod.val heq'
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    · intro y hy
      rw [OddAll, Finset.mem_filter] at hy
      rcases hy with ⟨_, hy0, hyodd⟩
      have hypos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 (ZMod.val_injective p (by simpa using h)))
      have hylt : y.val < p := ZMod.val_lt y
      have hnyv : (-y).val = p - y.val := neg_val_of_ne_zero hy0
      have heven : (p - y.val) % 2 = 0 := by omega
      refine ⟨(p - y.val) / 2 - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have h2k : 2 * ((p - y.val) / 2 - 1 + 1) = (-y).val := by omega
      rw [h2k, ZMod.natCast_zmod_val, neg_neg]
    · intro k _
      push_cast
      ring
  have hfact : ∏ k ∈ Finset.range ((p - 1) / 2), ((k + 1 : ℕ) : ZMod p) =
      (((p - 1) / 2).factorial : ZMod p) := by
    rw [← Nat.cast_prod]
    congr 1
    clear hp4 hp2
    induction ((p - 1) / 2) with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
  rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hfact]
  have hneg2 : (-2 : ZMod p) ^ ((p - 1) / 2) = (2 : ZMod p) ^ ((p - 1) / 2) := by
    have hdiv2 : ((p - 1) / 2) = 2 * ((p - 1) / 4) := by omega
    rw [hdiv2, pow_mul, neg_sq, ← pow_mul]
  rw [hneg2, two_pow_half_eq hp4]

private lemma prod_N_odd_eq {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1) :
    ∏ y ∈ N_odd p, y = -(((p - 1) / 2).factorial : ZMod p) * ∏ r ∈ Q_odd p, r := by
  have hpart := Finset.prod_filter_mul_prod_filter_not (s := OddAll p)
    (p := fun x : ZMod p => IsSquare x) (f := fun x : ZMod p => x)
  have hQ : (OddAll p).filter (fun x : ZMod p => IsSquare x) = Q_odd p := by
    ext x
    simp only [OddAll, Q_odd, Q, Finset.mem_filter]
    tauto
  have hN : (OddAll p).filter (fun x : ZMod p => ¬ IsSquare x) = N_odd p := by
    ext x
    simp only [OddAll, N_odd, N, Finset.mem_filter]
    tauto
  rw [hQ, hN, prod_OddAll hp4] at hpart
  have hprod_ne : ∏ r ∈ Q_odd p, r ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    rw [Q_odd, Finset.mem_filter, Q, Finset.mem_filter] at hr
    exact hr.1.2.1
  apply mul_right_cancel₀ hprod_ne
  calc
    (∏ y ∈ N_odd p, y) * ∏ r ∈ Q_odd p, r =
        (∏ r ∈ Q_odd p, r) * ∏ y ∈ N_odd p, y := mul_comm _ _
    _ = (-1 : ZMod p) ^ ((p - 1) / 4) * (((p - 1) / 2).factorial : ZMod p) := hpart
    _ = -(((p - 1) / 2).factorial : ZMod p) * -((-1 : ZMod p) ^ ((p - 1) / 4)) := by ring
    _ = -(((p - 1) / 2).factorial : ZMod p) * (∏ r ∈ Q_odd p, r) ^ 2 := by
      rw [prod_Q_odd_sq hp4]
    _ = -(((p - 1) / 2).factorial : ZMod p) * ((∏ r ∈ Q_odd p, r) * ∏ r ∈ Q_odd p, r) := by
      rw [sq]
    _ = (-(((p - 1) / 2).factorial : ZMod p) * ∏ r ∈ Q_odd p, r) * ∏ r ∈ Q_odd p, r := by
      ring

private lemma gauss_on_Q_odd {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 1)
    {a : ZMod p} (ha : a ≠ 0) :
    (-a) ^ ((p - 1) / 4) * ∏ r ∈ Q_odd p, r =
      (-1 : ZMod p) ^ residueSum p a *
        ∏ y ∈ (if IsSquare a then Q_odd p else N_odd p), y := by
  have hp2 : p % 2 = 1 := by omega
  let π : ZMod p → ZMod p := fun r => if (a * r).val % 2 = 1 then a * r else -(a * r)
  let ε : ZMod p → ZMod p := fun r => if (a * r).val % 2 = 1 then 1 else -1
  have hmul : ∀ r : ZMod p, a * r = ε r * π r := by
    intro r
    dsimp [π, ε]
    split_ifs <;> ring
  have heps : ∀ r : ZMod p, ε r = -((-1 : ZMod p) ^ (a * r).val) := by
    intro r
    dsimp [ε]
    rw [neg_one_pow_nat (a * r).val]
    split_ifs <;> ring
  have hprod_ar : ∏ r ∈ Q_odd p, (a * r) =
      (∏ r ∈ Q_odd p, ε r) * ∏ r ∈ Q_odd p, π r := by
    calc
      ∏ r ∈ Q_odd p, (a * r) = ∏ r ∈ Q_odd p, (ε r * π r) := by
        refine Finset.prod_congr rfl ?_
        intro r _
        exact hmul r
      _ = (∏ r ∈ Q_odd p, ε r) * ∏ r ∈ Q_odd p, π r := Finset.prod_mul_distrib
  have hlhs : ∏ r ∈ Q_odd p, (a * r) = a ^ ((p - 1) / 4) * ∏ r ∈ Q_odd p, r := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Q_odd_card hp4]
  have hprod_eps : ∏ r ∈ Q_odd p, ε r =
      (-1 : ZMod p) ^ ((p - 1) / 4) * (-1 : ZMod p) ^ residueSum p a := by
    have h1 : ∏ r ∈ Q_odd p, ε r = ∏ r ∈ Q_odd p, (-((-1 : ZMod p) ^ (a * r).val)) :=
      Finset.prod_congr rfl (fun r _ => heps r)
    rw [h1, Finset.prod_neg, Q_odd_card hp4, neg_one_pow_residueSum hp4 a]
  have hprod_pi : ∏ r ∈ Q_odd p, π r =
      ∏ y ∈ (if IsSquare a then Q_odd p else N_odd p), y := by
    refine Finset.prod_bij (fun r _ => π r) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr
      rw [Q_odd, Finset.mem_filter, Q, Finset.mem_filter] at hr
      rcases hr with ⟨⟨_, hr0, hrsq⟩, _⟩
      have har0 : a * r ≠ 0 := mul_ne_zero ha hr0
      have hsq_iff : IsSquare (π r) ↔ IsSquare a := by
        dsimp [π]
        split_ifs
        · exact isSquare_mul_sq_iff hr0 hrsq
        · rw [isSquare_neg_iff hp4]
          exact isSquare_mul_sq_iff hr0 hrsq
      have hodd : (π r).val % 2 = 1 := by
        dsimp [π]
        split_ifs with h
        · exact h
        · rw [neg_val_mod_two hp2 har0]
          omega
      have hne0 : π r ≠ 0 := by
        dsimp [π]
        split_ifs
        · exact har0
        · exact neg_ne_zero.mpr har0
      split_ifs with ha_sq
      · rw [Q_odd, Finset.mem_filter, Q, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hne0, hsq_iff.mpr ha_sq⟩, hodd⟩
      · rw [N_odd, Finset.mem_filter, N, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hne0, fun h => ha_sq (hsq_iff.mp h)⟩, hodd⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Q_odd, Finset.mem_filter, Q, Finset.mem_filter] at hr₁ hr₂
      rcases hr₁ with ⟨⟨_, hr₁0, _⟩, hr₁odd⟩
      rcases hr₂ with ⟨⟨_, hr₂0, _⟩, hr₂odd⟩
      have hcases : a * r₁ = a * r₂ ∨ a * r₁ = -(a * r₂) := by
        dsimp [π] at heq
        split_ifs at heq
        · exact Or.inl heq
        · exact Or.inr heq
        · exact Or.inr (by rw [← neg_inj, neg_neg]; exact heq)
        · exact Or.inl (neg_inj.mp heq)
      rcases hcases with h | h
      · exact mul_left_cancel₀ ha h
      · have hneg : r₁ = -r₂ := mul_left_cancel₀ ha (by rw [mul_neg]; exact h)
        have hbad := congrArg (fun z : ZMod p => z.val % 2) hneg
        rw [hr₁odd, neg_val_mod_two hp2 hr₂0, hr₂odd] at hbad
        omega
    · intro y hy
      by_cases ha_sq : IsSquare a
      · rw [if_pos ha_sq, Q_odd, Finset.mem_filter, Q, Finset.mem_filter] at hy
        rcases hy with ⟨⟨_, hy0, hysq⟩, hyodd⟩
        have hr0_sq : IsSquare (a⁻¹ * y) := ha_sq.inv.mul hysq
        have hr0_ne : a⁻¹ * y ≠ 0 := mul_ne_zero (inv_ne_zero ha) hy0
        let r : ZMod p := if (a⁻¹ * y).val % 2 = 1 then a⁻¹ * y else -(a⁻¹ * y)
        refine ⟨r, ?_, ?_⟩
        · rw [Q_odd, Finset.mem_filter, Q, Finset.mem_filter]
          dsimp [r]
          split_ifs with h
          · exact ⟨⟨Finset.mem_univ _, hr0_ne, hr0_sq⟩, h⟩
          · refine ⟨⟨Finset.mem_univ _, neg_ne_zero.mpr hr0_ne, (isSquare_neg_iff hp4 _).mpr hr0_sq⟩, ?_⟩
            rw [neg_val_mod_two hp2 hr0_ne]
            omega
        · have har : a * r = y ∨ a * r = -y := by
            dsimp [r]
            split_ifs
            · exact Or.inl (by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul])
            · exact Or.inr (by rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
          rcases har with har | har
          · dsimp [π]
            rw [har, if_pos hyodd]
          · dsimp [π]
            have hnyodd : (-y).val % 2 = 0 := by rw [neg_val_mod_two hp2 hy0, hyodd]
            rw [har, if_neg (by omega), neg_neg]
      · rw [if_neg ha_sq, N_odd, Finset.mem_filter, N, Finset.mem_filter] at hy
        rcases hy with ⟨⟨_, hy0, hynsq⟩, hyodd⟩
        have hr0_sq : IsSquare (a⁻¹ * y) := nonSquare_inv_mul_nonSquare ha hy0 ha_sq hynsq
        have hr0_ne : a⁻¹ * y ≠ 0 := mul_ne_zero (inv_ne_zero ha) hy0
        let r : ZMod p := if (a⁻¹ * y).val % 2 = 1 then a⁻¹ * y else -(a⁻¹ * y)
        refine ⟨r, ?_, ?_⟩
        · rw [Q_odd, Finset.mem_filter, Q, Finset.mem_filter]
          dsimp [r]
          split_ifs with h
          · exact ⟨⟨Finset.mem_univ _, hr0_ne, hr0_sq⟩, h⟩
          · refine ⟨⟨Finset.mem_univ _, neg_ne_zero.mpr hr0_ne, (isSquare_neg_iff hp4 _).mpr hr0_sq⟩, ?_⟩
            rw [neg_val_mod_two hp2 hr0_ne]
            omega
        · have har : a * r = y ∨ a * r = -y := by
            dsimp [r]
            split_ifs
            · exact Or.inl (by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul])
            · exact Or.inr (by rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
          rcases har with har | har
          · dsimp [π]
            rw [har, if_pos hyodd]
          · dsimp [π]
            have hnyodd : (-y).val % 2 = 0 := by rw [neg_val_mod_two hp2 hy0, hyodd]
            rw [har, if_neg (by omega), neg_neg]
  rw [hlhs, hprod_eps, hprod_pi] at hprod_ar
  have hmul_neg1 : (-1 : ZMod p) ^ ((p - 1) / 4) * (-1 : ZMod p) ^ ((p - 1) / 4) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (-a) ^ ((p - 1) / 4) * ∏ r ∈ Q_odd p, r =
        (-1 : ZMod p) ^ ((p - 1) / 4) * (a ^ ((p - 1) / 4) * ∏ r ∈ Q_odd p, r) := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_assoc]
    _ = (-1 : ZMod p) ^ ((p - 1) / 4) *
          (((-1 : ZMod p) ^ ((p - 1) / 4) * (-1 : ZMod p) ^ residueSum p a) *
            ∏ y ∈ (if IsSquare a then Q_odd p else N_odd p), y) := by
      rw [hprod_ar]
    _ = ((-1 : ZMod p) ^ ((p - 1) / 4) * (-1 : ZMod p) ^ ((p - 1) / 4)) *
          ((-1 : ZMod p) ^ residueSum p a *
            ∏ y ∈ (if IsSquare a then Q_odd p else N_odd p), y) := by
      ring
    _ = (-1 : ZMod p) ^ residueSum p a *
          ∏ y ∈ (if IsSquare a then Q_odd p else N_odd p), y := by
      rw [hmul_neg1, one_mul]

end OMA.P292841

theorem OMA.solution : type_of% @OMA.S_mo_292841.main := by
  intro p hp hp4 a ha
  have hgauss := OMA.P292841.gauss_on_Q_odd hp4 ha
  have hprod_ne : ∏ r ∈ OMA.P292841.Q_odd p, r ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    rw [OMA.P292841.Q_odd, Finset.mem_filter, OMA.P292841.Q, Finset.mem_filter] at hr
    exact hr.1.2.1
  have ha_cast : ((a.val : ℤ) : ZMod p) = a := by
    norm_cast
    exact ZMod.natCast_zmod_val a
  have ha_int_ne : ((a.val : ℤ) : ZMod p) ≠ 0 := by rwa [ha_cast]
  by_cases ha_sq : IsSquare a
  · have hleg : legendreSym p (a.val : ℤ) = 1 :=
      (legendreSym.eq_one_iff p ha_int_ne).mpr (by rwa [ha_cast])
    rw [hleg]
    simp only [sub_self, Int.zero_ediv, Int.toNat_zero, pow_zero, one_mul]
    rw [if_pos ha_sq] at hgauss
    have hgauss' : (-a) ^ ((p - 1) / 4) * ∏ r ∈ OMA.P292841.Q_odd p, r =
        (-1 : ZMod p) ^ OMA.S_mo_292841.residueSum p a * ∏ r ∈ OMA.P292841.Q_odd p, r := hgauss
    exact mul_right_cancel₀ hprod_ne hgauss'
  · have hleg : legendreSym p (a.val : ℤ) = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr (by rwa [ha_cast])
    rw [hleg]
    have hexp : ((1 - (-1 : ℤ)) / 2).toNat = 1 := by decide
    rw [hexp, pow_one]
    rw [if_neg ha_sq, OMA.P292841.prod_N_odd_eq hp4] at hgauss
    have hgauss' : (-a) ^ ((p - 1) / 4) * ∏ r ∈ OMA.P292841.Q_odd p, r =
        (-((((p - 1) / 2).factorial : ZMod p)) * (-1 : ZMod p) ^ OMA.S_mo_292841.residueSum p a) *
          ∏ r ∈ OMA.P292841.Q_odd p, r := by
      calc
        (-a) ^ ((p - 1) / 4) * ∏ r ∈ OMA.P292841.Q_odd p, r =
            (-1 : ZMod p) ^ OMA.S_mo_292841.residueSum p a *
              (-(((p - 1) / 2).factorial : ZMod p) * ∏ r ∈ OMA.P292841.Q_odd p, r) := hgauss
        _ = (-((((p - 1) / 2).factorial : ZMod p)) * (-1 : ZMod p) ^ OMA.S_mo_292841.residueSum p a) *
              ∏ r ∈ OMA.P292841.Q_odd p, r := by ring
    exact mul_right_cancel₀ hprod_ne hgauss'
