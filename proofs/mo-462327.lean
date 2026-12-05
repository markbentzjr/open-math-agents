import OMAStatements.S_mo_462327
import Mathlib

/-!
Proof of Ramanujan's Entry 32(iii): for every real `x ≥ 0`, with `v = 2 * x * (x + 1)`,
the continued fraction convergents `1 / T v 0 m` converge to `∑' k : ℕ, 1 / (x + (k + 1)) ^ 3`.

Method:
1. Express `1 / T v 0 m = p (m + 1) / q (m + 1)` via the linear three-term recurrence
   `u_{n+2} = b_{n+1} u_{n+1} - (n+1)^6 u_n`, and prove `q m ≥ (m!)^3 > 0` by induction.
2. Introduce the rational series remainder `R n x = ∑' k : ℕ, f n x k`, where
   `g n x t = (∏ j < n, (t + j + 1)) / (∏ j < n + 1, (x + t + j + 1))` and
   `f n x t = -(1 / 2) * d/dt (g n x t)^2`.
3. Prove `b_0 R_0 - R_1 = 1` and `(n+2)^3 R_{n+2} - b_{n+1} R_{n+1} + (n+1)^3 R_n = 0`
   by differentiating explicit rational telescoping identities for `(g n x t)^2`.
4. Deduce `(m!)^3 R_m = q_m R_0 - p_m`, and bound `|R_m| = O(1 / (m + 1)) → 0`
   via `|f n x k| ≤ ((1 + 2 * x) / (n + 1)) / (k + 1)^2`.
-/

namespace OMA.P_mo_462327

noncomputable section

open OMA.S_mo_462327 Filter Topology

section Convergents

private lemma b_eq_split (v : ℝ) (n : ℕ) :
    b v n = (2 * (n : ℝ) + 1) * v + ((n : ℝ) ^ 3 + ((n : ℝ) + 1) ^ 3) := by
  unfold b
  ring

private lemma b_ge_cubes {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    (n : ℝ) ^ 3 + ((n : ℝ) + 1) ^ 3 ≤ b v n := by
  rw [b_eq_split]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private noncomputable def u (v : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => b v n
  | m + 2 => b v (n + m + 1) * u v n (m + 1) - ((n : ℝ) + (m : ℝ) + 1) ^ 6 * u v n m

private lemma u_pos_and_growth {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    ∀ m : ℕ, 0 < u v n m ∧ ((n : ℝ) + (m : ℝ) + 1) ^ 3 * u v n m ≤ u v n (m + 1) := by
  intro m
  induction m with
  | zero =>
    refine ⟨by simp [u], ?_⟩
    simp only [u, Nat.cast_zero, add_zero, mul_one]
    have hb := b_ge_cubes hv n
    have hn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    linarith
  | succ m ih =>
    rcases ih with ⟨hm_pos, hm_le⟩
    have h1_pos : (0 : ℝ) < ((n : ℝ) + (m : ℝ) + 1) ^ 3 := by positivity
    have hu1_pos : 0 < u v n (m + 1) := lt_of_lt_of_le (mul_pos h1_pos hm_pos) hm_le
    refine ⟨hu1_pos, ?_⟩
    change ((n : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) ^ 3 * u v n (m + 1) ≤
      b v (n + m + 1) * u v n (m + 1) - ((n : ℝ) + (m : ℝ) + 1) ^ 6 * u v n m
    have hb := b_ge_cubes hv (n + m + 1)
    have hcast : ((n + m + 1 : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hb
    rw [hcast2]
    have hsub : ((n : ℝ) + (m : ℝ) + 1) ^ 6 * u v n m ≤
        ((n : ℝ) + (m : ℝ) + 1) ^ 3 * u v n (m + 1) := by
      have hpow : ((n : ℝ) + (m : ℝ) + 1) ^ 6 * u v n m =
          ((n : ℝ) + (m : ℝ) + 1) ^ 3 * (((n : ℝ) + (m : ℝ) + 1) ^ 3 * u v n m) := by ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hm_le h1_pos.le
    have hmul : (((n : ℝ) + (m : ℝ) + 1) ^ 3 + ((n : ℝ) + (m : ℝ) + 1 + 1) ^ 3) * u v n (m + 1) ≤
        b v (n + m + 1) * u v n (m + 1) :=
      mul_le_mul_of_nonneg_right hb hu1_pos.le
    linarith

private lemma u_pos {v : ℝ} (hv : 0 ≤ v) (n m : ℕ) : 0 < u v n m :=
  (u_pos_and_growth hv n m).1

private lemma u_backward (v : ℝ) :
    ∀ m n : ℕ, u v n (m + 2) = b v n * u v (n + 1) (m + 1) - ((n : ℝ) + 1) ^ 6 * u v (n + 2) m
  | 0, n => by
    simp only [u, Nat.cast_zero, add_zero]
    ring
  | 1, n => by
    simp only [u, Nat.cast_zero, add_zero, Nat.cast_one]
    have h1 : n + 1 + 1 = n + 2 := by omega
    rw [h1]
    push_cast
    ring
  | m + 2, n => by
    have ih1 := u_backward v (m + 1) n
    have ih0 := u_backward v m n
    have h1 : u v n (m + 4) =
        b v (n + (m + 2) + 1) * u v n (m + 3) -
          ((n : ℝ) + ((m + 2 : ℕ) : ℝ) + 1) ^ 6 * u v n (m + 2) := rfl
    have h2 : u v (n + 1) (m + 3) =
        b v ((n + 1) + (m + 1) + 1) * u v (n + 1) (m + 2) -
          (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) ^ 6 * u v (n + 1) (m + 1) := rfl
    have h3 : u v (n + 2) (m + 2) =
        b v ((n + 2) + m + 1) * u v (n + 2) (m + 1) -
          (((n + 2 : ℕ) : ℝ) + (m : ℝ) + 1) ^ 6 * u v (n + 2) m := rfl
    have hi1 : (n + 1) + (m + 1) + 1 = n + (m + 2) + 1 := by omega
    have hi2 : (n + 2) + m + 1 = n + (m + 2) + 1 := by omega
    rw [hi1] at h2
    rw [hi2] at h3
    rw [h1, ih1, ih0, h2, h3]
    push_cast
    ring

private lemma T_eq_u_div {v : ℝ} (hv : 0 ≤ v) :
    ∀ m n : ℕ, T v n m = u v n (m + 1) / u v (n + 1) m := by
  intro m
  induction m with
  | zero =>
    intro n
    simp [T, u]
  | succ m ih =>
    intro n
    rw [T, ih (n + 1)]
    have h1 : u v (n + 1) (m + 1) ≠ 0 := (u_pos hv (n + 1) (m + 1)).ne'
    have h2 : u v (n + 2) m ≠ 0 := (u_pos hv (n + 2) m).ne'
    rw [u_backward v m n]
    field_simp [h1, h2]

private noncomputable def p (v : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => u v 1 m

private noncomputable def q (v : ℝ) (m : ℕ) : ℝ := u v 0 m

private lemma one_div_T_eq {v : ℝ} (hv : 0 ≤ v) (m : ℕ) :
    1 / T v 0 m = p v (m + 1) / q v (m + 1) := by
  rw [T_eq_u_div hv m 0]
  simp only [p, q, zero_add, one_div_div]

private lemma p_rec (v : ℝ) (n : ℕ) :
    p v (n + 2) = b v (n + 1) * p v (n + 1) - ((n : ℝ) + 1) ^ 6 * p v n := by
  cases n with
  | zero =>
    simp [p, u]
  | succ n =>
    change u v 1 (n + 2) =
      b v (n + 2) * u v 1 (n + 1) - (((n + 1 : ℕ) : ℝ) + 1) ^ 6 * u v 1 n
    have hdef : u v 1 (n + 2) =
        b v (1 + n + 1) * u v 1 (n + 1) - (((1 : ℕ) : ℝ) + (n : ℝ) + 1) ^ 6 * u v 1 n := rfl
    have hi : 1 + n + 1 = n + 2 := by omega
    rw [hdef, hi]
    push_cast
    ring

private lemma q_rec (v : ℝ) (n : ℕ) :
    q v (n + 2) = b v (n + 1) * q v (n + 1) - ((n : ℝ) + 1) ^ 6 * q v n := by
  change u v 0 (n + 2) = b v (n + 1) * u v 0 (n + 1) - ((n : ℝ) + 1) ^ 6 * u v 0 n
  simp [u]

private lemma q_ge_fact_cube {v : ℝ} (hv : 0 ≤ v) :
    ∀ m : ℕ, ((m.factorial : ℝ) ^ 3) ≤ q v m := by
  intro m
  induction m with
  | zero =>
    simp [q, u]
  | succ m ih =>
    have hstep := (u_pos_and_growth hv 0 m).2
    simp only [Nat.cast_zero, zero_add] at hstep
    have hfac : (((m + 1).factorial : ℝ) ^ 3) = ((m : ℝ) + 1) ^ 3 * ((m.factorial : ℝ) ^ 3) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left ih hpos) hstep

end Convergents

section RationalSeries

private def prodShift (n : ℕ) (c t : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, (c + t + (j : ℝ) + 1)

private def sumInvShift (n : ℕ) (c t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 / (c + t + (j : ℝ) + 1))

private def g (n : ℕ) (x t : ℝ) : ℝ :=
  prodShift n 0 t / prodShift (n + 1) x t

private def f (n : ℕ) (x t : ℝ) : ℝ :=
  (g n x t) ^ 2 * (sumInvShift (n + 1) x t - sumInvShift n 0 t)

private noncomputable def R (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, f n x (k : ℝ)

private lemma prodShift_pos (n : ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : -1 < t) :
    0 < prodShift n c t := by
  unfold prodShift
  apply Finset.prod_pos
  intro j _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

private lemma prodShift_succ (n : ℕ) (c t : ℝ) :
    prodShift (n + 1) c t = prodShift n c t * (c + t + (n : ℝ) + 1) := by
  unfold prodShift
  rw [Finset.prod_range_succ]

private lemma prodShift_add_one (n : ℕ) (c t : ℝ) :
    (c + t + 1) * prodShift n c (t + 1) = prodShift n c t * (c + t + (n : ℝ) + 1) := by
  unfold prodShift
  have hL : (c + t + 1) * ∏ j ∈ Finset.range n, (c + (t + 1) + (j : ℝ) + 1) =
      ∏ j ∈ Finset.range (n + 1), (c + t + (j : ℝ) + 1) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  rw [hL, Finset.prod_range_succ]

private lemma g_succ (n : ℕ) (x t : ℝ) :
    g (n + 1) x t = g n x t * (t + (n : ℝ) + 1) / (x + t + (n : ℝ) + 2) := by
  unfold g
  rw [prodShift_succ n 0 t, prodShift_succ (n + 1) x t]
  have h1 : (0 : ℝ) + t + (n : ℝ) + 1 = t + (n : ℝ) + 1 := by ring
  have h2 : x + t + ((n + 1 : ℕ) : ℝ) + 1 = x + t + (n : ℝ) + 2 := by push_cast; ring
  rw [h1, h2, div_mul_eq_mul_div, div_div]

private lemma mul_g_add_one (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : -1 < t) :
    (t + 1) * g n x (t + 1) =
      g n x t * (t + (n : ℝ) + 1) * (x + t + 1) / (x + t + (n : ℝ) + 2) := by
  unfold g
  have h1 := prodShift_add_one n 0 t
  have h2 := prodShift_add_one (n + 1) x t
  simp only [zero_add] at h1
  have hd1 : prodShift (n + 1) x (t + 1) ≠ 0 := (prodShift_pos (n + 1) hx (by linarith)).ne'
  have hd2 : prodShift (n + 1) x t ≠ 0 := (prodShift_pos (n + 1) hx ht).ne'
  have hx1 : x + t + 1 ≠ 0 := by linarith
  have hx2 : x + t + (n : ℝ) + 2 ≠ 0 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2' : prodShift (n + 1) x (t + 1) =
      prodShift (n + 1) x t * (x + t + (n : ℝ) + 2) / (x + t + 1) := by
    have : (x + t + 1) * prodShift (n + 1) x (t + 1) =
        prodShift (n + 1) x t * (x + t + (n : ℝ) + 2) := by
      convert h2 using 2
      push_cast
      ring
    field_simp [hx1]
    linarith
  rw [mul_div_assoc', h1, h2']
  field_simp [hd2, hx1, hx2]

private lemma hasDerivAt_prodShift (n : ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : -1 < t) :
    HasDerivAt (prodShift n c) (prodShift n c t * sumInvShift n c t) t := by
  induction n with
  | zero =>
    simp only [prodShift, sumInvShift, Finset.prod_range_zero, Finset.sum_range_zero, mul_zero]
    exact hasDerivAt_const t (1 : ℝ)
  | succ n ih =>
    have hfun : prodShift (n + 1) c = fun s => prodShift n c s * (c + s + (n : ℝ) + 1) := by
      ext s
      exact prodShift_succ n c s
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ => c + s + (n : ℝ) + 1) 1 t := by
      have h1 := (((hasDerivAt_id t).const_add c).add_const (n : ℝ)).add_const (1 : ℝ)
      exact h1
    have hmul := ih.mul hlin
    have hne : c + t + (n : ℝ) + 1 ≠ 0 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine hmul.congr_deriv ?_
    dsimp only
    unfold sumInvShift
    rw [Finset.sum_range_succ]
    field_simp [hne]

private lemma hasDerivAt_prodShift_div (m n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : -1 < t) :
    HasDerivAt (fun s => prodShift m 0 s / prodShift n x s)
      ((prodShift m 0 t / prodShift n x t) * (sumInvShift m 0 t - sumInvShift n x t)) t := by
  have hnum := hasDerivAt_prodShift m (le_refl (0 : ℝ)) ht
  have hden := hasDerivAt_prodShift n hx ht
  have hd : prodShift n x t ≠ 0 := (prodShift_pos n hx ht).ne'
  refine (hnum.div hden hd).congr_deriv ?_
  field_simp [hd]

private lemma hasDerivAt_g (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : -1 < t) :
    HasDerivAt (g n x) (g n x t * (sumInvShift n 0 t - sumInvShift (n + 1) x t)) t :=
  hasDerivAt_prodShift_div n (n + 1) hx ht

private lemma hasDerivAt_g_sq (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : -1 < t) :
    HasDerivAt (fun s => (g n x s) ^ 2) (-2 * f n x t) t := by
  refine ((hasDerivAt_g n hx ht).pow 2).congr_deriv ?_
  unfold f
  ring

private lemma f_zero (x t : ℝ) : f 0 x t = 1 / (x + t + 1) ^ 3 := by
  unfold f g prodShift sumInvShift
  simp only [zero_add, Finset.prod_range_zero, Finset.prod_range_one,
    Finset.sum_range_zero, Finset.sum_range_one, Nat.cast_zero, add_zero, sub_zero]
  rw [one_div_pow, one_div_mul_one_div, ← pow_succ]

private lemma R_zero (x : ℝ) : R 0 x = ∑' k : ℕ, 1 / (x + ((k : ℝ) + 1)) ^ 3 := by
  unfold R
  congr 1
  ext k
  rw [f_zero]
  ring_nf

end RationalSeries

section BoundsAndSummability

private lemma g_bounds (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ g n x t ∧ g n x t ≤ 1 / (t + (n : ℝ) + 1) := by
  have hrew : g n x t =
      (∏ j ∈ Finset.range n, ((t + (j : ℝ) + 1) / (x + t + (j : ℝ) + 1))) *
        (1 / (x + t + (n : ℝ) + 1)) := by
    unfold g prodShift
    rw [Finset.prod_range_succ, ← div_div, Finset.prod_div_distrib, div_eq_mul_one_div]
    simp only [zero_add]
  rw [hrew]
  have hprod_nonneg :
      0 ≤ ∏ j ∈ Finset.range n, ((t + (j : ℝ) + 1) / (x + t + (j : ℝ) + 1)) := by
    apply Finset.prod_nonneg
    intro j _
    positivity
  have hprod_le :
      ∏ j ∈ Finset.range n, ((t + (j : ℝ) + 1) / (x + t + (j : ℝ) + 1)) ≤ 1 := by
    apply Finset.prod_le_one
    · intro j _
      positivity
    · intro j _
      rw [div_le_one (by positivity)]
      linarith
  have htail_pos : 0 ≤ 1 / (x + t + (n : ℝ) + 1) := by positivity
  refine ⟨mul_nonneg hprod_nonneg htail_pos, ?_⟩
  calc (∏ j ∈ Finset.range n, ((t + (j : ℝ) + 1) / (x + t + (j : ℝ) + 1))) *
        (1 / (x + t + (n : ℝ) + 1))
      ≤ 1 * (1 / (x + t + (n : ℝ) + 1)) := mul_le_mul_of_nonneg_right hprod_le htail_pos
    _ = 1 / (x + t + (n : ℝ) + 1) := one_mul _
    _ ≤ 1 / (t + (n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith

private lemma sum_inv_sq_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ Finset.range n, (1 / (t + (j : ℝ) + 1) ^ 2) ≤ 2 / (t + 1) := by
  have hstrong : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), (1 / (t + (j : ℝ) + 1) ^ 2) ≤
        2 / (t + 1) - 1 / (t + (m : ℝ) + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, add_zero]
      have h1 : 1 / (t + 1) ^ 2 ≤ 1 / (t + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have h2 : 2 / (t + 1) - 1 / (t + 1) = 1 / (t + 1) := by ring
      linarith
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep : 1 / (t + ((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / (t + (m : ℝ) + 1) - 1 / (t + ((m + 1 : ℕ) : ℝ) + 1) := by
        have ha : 0 < t + (m : ℝ) + 1 := by positivity
        have hb : 0 < t + ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        have hdiff : 1 / (t + (m : ℝ) + 1) - 1 / (t + ((m + 1 : ℕ) : ℝ) + 1) =
            1 / ((t + (m : ℝ) + 1) * (t + ((m + 1 : ℕ) : ℝ) + 1)) := by
          field_simp [ha.ne', hb.ne']
          push_cast
          ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (mul_pos ha hb)
        push_cast
        nlinarith
      linarith
  cases n with
  | zero =>
    simp only [Finset.sum_range_zero]
    positivity
  | succ m =>
    have h := hstrong m
    have hpos : 0 ≤ 1 / (t + (m : ℝ) + 1) := by positivity
    linarith

private lemma abs_sumInvShift_diff_le (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    |sumInvShift (n + 1) x t - sumInvShift n 0 t| ≤ (1 + 2 * x) / (t + 1) := by
  have hsplit : sumInvShift (n + 1) x t - sumInvShift n 0 t =
      1 / (x + t + (n : ℝ) + 1) +
        ∑ j ∈ Finset.range n, (1 / (x + t + (j : ℝ) + 1) - 1 / (t + (j : ℝ) + 1)) := by
    unfold sumInvShift
    rw [Finset.sum_range_succ, add_sub_right_comm, ← Finset.sum_sub_distrib]
    simp only [zero_add]
    ring
  rw [hsplit]
  have hterm : ∀ j ∈ Finset.range n,
      |1 / (x + t + (j : ℝ) + 1) - 1 / (t + (j : ℝ) + 1)| ≤
        x * (1 / (t + (j : ℝ) + 1) ^ 2) := by
    intro j _
    have h1 : 0 < t + (j : ℝ) + 1 := by positivity
    have h2 : 0 < x + t + (j : ℝ) + 1 := by positivity
    have hsub : 1 / (x + t + (j : ℝ) + 1) - 1 / (t + (j : ℝ) + 1) =
        -(x / ((t + (j : ℝ) + 1) * (x + t + (j : ℝ) + 1))) := by
      field_simp [h1.ne', h2.ne']
      ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    have hle : x / ((t + (j : ℝ) + 1) * (x + t + (j : ℝ) + 1)) ≤
        x / (t + (j : ℝ) + 1) ^ 2 := by
      apply div_le_div_of_nonneg_left hx (by positivity)
      nlinarith
    rwa [mul_one_div]
  have hsum_le :
      |∑ j ∈ Finset.range n, (1 / (x + t + (j : ℝ) + 1) - 1 / (t + (j : ℝ) + 1))| ≤
        x * (2 / (t + 1)) := by
    calc |∑ j ∈ Finset.range n, (1 / (x + t + (j : ℝ) + 1) - 1 / (t + (j : ℝ) + 1))|
        ≤ ∑ j ∈ Finset.range n, |1 / (x + t + (j : ℝ) + 1) - 1 / (t + (j : ℝ) + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range n, (x * (1 / (t + (j : ℝ) + 1) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = x * ∑ j ∈ Finset.range n, (1 / (t + (j : ℝ) + 1) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ x * (2 / (t + 1)) := mul_le_mul_of_nonneg_left (sum_inv_sq_le n ht) hx
  have hfirst : |1 / (x + t + (n : ℝ) + 1)| ≤ 1 / (t + 1) := by
    rw [abs_of_nonneg (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  calc |1 / (x + t + (n : ℝ) + 1) +
        ∑ j ∈ Finset.range n, (1 / (x + t + (j : ℝ) + 1) - 1 / (t + (j : ℝ) + 1))|
      ≤ |1 / (x + t + (n : ℝ) + 1)| +
        |∑ j ∈ Finset.range n, (1 / (x + t + (j : ℝ) + 1) - 1 / (t + (j : ℝ) + 1))| :=
        abs_add_le _ _
    _ ≤ 1 / (t + 1) + x * (2 / (t + 1)) := add_le_add hfirst hsum_le
    _ = (1 + 2 * x) / (t + 1) := by ring

private lemma abs_f_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    |f n x (k : ℝ)| ≤ ((1 + 2 * x) / ((n : ℝ) + 1)) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rcases g_bounds n hx hk with ⟨hg0, hg1⟩
  have hgsq : (g n x (k : ℝ)) ^ 2 ≤ 1 / ((k : ℝ) + (n : ℝ) + 1) ^ 2 := by
    have := mul_le_mul hg1 hg1 hg0 (by positivity)
    simpa [sq, one_div_mul_one_div] using this
  have hdiff := abs_sumInvShift_diff_le n hx hk
  have hf_abs : |f n x (k : ℝ)| =
      (g n x (k : ℝ)) ^ 2 * |sumInvShift (n + 1) x (k : ℝ) - sumInvShift n 0 (k : ℝ)| := by
    unfold f
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  rw [hf_abs]
  have hprod : (g n x (k : ℝ)) ^ 2 * |sumInvShift (n + 1) x (k : ℝ) - sumInvShift n 0 (k : ℝ)| ≤
      (1 / ((k : ℝ) + (n : ℝ) + 1) ^ 2) * ((1 + 2 * x) / ((k : ℝ) + 1)) :=
    mul_le_mul hgsq hdiff (abs_nonneg _) (by positivity)
  have hden : ((n : ℝ) + 1) * ((k : ℝ) + 1) ≤ ((k : ℝ) + (n : ℝ) + 1) ^ 2 := by nlinarith
  have hinv : 1 / ((k : ℝ) + (n : ℝ) + 1) ^ 2 ≤ 1 / (((n : ℝ) + 1) * ((k : ℝ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hstep : (1 / ((k : ℝ) + (n : ℝ) + 1) ^ 2) * ((1 + 2 * x) / ((k : ℝ) + 1)) ≤
      (1 / (((n : ℝ) + 1) * ((k : ℝ) + 1))) * ((1 + 2 * x) / ((k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  have hrew : (1 / (((n : ℝ) + 1) * ((k : ℝ) + 1))) * ((1 + 2 * x) / ((k : ℝ) + 1)) =
      ((1 + 2 * x) / ((n : ℝ) + 1)) * (1 / ((k : ℝ) + 1) ^ 2) := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1, hk1]
  linarith

private lemma summable_inv_sq : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hshift := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using hshift

private lemma summable_f (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ => f n x (k : ℝ)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ =>
      ((1 + 2 * x) / ((n : ℝ) + 1)) * (1 / ((k : ℝ) + 1) ^ 2)) ?_ ?_
  · exact summable_inv_sq.mul_left _
  · intro k
    simpa [Real.norm_eq_abs] using abs_f_le n hx k

private lemma abs_R_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |R n x| ≤ ((1 + 2 * x) / ((n : ℝ) + 1)) * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) := by
  unfold R
  have hf := summable_f n hx
  have hnorm : |∑' k : ℕ, f n x (k : ℝ)| ≤ ∑' k : ℕ, |f n x (k : ℝ)| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf.norm
  have htsum : ∑' k : ℕ, |f n x (k : ℝ)| ≤
      ∑' k : ℕ, (((1 + 2 * x) / ((n : ℝ) + 1)) * (1 / ((k : ℝ) + 1) ^ 2)) :=
    hf.abs.tsum_le_tsum (abs_f_le n hx) (summable_inv_sq.mul_left _)
  rw [tsum_mul_left] at htsum
  exact le_trans hnorm htsum

private lemma tendsto_R_zero {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => R n x) atTop (nhds 0) := by
  set C : ℝ := (1 + 2 * x) * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2)
  have hbound : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  refine squeeze_zero_norm (fun n => ?_) hbound
  have h := abs_R_le n hx
  have hrew : ((1 + 2 * x) / ((n : ℝ) + 1)) * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) =
      C / ((n : ℝ) + 1) := by
    simp only [C]
    ring
  rw [Real.norm_eq_abs, ← hrew]
  exact h

end BoundsAndSummability

section BaseIdentity

private def G0 (x t : ℝ) : ℝ :=
  2 * x * (x + 1) / (x + t + 1) + (x + 1) ^ 2 / (x + t + 1) ^ 2

private def H0 (x t : ℝ) : ℝ :=
  x * (x + 1) / (x + t + 1) ^ 2 + (x + 1) ^ 2 / (x + t + 1) ^ 3

private lemma G0_sub {x t : ℝ} (hx : 0 ≤ x) (ht : -1 < t) :
    G0 x t - G0 x (t + 1) =
      b (2 * x * (x + 1)) 0 * (g 0 x t) ^ 2 - (g 1 x t) ^ 2 := by
  have h1 : x + t + 1 ≠ 0 := by linarith
  have h2 : x + t + 2 ≠ 0 := by linarith
  have ha : x + (t + 1) + 1 = x + t + 2 := by ring
  have hb : x + t + 1 + 1 = x + t + 2 := by ring
  unfold G0 b g prodShift
  simp only [Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.cast_zero, Nat.cast_one, zero_add, add_zero, one_mul, ha, hb]
  field_simp [h1, h2]
  ring

private lemma hasDerivAt_G0 {x t : ℝ} (hx : 0 ≤ x) (ht : -1 < t) :
    HasDerivAt (G0 x) (-2 * H0 x t) t := by
  have hlin : HasDerivAt (fun s : ℝ => x + s + 1) 1 t :=
    ((hasDerivAt_id t).const_add x).add_const (1 : ℝ)
  have hne : x + t + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s : ℝ => (2 * x * (x + 1)) / (x + s + 1))
      (-(2 * x * (x + 1)) / (x + t + 1) ^ 2) t := by
    refine ((hasDerivAt_const t (2 * x * (x + 1))).div hlin hne).congr_deriv ?_
    field_simp [hne]
    ring
  have h2 : HasDerivAt (fun s : ℝ => (x + 1) ^ 2 / (x + s + 1) ^ 2)
      (-2 * (x + 1) ^ 2 / (x + t + 1) ^ 3) t := by
    have hsq : HasDerivAt (fun s : ℝ => (x + s + 1) ^ 2) (2 * (x + t + 1)) t := by
      refine (hlin.pow 2).congr_deriv ?_
      ring
    refine ((hasDerivAt_const t ((x + 1) ^ 2)).div hsq (pow_ne_zero 2 hne)).congr_deriv ?_
    field_simp [hne]
    ring
  refine (h1.add h2).congr_deriv ?_
  unfold H0
  field_simp [hne]
  ring

private lemma H0_sub {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    H0 x t - H0 x (t + 1) =
      b (2 * x * (x + 1)) 0 * f 0 x t - f 1 x t := by
  have hL : HasDerivAt (fun s : ℝ => G0 x s - G0 x (s + 1))
      (-2 * H0 x t - (-2 * H0 x (t + 1))) t := by
    have h1 := hasDerivAt_G0 hx (by linarith : -1 < t)
    have h2 := (hasDerivAt_G0 hx (by linarith : -1 < t + 1)).comp_add_const t (1 : ℝ)
    exact h1.sub h2
  have hR : HasDerivAt (fun s : ℝ => b (2 * x * (x + 1)) 0 * (g 0 x s) ^ 2 - (g 1 x s) ^ 2)
      (b (2 * x * (x + 1)) 0 * (-2 * f 0 x t) - (-2 * f 1 x t)) t := by
    have h1 := (hasDerivAt_g_sq 0 hx (by linarith : -1 < t)).const_mul (b (2 * x * (x + 1)) 0)
    have h2 := hasDerivAt_g_sq 1 hx (by linarith : -1 < t)
    exact h1.sub h2
  have heq : (fun s : ℝ => G0 x s - G0 x (s + 1)) =ᶠ[𝓝 t]
      (fun s : ℝ => b (2 * x * (x + 1)) 0 * (g 0 x s) ^ 2 - (g 1 x s) ^ 2) := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with s hs
    exact G0_sub hx hs
  have huniq := (hL.congr_of_eventuallyEq heq.symm).unique hR
  linarith

private lemma H0_zero {x : ℝ} (hx : 0 ≤ x) : H0 x 0 = 1 := by
  unfold H0
  have hne : x + 1 ≠ 0 := by linarith
  simp only [add_zero]
  field_simp [hne]

private lemma tendsto_H0_zero {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun k : ℕ => H0 x (k : ℝ)) atTop (nhds 0) := by
  set C : ℝ := x * (x + 1) + (x + 1) ^ 2
  have hbound : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  refine squeeze_zero_norm (fun k => ?_) hbound
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold H0; positivity)]
  unfold H0
  have h1 : x * (x + 1) / (x + (k : ℝ) + 1) ^ 2 ≤ x * (x + 1) / ((k : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have h2 : (x + 1) ^ 2 / (x + (k : ℝ) + 1) ^ 3 ≤ (x + 1) ^ 2 / ((k : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hge1 : (1 : ℝ) ≤ x + (k : ℝ) + 1 := by linarith
    nlinarith [sq_nonneg (x + (k : ℝ) + 1)]
  have hsum : x * (x + 1) / ((k : ℝ) + 1) + (x + 1) ^ 2 / ((k : ℝ) + 1) = C / ((k : ℝ) + 1) := by
    simp only [C]
    ring
  linarith

private lemma base_identity {x : ℝ} (hx : 0 ≤ x) :
    b (2 * x * (x + 1)) 0 * R 0 x - R 1 x = 1 := by
  have hsum0 := (summable_f 0 hx).mul_left (b (2 * x * (x + 1)) 0)
  have hsum1 := summable_f 1 hx
  have hcomb : HasSum (fun k : ℕ => b (2 * x * (x + 1)) 0 * f 0 x (k : ℝ) - f 1 x (k : ℝ))
      (b (2 * x * (x + 1)) 0 * R 0 x - R 1 x) := by
    have := hsum0.hasSum.sub hsum1.hasSum
    simpa [R, tsum_mul_left] using this
  have ht1 := hcomb.tendsto_sum_nat
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (b (2 * x * (x + 1)) 0 * f 0 x (k : ℝ) - f 1 x (k : ℝ))) =
        1 - H0 x (N : ℝ) := by
    intro N
    have hcongr : (∑ k ∈ Finset.range N,
          (b (2 * x * (x + 1)) 0 * f 0 x (k : ℝ) - f 1 x (k : ℝ))) =
        ∑ k ∈ Finset.range N, (H0 x (k : ℝ) - H0 x ((k + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k _
      have := H0_sub hx (Nat.cast_nonneg k)
      push_cast
      linarith
    rw [hcongr, Finset.sum_range_sub' (fun k : ℕ => H0 x (k : ℝ)) N, Nat.cast_zero, H0_zero hx]
  have ht2 : Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N, (b (2 * x * (x + 1)) 0 * f 0 x (k : ℝ) - f 1 x (k : ℝ)))
      atTop (nhds 1) := by
    simp_rw [htele]
    simpa using tendsto_const_nhds.sub (tendsto_H0_zero hx)
  exact tendsto_nhds_unique ht1 ht2

end BaseIdentity

section RecurrenceIdentity

private def Qpoly (m : ℕ) (x t : ℝ) : ℝ :=
  (2 * x + 1) * t ^ 2
    + ((6 * x + 4) * (m : ℝ) + 2 * (x + 1) ^ 2) * t
    + (4 * x + 3) * (m : ℝ) ^ 2 + 3 * (x + 1) ^ 2 * (m : ℝ)

private def Wpoly (m : ℕ) (x t : ℝ) : ℝ := t ^ 2 * Qpoly m x t

private def WpolyDeriv (m : ℕ) (x t : ℝ) : ℝ :=
  4 * (2 * x + 1) * t ^ 3
    + 3 * ((6 * x + 4) * (m : ℝ) + 2 * (x + 1) ^ 2) * t ^ 2
    + 2 * ((4 * x + 3) * (m : ℝ) ^ 2 + 3 * (x + 1) ^ 2 * (m : ℝ)) * t

private def uAux (n : ℕ) (x t : ℝ) : ℝ :=
  prodShift n 0 t / prodShift (n + 2) x t

private def Fcert (n : ℕ) (x t : ℝ) : ℝ :=
  (uAux n x t) ^ 2 * Wpoly (n + 1) x t

private def Hcert (n : ℕ) (x t : ℝ) : ℝ :=
  -(1 / 2) * ((uAux n x t) ^ 2 *
    (WpolyDeriv (n + 1) x t +
      2 * Wpoly (n + 1) x t * (sumInvShift n 0 t - sumInvShift (n + 2) x t)))

private lemma uAux_eq_g_div (n : ℕ) (x t : ℝ) :
    uAux n x t = g n x t / (x + t + (n : ℝ) + 2) := by
  unfold uAux g
  rw [prodShift_succ (n + 1) x t]
  have h : x + t + ((n + 1 : ℕ) : ℝ) + 1 = x + t + (n : ℝ) + 2 := by push_cast; ring
  rw [h, ← div_div]

private lemma mul_uAux_add_one (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : -1 < t) :
    (t + 1) * uAux n x (t + 1) =
      g n x t * (t + (n : ℝ) + 1) * (x + t + 1) /
        ((x + t + (n : ℝ) + 2) * (x + t + (n : ℝ) + 3)) := by
  rw [uAux_eq_g_div, mul_div_assoc', mul_g_add_one n hx ht]
  have h : x + (t + 1) + (n : ℝ) + 2 = x + t + (n : ℝ) + 3 := by ring
  rw [h, div_div]

private lemma Fcert_sub (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : -1 < t) :
    Fcert n x t - Fcert n x (t + 1) =
      ((n : ℝ) + 2) ^ 3 * (g (n + 2) x t) ^ 2
        - b (2 * x * (x + 1)) (n + 1) * (g (n + 1) x t) ^ 2
        + ((n : ℝ) + 1) ^ 3 * (g n x t) ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd2 : x + t + (n : ℝ) + 2 ≠ 0 := by linarith
  have hd3 : x + t + (n : ℝ) + 3 ≠ 0 := by linarith
  have hF0 : Fcert n x t =
      (g n x t) ^ 2 * t ^ 2 * Qpoly (n + 1) x t / (x + t + (n : ℝ) + 2) ^ 2 := by
    unfold Fcert Wpoly
    rw [uAux_eq_g_div]
    field_simp [hd2]
  have hF1 : Fcert n x (t + 1) =
      (g n x t) ^ 2 * (t + (n : ℝ) + 1) ^ 2 * (x + t + 1) ^ 2 * Qpoly (n + 1) x (t + 1) /
        ((x + t + (n : ℝ) + 2) ^ 2 * (x + t + (n : ℝ) + 3) ^ 2) := by
    unfold Fcert Wpoly
    have hsq : (uAux n x (t + 1)) ^ 2 * (t + 1) ^ 2 = ((t + 1) * uAux n x (t + 1)) ^ 2 := by ring
    calc (uAux n x (t + 1)) ^ 2 * ((t + 1) ^ 2 * Qpoly (n + 1) x (t + 1))
        = ((uAux n x (t + 1)) ^ 2 * (t + 1) ^ 2) * Qpoly (n + 1) x (t + 1) := by ring
      _ = ((t + 1) * uAux n x (t + 1)) ^ 2 * Qpoly (n + 1) x (t + 1) := by rw [hsq]
      _ = (g n x t * (t + (n : ℝ) + 1) * (x + t + 1) /
            ((x + t + (n : ℝ) + 2) * (x + t + (n : ℝ) + 3))) ^ 2 *
            Qpoly (n + 1) x (t + 1) := by rw [mul_uAux_add_one n hx ht]
      _ = (g n x t) ^ 2 * (t + (n : ℝ) + 1) ^ 2 * (x + t + 1) ^ 2 * Qpoly (n + 1) x (t + 1) /
            ((x + t + (n : ℝ) + 2) ^ 2 * (x + t + (n : ℝ) + 3) ^ 2) := by
          field_simp [hd2, hd3]
  have hg1 : g (n + 1) x t = g n x t * (t + (n : ℝ) + 1) / (x + t + (n : ℝ) + 2) :=
    g_succ n x t
  have hg2 : g (n + 2) x t =
      g n x t * (t + (n : ℝ) + 1) * (t + (n : ℝ) + 2) /
        ((x + t + (n : ℝ) + 2) * (x + t + (n : ℝ) + 3)) := by
    have h3 : x + t + ((n + 1 : ℕ) : ℝ) + 2 = x + t + (n : ℝ) + 3 := by push_cast; ring
    have h4 : t + ((n + 1 : ℕ) : ℝ) + 1 = t + (n : ℝ) + 2 := by push_cast; ring
    rw [g_succ (n + 1) x t, hg1, h3, h4]
    field_simp [hd2, hd3]
  rw [hF0, hF1, hg2, hg1]
  unfold Qpoly b
  push_cast
  field_simp [hd2, hd3]
  ring

private lemma hasDerivAt_Wpoly (m : ℕ) (x t : ℝ) :
    HasDerivAt (Wpoly m x) (WpolyDeriv m x t) t := by
  set A : ℝ := 2 * x + 1
  set B : ℝ := (6 * x + 4) * (m : ℝ) + 2 * (x + 1) ^ 2
  set C : ℝ := (4 * x + 3) * (m : ℝ) ^ 2 + 3 * (x + 1) ^ 2 * (m : ℝ)
  have hfun : Wpoly m x = fun s : ℝ => A * s ^ 4 + B * s ^ 3 + C * s ^ 2 := by
    ext s
    unfold Wpoly Qpoly
    simp only [A, B, C]
    ring
  rw [hfun]
  have h4 : HasDerivAt (fun s : ℝ => A * s ^ 4) (A * (4 * t ^ 3)) t := by
    refine (((hasDerivAt_id t).pow 4).const_mul A).congr_deriv ?_
    simp only [id_eq]
    ring
  have h3 : HasDerivAt (fun s : ℝ => B * s ^ 3) (B * (3 * t ^ 2)) t := by
    refine (((hasDerivAt_id t).pow 3).const_mul B).congr_deriv ?_
    simp only [id_eq]
    ring
  have h2 : HasDerivAt (fun s : ℝ => C * s ^ 2) (C * (2 * t)) t := by
    refine (((hasDerivAt_id t).pow 2).const_mul C).congr_deriv ?_
    simp only [id_eq]
    ring
  refine ((h4.add h3).add h2).congr_deriv ?_
  unfold WpolyDeriv
  simp only [A, B, C]
  ring

private lemma hasDerivAt_Fcert (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : -1 < t) :
    HasDerivAt (Fcert n x) (-2 * Hcert n x t) t := by
  have hu : HasDerivAt (uAux n x)
      (uAux n x t * (sumInvShift n 0 t - sumInvShift (n + 2) x t)) t :=
    hasDerivAt_prodShift_div n (n + 2) hx ht
  have hu2 : HasDerivAt (fun s : ℝ => (uAux n x s) ^ 2)
      (2 * (uAux n x t) ^ 2 * (sumInvShift n 0 t - sumInvShift (n + 2) x t)) t := by
    refine (hu.pow 2).congr_deriv ?_
    ring
  have hW := hasDerivAt_Wpoly (n + 1) x t
  refine (hu2.mul hW).congr_deriv ?_
  unfold Hcert
  ring

private lemma Hcert_sub (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    Hcert n x t - Hcert n x (t + 1) =
      ((n : ℝ) + 2) ^ 3 * f (n + 2) x t
        - b (2 * x * (x + 1)) (n + 1) * f (n + 1) x t
        + ((n : ℝ) + 1) ^ 3 * f n x t := by
  have hL : HasDerivAt (fun s : ℝ => Fcert n x s - Fcert n x (s + 1))
      (-2 * Hcert n x t - (-2 * Hcert n x (t + 1))) t := by
    have h1 := hasDerivAt_Fcert n hx (by linarith : -1 < t)
    have h2 := (hasDerivAt_Fcert n hx (by linarith : -1 < t + 1)).comp_add_const t (1 : ℝ)
    exact h1.sub h2
  have hR : HasDerivAt (fun s : ℝ =>
        ((n : ℝ) + 2) ^ 3 * (g (n + 2) x s) ^ 2
          - b (2 * x * (x + 1)) (n + 1) * (g (n + 1) x s) ^ 2
          + ((n : ℝ) + 1) ^ 3 * (g n x s) ^ 2)
      (((n : ℝ) + 2) ^ 3 * (-2 * f (n + 2) x t)
        - b (2 * x * (x + 1)) (n + 1) * (-2 * f (n + 1) x t)
        + ((n : ℝ) + 1) ^ 3 * (-2 * f n x t)) t := by
    have h2 := (hasDerivAt_g_sq (n + 2) hx (by linarith : -1 < t)).const_mul (((n : ℝ) + 2) ^ 3)
    have h1 := (hasDerivAt_g_sq (n + 1) hx (by linarith : -1 < t)).const_mul
      (b (2 * x * (x + 1)) (n + 1))
    have h0 := (hasDerivAt_g_sq n hx (by linarith : -1 < t)).const_mul (((n : ℝ) + 1) ^ 3)
    exact (h2.sub h1).add h0
  have heq : (fun s : ℝ => Fcert n x s - Fcert n x (s + 1)) =ᶠ[𝓝 t]
      (fun s : ℝ =>
        ((n : ℝ) + 2) ^ 3 * (g (n + 2) x s) ^ 2
          - b (2 * x * (x + 1)) (n + 1) * (g (n + 1) x s) ^ 2
          + ((n : ℝ) + 1) ^ 3 * (g n x s) ^ 2) := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with s hs
    exact Fcert_sub n hx hs
  have huniq := (hL.congr_of_eventuallyEq heq.symm).unique hR
  linarith

private lemma Hcert_zero (n : ℕ) (x : ℝ) : Hcert n x 0 = 0 := by
  simp [Hcert, Wpoly, WpolyDeriv]

private lemma sumInvShift_abs_le (m : ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    |sumInvShift m c t| ≤ (m : ℝ) / (t + 1) := by
  unfold sumInvShift
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)]
  calc ∑ j ∈ Finset.range m, (1 / (c + t + (j : ℝ) + 1))
      ≤ ∑ _j ∈ Finset.range m, (1 / (t + 1)) := by
        apply Finset.sum_le_sum
        intro j _
        apply one_div_le_one_div_of_le (by positivity)
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
    _ = (m : ℝ) / (t + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma tendsto_Hcert_zero (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun k : ℕ => Hcert n x (k : ℝ)) atTop (nhds 0) := by
  set A : ℝ := 2 * x + 1
  set B : ℝ := (6 * x + 4) * ((n + 1 : ℕ) : ℝ) + 2 * (x + 1) ^ 2
  set C : ℝ := (4 * x + 3) * ((n + 1 : ℕ) : ℝ) ^ 2 + 3 * (x + 1) ^ 2 * ((n + 1 : ℕ) : ℝ)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  set M : ℝ := (1 / 2) * ((4 * A + 3 * B + 2 * C) + 2 * (A + B + C) * (2 * (n : ℝ) + 2))
  have hbound : Tendsto (fun k : ℕ => M / ((k : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  refine squeeze_zero_norm (fun k => ?_) hbound
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ht1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hu_le : (uAux n x (k : ℝ)) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 4 := by
    rw [uAux_eq_g_div]
    rcases g_bounds n hx hk with ⟨hg0, hg1⟩
    have hg1' : g n x (k : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
      le_trans hg1 (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hd1 : 1 / (x + (k : ℝ) + (n : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h0 : 0 ≤ g n x (k : ℝ) / (x + (k : ℝ) + (n : ℝ) + 2) := by positivity
    have h1 : g n x (k : ℝ) / (x + (k : ℝ) + (n : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
      rw [div_eq_mul_one_div]
      calc g n x (k : ℝ) * (1 / (x + (k : ℝ) + (n : ℝ) + 2))
          ≤ (1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) :=
            mul_le_mul hg1' hd1 (by positivity) (by positivity)
        _ = 1 / ((k : ℝ) + 1) ^ 2 := by rw [one_div_mul_one_div, sq]
    have := mul_le_mul h1 h1 h0 (by positivity)
    calc (g n x (k : ℝ) / (x + (k : ℝ) + (n : ℝ) + 2)) ^ 2
        = (g n x (k : ℝ) / (x + (k : ℝ) + (n : ℝ) + 2)) *
            (g n x (k : ℝ) / (x + (k : ℝ) + (n : ℝ) + 2)) := sq _
      _ ≤ (1 / ((k : ℝ) + 1) ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := this
      _ = 1 / ((k : ℝ) + 1) ^ 4 := by
          rw [one_div_mul_one_div]
          have : ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) ^ 4 := by ring
          rw [this]
  have hWd : |WpolyDeriv (n + 1) x (k : ℝ)| ≤ (4 * A + 3 * B + 2 * C) * ((k : ℝ) + 1) ^ 3 := by
    have hpos : 0 ≤ WpolyDeriv (n + 1) x (k : ℝ) := by
      unfold WpolyDeriv
      positivity
    rw [abs_of_nonneg hpos]
    unfold WpolyDeriv
    have h1 : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
    have h2 : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
    have h3 : (k : ℝ) ^ 3 ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
    have : 4 * A * (k : ℝ) ^ 3 + 3 * B * (k : ℝ) ^ 2 + 2 * C * (k : ℝ) ≤
        (4 * A + 3 * B + 2 * C) * ((k : ℝ) + 1) ^ 3 := by
      nlinarith
    simpa only [A, B, C] using this
  have hW : |Wpoly (n + 1) x (k : ℝ)| ≤ (A + B + C) * ((k : ℝ) + 1) ^ 4 := by
    have hpos : 0 ≤ Wpoly (n + 1) x (k : ℝ) := by
      unfold Wpoly Qpoly
      positivity
    rw [abs_of_nonneg hpos]
    have hrew : Wpoly (n + 1) x (k : ℝ) =
        A * (k : ℝ) ^ 4 + B * (k : ℝ) ^ 3 + C * (k : ℝ) ^ 2 := by
      unfold Wpoly Qpoly
      simp only [A, B, C]
      ring
    rw [hrew]
    have h2 : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := by
      have : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    have h3 : (k : ℝ) ^ 3 ≤ ((k : ℝ) + 1) ^ 4 := by
      have : (k : ℝ) ^ 3 ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    have h4 : (k : ℝ) ^ 4 ≤ ((k : ℝ) + 1) ^ 4 := by
      have hsq : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (k : ℝ), sq_nonneg ((k : ℝ) + 1)]
    nlinarith
  have hS : |sumInvShift n 0 (k : ℝ) - sumInvShift (n + 2) x (k : ℝ)| ≤
      (2 * (n : ℝ) + 2) / ((k : ℝ) + 1) := by
    have h1 := sumInvShift_abs_le n (le_refl (0 : ℝ)) hk
    have h2 := sumInvShift_abs_le (n + 2) hx hk
    calc |sumInvShift n 0 (k : ℝ) - sumInvShift (n + 2) x (k : ℝ)|
        ≤ |sumInvShift n 0 (k : ℝ)| + |sumInvShift (n + 2) x (k : ℝ)| := abs_sub _ _
      _ ≤ (n : ℝ) / ((k : ℝ) + 1) + ((n + 2 : ℕ) : ℝ) / ((k : ℝ) + 1) := add_le_add h1 h2
      _ = (2 * (n : ℝ) + 2) / ((k : ℝ) + 1) := by push_cast; ring
  have hbrack :
      |WpolyDeriv (n + 1) x (k : ℝ) +
          2 * Wpoly (n + 1) x (k : ℝ) *
            (sumInvShift n 0 (k : ℝ) - sumInvShift (n + 2) x (k : ℝ))| ≤
        ((4 * A + 3 * B + 2 * C) + 2 * (A + B + C) * (2 * (n : ℝ) + 2)) *
          ((k : ℝ) + 1) ^ 3 := by
    have hprod :
        |2 * Wpoly (n + 1) x (k : ℝ) *
            (sumInvShift n 0 (k : ℝ) - sumInvShift (n + 2) x (k : ℝ))| ≤
          2 * ((A + B + C) * ((k : ℝ) + 1) ^ 4) * ((2 * (n : ℝ) + 2) / ((k : ℝ) + 1)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hm := mul_le_mul hW hS (abs_nonneg _) (by positivity)
      linarith
    have hsimp : 2 * ((A + B + C) * ((k : ℝ) + 1) ^ 4) * ((2 * (n : ℝ) + 2) / ((k : ℝ) + 1)) =
        2 * (A + B + C) * (2 * (n : ℝ) + 2) * ((k : ℝ) + 1) ^ 3 := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hk1]
    have htri := abs_add_le (WpolyDeriv (n + 1) x (k : ℝ))
      (2 * Wpoly (n + 1) x (k : ℝ) *
        (sumInvShift n 0 (k : ℝ) - sumInvShift (n + 2) x (k : ℝ)))
    linarith
  rw [Real.norm_eq_abs]
  unfold Hcert
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hmul := mul_le_mul hu_le hbrack (abs_nonneg _) (by positivity)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by linarith
  have hfin : (1 / 2) * ((1 / ((k : ℝ) + 1) ^ 4) *
      (((4 * A + 3 * B + 2 * C) + 2 * (A + B + C) * (2 * (n : ℝ) + 2)) *
        ((k : ℝ) + 1) ^ 3)) = M / ((k : ℝ) + 1) := by
    simp only [M]
    field_simp [hk1]
  linarith

private lemma R_rec (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((n : ℝ) + 2) ^ 3 * R (n + 2) x - b (2 * x * (x + 1)) (n + 1) * R (n + 1) x +
      ((n : ℝ) + 1) ^ 3 * R n x = 0 := by
  have hs2 := (summable_f (n + 2) hx).mul_left (((n : ℝ) + 2) ^ 3)
  have hs1 := (summable_f (n + 1) hx).mul_left (b (2 * x * (x + 1)) (n + 1))
  have hs0 := (summable_f n hx).mul_left (((n : ℝ) + 1) ^ 3)
  have hcomb : HasSum (fun k : ℕ =>
      ((n : ℝ) + 2) ^ 3 * f (n + 2) x (k : ℝ)
        - b (2 * x * (x + 1)) (n + 1) * f (n + 1) x (k : ℝ)
        + ((n : ℝ) + 1) ^ 3 * f n x (k : ℝ))
      (((n : ℝ) + 2) ^ 3 * R (n + 2) x
        - b (2 * x * (x + 1)) (n + 1) * R (n + 1) x
        + ((n : ℝ) + 1) ^ 3 * R n x) := by
    have := (hs2.hasSum.sub hs1.hasSum).add hs0.hasSum
    simpa [R, tsum_mul_left] using this
  have ht1 := hcomb.tendsto_sum_nat
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (
        ((n : ℝ) + 2) ^ 3 * f (n + 2) x (k : ℝ)
          - b (2 * x * (x + 1)) (n + 1) * f (n + 1) x (k : ℝ)
          + ((n : ℝ) + 1) ^ 3 * f n x (k : ℝ))) = -Hcert n x (N : ℝ) := by
    intro N
    have hcongr : (∑ k ∈ Finset.range N, (
          ((n : ℝ) + 2) ^ 3 * f (n + 2) x (k : ℝ)
            - b (2 * x * (x + 1)) (n + 1) * f (n + 1) x (k : ℝ)
            + ((n : ℝ) + 1) ^ 3 * f n x (k : ℝ))) =
        ∑ k ∈ Finset.range N, (Hcert n x (k : ℝ) - Hcert n x ((k + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k _
      have := Hcert_sub n hx (Nat.cast_nonneg k)
      push_cast
      linarith
    rw [hcongr, Finset.sum_range_sub' (fun k : ℕ => Hcert n x (k : ℝ)) N,
      Nat.cast_zero, Hcert_zero, zero_sub]
  have ht2 : Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N, (
        ((n : ℝ) + 2) ^ 3 * f (n + 2) x (k : ℝ)
          - b (2 * x * (x + 1)) (n + 1) * f (n + 1) x (k : ℝ)
          + ((n : ℝ) + 1) ^ 3 * f n x (k : ℝ)))
      atTop (nhds 0) := by
    simp_rw [htele]
    simpa using (tendsto_Hcert_zero n hx).neg
  exact tendsto_nhds_unique ht1 ht2

end RecurrenceIdentity

section MainTheorem

private noncomputable def rSeq (n : ℕ) (x : ℝ) : ℝ :=
  ((n.factorial : ℝ) ^ 3) * R n x

private lemma rSeq_rec (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    rSeq (n + 2) x =
      b (2 * x * (x + 1)) (n + 1) * rSeq (n + 1) x - ((n : ℝ) + 1) ^ 6 * rSeq n x := by
  have hR := R_rec n hx
  have h1 : (((n + 1).factorial : ℝ) ^ 3) = ((n : ℝ) + 1) ^ 3 * ((n.factorial : ℝ) ^ 3) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h2 : (((n + 2).factorial : ℝ) ^ 3) = ((n : ℝ) + 2) ^ 3 * (((n + 1).factorial : ℝ) ^ 3) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  unfold rSeq
  rw [h2]
  have hmul : (((n + 1).factorial : ℝ) ^ 3) * (
      ((n : ℝ) + 2) ^ 3 * R (n + 2) x - b (2 * x * (x + 1)) (n + 1) * R (n + 1) x +
        ((n : ℝ) + 1) ^ 3 * R n x) = 0 := by
    rw [hR, mul_zero]
  have hterm : (((n + 1).factorial : ℝ) ^ 3) * (((n : ℝ) + 1) ^ 3 * R n x) =
      ((n : ℝ) + 1) ^ 6 * (((n.factorial : ℝ) ^ 3) * R n x) := by
    rw [h1]
    ring
  linarith

private lemma rSeq_eq {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, rSeq n x = q (2 * x * (x + 1)) n * R 0 x - p (2 * x * (x + 1)) n
  | 0 => by
    simp [rSeq, q, p, u]
  | 1 => by
    simp only [rSeq, Nat.factorial_one, Nat.cast_one, one_pow, one_mul, q, p, u]
    have hb := base_identity hx
    linarith
  | n + 2 => by
    have ih1 := rSeq_eq hx (n + 1)
    have ih0 := rSeq_eq hx n
    rw [rSeq_rec n hx, ih1, ih0, q_rec, p_rec]
    ring

theorem main_proof : ∀ x : ℝ, 0 ≤ x →
    Tendsto (fun m : ℕ => 1 / T (2 * x * (x + 1)) 0 m) atTop
      (nhds (∑' k : ℕ, 1 / (x + ((k : ℝ) + 1)) ^ 3)) := by
  intro x hx
  set v : ℝ := 2 * x * (x + 1)
  have hv : 0 ≤ v := by positivity
  rw [← R_zero x]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hR : Tendsto (fun m : ℕ => |R (m + 1) x|) atTop (nhds 0) := by
    have hshift := (tendsto_R_zero hx).comp (tendsto_add_atTop_nat 1)
    simpa [Real.norm_eq_abs] using hshift.norm
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hR
  rw [Real.norm_eq_abs, one_div_T_eq hv m]
  have hq_ge : (((m + 1).factorial : ℝ) ^ 3) ≤ q v (m + 1) := q_ge_fact_cube hv (m + 1)
  have hfac_pos : (0 : ℝ) < (((m + 1).factorial : ℝ) ^ 3) := by positivity
  have hq_pos : 0 < q v (m + 1) := lt_of_lt_of_le hfac_pos hq_ge
  have hdiff : p v (m + 1) / q v (m + 1) - R 0 x =
      -(rSeq (m + 1) x / q v (m + 1)) := by
    have hr := rSeq_eq hx (m + 1)
    field_simp [hq_pos.ne']
    linarith
  rw [hdiff, abs_neg, abs_div, abs_of_pos hq_pos]
  unfold rSeq
  rw [abs_mul, abs_of_pos hfac_pos, mul_div_right_comm]
  have hratio : (((m + 1).factorial : ℝ) ^ 3) / q v (m + 1) ≤ 1 :=
    (div_le_one hq_pos).mpr hq_ge
  calc (((m + 1).factorial : ℝ) ^ 3) / q v (m + 1) * |R (m + 1) x|
      ≤ 1 * |R (m + 1) x| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
    _ = |R (m + 1) x| := one_mul _

end MainTheorem

end

end OMA.P_mo_462327

theorem OMA.solution : type_of% @OMA.S_mo_462327.main :=
  OMA.P_mo_462327.main_proof
