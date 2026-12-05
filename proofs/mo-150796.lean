import OMAStatements.S_mo_150796

namespace OMA.S_mo_150796_Proof

open OMA.S_mo_150796

private noncomputable def q (m : ℝ) (i : ℕ) : ℝ := m ^ i / (i.factorial : ℝ)

private lemma factorial_mul_le (d b c : ℕ) (hbc : b ≤ c) :
    (b + d).factorial * c.factorial ≤ (c + d).factorial * b.factorial := by
  induction d with
  | zero =>
    simp [mul_comm]
  | succ d ih =>
    have h1 : (b + (d + 1)).factorial * c.factorial =
        (b + d + 1) * ((b + d).factorial * c.factorial) := by
      rw [← Nat.add_assoc, Nat.factorial_succ, mul_assoc]
    have h2 : (c + (d + 1)).factorial * b.factorial =
        (c + d + 1) * ((c + d).factorial * b.factorial) := by
      rw [← Nat.add_assoc, Nat.factorial_succ, mul_assoc]
    rw [h1, h2]
    exact Nat.mul_le_mul (by omega) ih

private lemma factorial_ineq {x k b : ℕ} (hbx : b < x) (hbk : b ≤ k) :
    x.factorial * (k + 1).factorial ≤ (k - b + x + 1).factorial * b.factorial := by
  have h := factorial_mul_le (x - b) b (k + 1) (by omega)
  have h1 : b + (x - b) = x := by omega
  have h2 : k + 1 + (x - b) = k - b + x + 1 := by omega
  rwa [h1, h2] at h

private lemma q_mul_le {m : ℝ} (hm : 0 < m) {x k b : ℕ} (hbx : b < x) (hbk : b ≤ k) :
    q m (k - b + x + 1) * q m b ≤ q m x * q m (k + 1) := by
  unfold q
  have hpow1 : m ^ (k - b + x + 1) * m ^ b = m ^ (x + (k + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : m ^ x * m ^ (k + 1) = m ^ (x + (k + 1)) := by
    rw [← pow_add]
  rw [div_mul_div_comm, div_mul_div_comm, hpow1, hpow2]
  have hpos : (0 : ℝ) < (x.factorial : ℝ) * ((k + 1).factorial : ℝ) := by positivity
  have hle : (x.factorial : ℝ) * ((k + 1).factorial : ℝ) ≤
      ((k - b + x + 1).factorial : ℝ) * (b.factorial : ℝ) := by
    exact_mod_cast factorial_ineq hbx hbk
  exact div_le_div_of_nonneg_left (by positivity) hpos hle

private lemma summable_q (m : ℝ) : Summable (q m) :=
  Real.summable_pow_div_factorial m

private lemma summable_q_shift (m : ℝ) (c : ℕ) : Summable (fun i : ℕ => q m (i + c)) :=
  (summable_nat_add_iff c).mpr (summable_q m)

private lemma summable_min_q {m : ℝ} (hm : 0 < m) (x : ℕ) :
    Summable (fun i : ℕ => ((min (i + 1) x : ℕ) : ℝ) * q m (i + 1)) := by
  have hbase : Summable (fun i : ℕ => (x : ℝ) * q m (i + 1)) :=
    (summable_q_shift m 1).mul_left (x : ℝ)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hbase
  · have hq : 0 ≤ q m (i + 1) := by unfold q; positivity
    positivity
  · have hq : 0 ≤ q m (i + 1) := by unfold q; positivity
    have hmin : ((min (i + 1) x : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.min_le_right _ _
    exact mul_le_mul_of_nonneg_right hmin hq

private lemma q_ineq {m : ℝ} (hm : 0 < m) (x : ℕ) :
    (∑' i : ℕ, q m (i + x + 1)) * (∑ b ∈ Finset.range x, q m b) ≤
      q m x * ∑' k : ℕ, ((min (k + 1) x : ℕ) : ℝ) * q m (k + 1) := by
  let f : ℕ → ℕ → ℝ := fun b k => if b ≤ k then q m (k - b + x + 1) * q m b else 0
  have hf_shift : ∀ b i : ℕ, f b (i + b) = q m (i + x + 1) * q m b := by
    intro b i
    simp [f]
  have hf_sum : ∀ b : ℕ, Summable (f b) := by
    intro b
    rw [← summable_nat_add_iff b]
    have h1 : (fun i : ℕ => f b (i + b)) = (fun i : ℕ => q m (i + x + 1) * q m b) := by
      ext i
      exact hf_shift b i
    rw [h1]
    exact (summable_q_shift m (x + 1)).mul_right (q m b)
  have hf_tsum : ∀ b : ℕ, (∑' i : ℕ, q m (i + x + 1)) * q m b = ∑' k : ℕ, f b k := by
    intro b
    have hsplit := (hf_sum b).sum_add_tsum_nat_add b
    have hzero : ∑ k ∈ Finset.range b, f b k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      simp [f, show ¬ b ≤ k by omega]
    rw [hzero, zero_add] at hsplit
    rw [← hsplit, ← tsum_mul_right]
    congr 1
    ext i
    exact (hf_shift b i).symm
  have hlhs :
      (∑' i : ℕ, q m (i + x + 1)) * (∑ b ∈ Finset.range x, q m b) =
        ∑' k : ℕ, ∑ b ∈ Finset.range x, f b k := by
    rw [Finset.mul_sum]
    calc
      ∑ b ∈ Finset.range x, (∑' i : ℕ, q m (i + x + 1)) * q m b
          = ∑ b ∈ Finset.range x, ∑' k : ℕ, f b k := by
              refine Finset.sum_congr rfl ?_
              intro b _
              exact hf_tsum b
      _ = ∑' k : ℕ, ∑ b ∈ Finset.range x, f b k := by
              rw [Summable.tsum_finsetSum (fun b _ => hf_sum b)]
  have hrhs :
      q m x * ∑' k : ℕ, ((min (k + 1) x : ℕ) : ℝ) * q m (k + 1) =
        ∑' k : ℕ, q m x * (((min (k + 1) x : ℕ) : ℝ) * q m (k + 1)) := by
    rw [← tsum_mul_left]
  rw [hlhs, hrhs]
  refine Summable.tsum_le_tsum (fun k => ?_)
    (summable_sum (fun b _ => hf_sum b))
    ((summable_min_q hm x).mul_left (q m x))
  have hfilter : (Finset.range x).filter (fun b => b ≤ k) = Finset.range (min (k + 1) x) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    omega
  calc
    ∑ b ∈ Finset.range x, f b k
        = ∑ b ∈ (Finset.range x).filter (fun b => b ≤ k), q m (k - b + x + 1) * q m b := by
            rw [Finset.sum_filter]
    _ = ∑ b ∈ Finset.range (min (k + 1) x), q m (k - b + x + 1) * q m b := by
            rw [hfilter]
    _ ≤ ∑ _b ∈ Finset.range (min (k + 1) x), (q m x * q m (k + 1)) := by
            refine Finset.sum_le_sum ?_
            intro b hb
            rw [Finset.mem_range, lt_min_iff] at hb
            exact q_mul_le hm hb.2 (by omega)
    _ = q m x * (((min (k + 1) x : ℕ) : ℝ) * q m (k + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring

end OMA.S_mo_150796_Proof

theorem OMA.solution : type_of% @OMA.S_mo_150796.main := by
  intro m x hm
  have hp : ∀ i : ℕ, OMA.S_mo_150796.p m i = OMA.S_mo_150796_Proof.q m i * Real.exp (-m) :=
    fun _ => rfl
  simp_rw [hp]
  rw [tsum_mul_right, ← Finset.sum_mul]
  have h1 :
      (∑' i : ℕ, ((min (i + 1) x : ℕ) : ℝ) * (OMA.S_mo_150796_Proof.q m (i + 1) * Real.exp (-m))) =
        (∑' i : ℕ, ((min (i + 1) x : ℕ) : ℝ) * OMA.S_mo_150796_Proof.q m (i + 1)) * Real.exp (-m) := by
    rw [← tsum_mul_right]
    congr 1
    ext i
    ring
  rw [h1]
  have hq := OMA.S_mo_150796_Proof.q_ineq hm x
  have hexp : 0 ≤ Real.exp (-m) * Real.exp (-m) := by positivity
  calc
    (∑' i : ℕ, OMA.S_mo_150796_Proof.q m (i + x + 1)) * Real.exp (-m) *
        ((∑ i ∈ Finset.range x, OMA.S_mo_150796_Proof.q m i) * Real.exp (-m))
        = (∑' i : ℕ, OMA.S_mo_150796_Proof.q m (i + x + 1)) *
            (∑ i ∈ Finset.range x, OMA.S_mo_150796_Proof.q m i) *
            (Real.exp (-m) * Real.exp (-m)) := by ring
    _ ≤ OMA.S_mo_150796_Proof.q m x *
            (∑' i : ℕ, ((min (i + 1) x : ℕ) : ℝ) * OMA.S_mo_150796_Proof.q m (i + 1)) *
            (Real.exp (-m) * Real.exp (-m)) :=
        mul_le_mul_of_nonneg_right hq hexp
    _ = OMA.S_mo_150796_Proof.q m x * Real.exp (-m) *
            ((∑' i : ℕ, ((min (i + 1) x : ℕ) : ℝ) * OMA.S_mo_150796_Proof.q m (i + 1)) *
              Real.exp (-m)) := by ring
