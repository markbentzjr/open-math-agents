import FormalConjectures.Mathoverflow.«17560»

/-! Shorter proof of `Mathoverflow17560.mathoverflow_17560.variants.all_nats`. -/

open Real Set Finset Filter Topology

private def delta : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, t => f t
  | k + 1, f, t => delta k (fun s => f (s + 1) - f s) t

private lemma delta_int (k N : ℕ) (f : ℝ → ℝ) (hf : ∀ i : ℕ, ∃ z : ℤ, f (↑N + ↑i) = z) :
    ∃ z : ℤ, delta k f ↑N = z := by
  induction k generalizing f with
  | zero => simpa [delta] using hf 0
  | succ k ih =>
    refine ih _ fun i => ?_
    obtain ⟨z1, r3⟩ := hf (i + 1); obtain ⟨z0, q4⟩ := hf i
    exact ⟨z1 - z0, by rw [show (N : ℝ) + i + 1 = N + ↑(i + 1) by push_cast; ring, r3, q4]; simp⟩

private lemma delta_has (k : ℕ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (h : ContDiffOn ℝ k f (Ioi 0)) :
    ∃ ξ, t ≤ ξ ∧ ξ ≤ t + k ∧ delta k f t = iteratedDeriv k f ξ := by
  induction k generalizing f t with
  | zero => exact ⟨t, le_rfl, by simp, by simp [delta]⟩
  | succ k ih =>
    let g := fun s => f (s + 1) - f s
    have hk : (k : WithTop ℕ∞) ≤ (k + 1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ k)
    have p3 : ContDiffOn ℝ (k + 1) (fun s => f (s + 1)) (Ioi 0) :=
      h.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hs => add_pos hs (by norm_num : (0 : ℝ) < 1)
    have hg : ContDiffOn ℝ k g (Ioi 0) := (p3.sub h).of_le hk
    obtain ⟨ξ, r5, r6, hξ⟩ := ih g ht hg
    have q2 : 0 < ξ := ht.trans_le r5
    have q5 : EqOn (iteratedDerivWithin k f (Ioi 0)) (iteratedDeriv k f) (Ioi 0) :=
      iteratedDerivWithin_of_isOpen isOpen_Ioi
    have q6 : ContinuousOn (iteratedDeriv k f) (Icc ξ (ξ + 1)) :=
      ((h.continuousOn_iteratedDerivWithin (m := k) (by exact_mod_cast Nat.le_succ k)
        (uniqueDiffOn_Ioi 0)).mono fun _ hz => q2.trans_le hz.1).congr fun _ hz =>
        (q5 (q2.trans_le hz.1)).symm
    have r7 : DifferentiableOn ℝ (iteratedDeriv k f) (Ioo ξ (ξ + 1)) :=
      ((h.differentiableOn_iteratedDerivWithin (m := k) (by exact_mod_cast Nat.lt_succ_self k)
        (uniqueDiffOn_Ioi 0)).mono fun _ hz => q2.trans hz.1).congr fun _ hz =>
        (q5 (q2.trans hz.1)).symm
    obtain ⟨c, hc, q0⟩ := exists_deriv_eq_slope (iteratedDeriv k f) (by linarith : ξ < ξ + 1) q6 r7
    have p2 : iteratedDeriv k g ξ = iteratedDeriv k f (ξ + 1) - iteratedDeriv k f ξ := by
      have p6 : 0 < ξ + 1 := by linarith
      have p0 : ContDiffAt ℝ k (fun s => f (s + 1)) ξ :=
        (((h (ξ + 1) p6).contDiffAt (Ioi_mem_nhds p6)).of_le hk).comp ξ
          (contDiffAt_id.add contDiffAt_const)
      have p9 : ContDiffAt ℝ k f ξ := ((h ξ q2).contDiffAt (Ioi_mem_nhds q2)).of_le hk
      simpa [g, show g = (fun s => f (s + 1)) - f from rfl,
        congrFun (iteratedDeriv_comp_add_const k f 1) ξ] using iteratedDeriv_sub (n := k) p0 p9
    refine ⟨c, r5.trans hc.1.le, by push_cast; linarith [hc.2], ?_⟩
    rw [delta, hξ, p2, show iteratedDeriv k f (ξ + 1) - iteratedDeriv k f ξ =
      deriv (iteratedDeriv k f) c by rw [q0, show ξ + 1 - ξ = 1 by ring, div_one], ← iteratedDeriv_succ]

theorem OMA.solution : type_of% @Mathoverflow17560.mathoverflow_17560.variants.all_nats := by
  intro x hx
  have q1 : 0 ≤ x := by
    by_contra! q8; obtain ⟨m, hm⟩ := hx 2
    have h1 := rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < ((2 : ℕ) : ℝ)) q8
    have h2 := rpow_pos_of_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ)) x
    rw [hm] at h1 h2; norm_cast at h1 h2; omega
  by_cases r2 : x = ↑⌊x⌋₊
  · exact ⟨⌊x⌋₊, r2⟩
  have q7 : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le q1) (Ne.symm r2)
  let m := ⌊x⌋₊ + 1
  have r4 : x < m := by simpa [m] using Nat.lt_floor_add_one x
  let c := ∏ i ∈ range m, (x - ↑i)
  have p1 : 0 < c := prod_pos fun i hi => by
    have : (i : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (by have := mem_range.1 hi; omega : i ≤ ⌊x⌋₊)
    linarith
  have p4 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((m : ℝ) - x)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N0, r1⟩ := tendsto_atTop_atTop.mp p4 (c + 1)
  let N := max N0 1
  have q9 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have q3 : c * (N : ℝ) ^ (x - m) < 1 := by
    rw [show x - (m : ℝ) = -((m : ℝ) - x) by ring, rpow_neg q9.le,
      mul_inv_lt_iff₀ (rpow_pos_of_pos q9 _)]
    linarith [r1 N (le_max_left _ _)]
  have iter : ∀ k t, 0 < t → iteratedDeriv k (fun s => s ^ x) t = (∏ i ∈ range k, (x - ↑i)) * t ^ (x - ↑k) := by
    intro k; induction k with
    | zero => intros; simp
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ, (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs => ih s hs).deriv_eq,
        ((hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul _).deriv, prod_range_succ,
        show x - ↑(k + 1) = x - ↑k - 1 by push_cast; ring]
      ring
  obtain ⟨ξ, r5, -, hδ⟩ := delta_has m (fun s => s ^ x) q9 <|
    (contDiff_id.contDiffOn (s := Ioi (0 : ℝ))).rpow_const_of_ne fun _ hs => ne_of_gt hs
  have r0 : 0 < ξ := q9.trans_le r5
  have p7 : delta m (fun s => s ^ x) N = c * ξ ^ (x - m) := by rw [hδ, iter m ξ r0]
  have p5 : 0 < delta m (fun s => s ^ x) N := p7 ▸ mul_pos p1 (rpow_pos_of_pos r0 _)
  have p8 : delta m (fun s => s ^ x) N < 1 := p7 ▸ (mul_le_mul_of_nonneg_left (by
    rw [rpow_def_of_pos r0, rpow_def_of_pos q9]
    exact exp_le_exp.mpr (by
      simpa [mul_comm] using mul_le_mul_of_nonpos_left (log_le_log q9 r5) (by linarith : x - m ≤ 0)))
    p1.le).trans_lt q3
  obtain ⟨z, hz⟩ := delta_int m N (fun s => s ^ x) fun i => by
    obtain ⟨a, ha⟩ := hx (N + i); exact ⟨a, by simpa [Nat.cast_add] using ha⟩
  have : 0 < z := by exact_mod_cast (by simpa [hz] using p5 : (0 : ℝ) < z)
  have : z < 1 := by exact_mod_cast (by simpa [hz] using p8 : (z : ℝ) < 1)
  omega
