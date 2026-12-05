import FormalConjectures.ErdosProblems.«675»

/-! Preserve the small prime squares by a common period and count the large-square exceptions. -/

lemma OMA.square_shift_bad_card (M a p K : ℕ) (hp : Nat.Prime p) (hc : (p * p).Coprime M) :
    (((Finset.Icc 1 K).filter (fun k => p * p ∣ a + M * k)).card : ℝ) ≤
      (K : ℝ) / (p : ℝ) ^ 2 + 1 := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.Icc 1 K).filter fun k => p * p ∣ a + M * k)
    (t := Finset.range (K / (p * p) + 1)) (· / (p * p))
    (fun k hk => by
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hk ⊢
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.2))
    (fun k hk l hl h => by
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk hl
      have : k % (p * p) = l % (p * p) := Nat.ModEq.cancel_left_of_coprime hc
        (Nat.ModEq.add_left_cancel' a (hk.2.modEq_zero_nat.trans hl.2.zero_modEq_nat))
      rw [← Nat.mod_add_div k (p * p), ← Nat.mod_add_div l (p * p), this, show k / (p * p) = l / (p * p) from h])
  rw [Finset.card_range] at h
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have : ((K / (p * p) : ℕ) : ℝ) ≤ (K : ℝ) / (p : ℝ) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hpos 2), pow_two]
    exact_mod_cast Nat.div_mul_le_self K (p * p)
  exact (Nat.cast_le (α := ℝ)).2 h |>.trans (by push_cast; linarith)

theorem OMA.solution : type_of% @Erdos675.erdos_675.variants.squarefree := by
  classical
  intro n
  obtain ⟨P, hP⟩ : ∃ P, P = 4 * (n + 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = P.factorial ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (M + n + 1) * P := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = P * J := ⟨_, rfl⟩
  have hP0 : 0 < P := by omega
  have hM0 : 0 < M := hM ▸ pow_pos (Nat.factorial_pos _) 2
  have hJ0 : 0 < J := hJ ▸ Nat.mul_pos (by omega) hP0
  have hK0 : 0 < K := hK ▸ Nat.mul_pos hP0 hJ0
  have hPJ : P ≤ J := hJ ▸ Nat.le_mul_of_pos_left P (by omega)
  let Ps := (Finset.Ioc P J).filter Nat.Prime
  let bad (p a : ℕ) := (Finset.Icc 1 K).filter fun k => p * p ∣ a + M * k
  have hsum : (∑ p ∈ Ps, ((K : ℝ) / (p : ℝ) ^ 2 + 1)) ≤ 2 * (J : ℝ) := by
    have h1 : ∑ p ∈ Ps, ((p : ℝ) ^ 2)⁻¹ ≤ (P : ℝ)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity).trans
        ((sum_Ioc_inv_sq_le_sub hP0.ne' hPJ).trans (sub_le_self _ (by positivity)))
    have h2 : (Ps.card : ℝ) ≤ J := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp : (Finset.Ioc P J).card ≤ J)
    have h3 : (K : ℝ) * (P : ℝ)⁻¹ = J := by
      rw [hK]; push_cast; field_simp [hP0.ne']
    have h4 : ∑ p ∈ Ps, ((K : ℝ) / (p : ℝ) ^ 2 + 1) = K * ∑ p ∈ Ps, ((p : ℝ) ^ 2)⁻¹ + Ps.card := by
      simp only [div_eq_mul_inv, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  let B := Ps.biUnion fun p => (Finset.Icc 1 n).biUnion (bad p)
  have hbad : (B.card : ℝ) ≤ n * (2 * J) :=
    calc _ ≤ ∑ p ∈ Ps, ∑ a ∈ Finset.Icc 1 n, ((bad p a).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ p ∈ Ps, (n : ℝ) * ((K : ℝ) / (p : ℝ) ^ 2 + 1) := Finset.sum_le_sum fun p hp => by
          obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
          have hcop : (p * p).Coprime M := by
            simpa only [pow_two, hM] using
              ((hpr.coprime_factorial_of_lt (Finset.mem_Ioc.mp hpI).1).pow_left 2).pow_right 2
          exact (Finset.sum_le_sum fun a _ => OMA.square_shift_bad_card M a p K hpr hcop).trans (by simp [mul_add])
      _ = n * ∑ p ∈ Ps, ((K : ℝ) / (p : ℝ) ^ 2 + 1) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hK' : (K : ℝ) = 4 * (n + 1) * J := by rw [hK, hP]; push_cast; ring
  obtain ⟨k, hk, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa using (by exact_mod_cast (by nlinarith : (B.card : ℝ) < K) : B.card < K) : B.card < (Finset.Icc 1 K).card)
  simp only [B, Finset.mem_biUnion, not_exists, not_and, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc, bad, Ps] at hnot hk
  refine ⟨M * k, Nat.mul_pos hM0 (by omega), fun a ha han => ?_⟩
  change Squarefree a ↔ Squarefree (a + M * k)
  rw [Nat.squarefree_iff_prime_squarefree, Nat.squarefree_iff_prime_squarefree]
  refine forall_congr' fun p => imp_congr_right fun hp => not_congr ?_
  by_cases hpP : p ≤ P
  · exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (by
      rw [hM, ← pow_two]; exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpP) 2).trans (by rw [pow_two])) k)).symm
  · refine iff_of_false (fun h => ?_) fun hd => ?_
    · have := Nat.le_of_dvd (by omega) h; have := Nat.le_mul_self p; omega
    · have e : J * J = (M + n + 1) * K := by rw [hK]; nth_rw 1 [hJ]; ring
      have h1 : M * k ≤ M * K := Nat.mul_le_mul_left M hk.2
      have h2 := Nat.le_of_dvd (by positivity) hd
      have h3 : n * 1 ≤ n * K := Nat.mul_le_mul_left n hK0
      have := Nat.mul_self_le_mul_self_iff.mp (h2.trans (by nlinarith : a + M * k ≤ J * J))
      exact hnot p ⟨⟨by omega, this⟩, hp⟩ a ⟨ha, han⟩ hk hd
