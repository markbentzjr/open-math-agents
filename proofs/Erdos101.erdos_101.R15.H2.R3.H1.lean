import OMAReductions.R_Erdos101_erdos_101_R15_H2_R3

/-!
# Proof of `Erdos101.erdos_101.R15.H2.R3.H1`

Dyadic bucketing of high-degree points in 4-collinear quadruple configurations.
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R15_H2_R3.H1 := by
  intro η hη
  let K : ℕ := Nat.ceil (1 / (6 * η)) + 1
  have hKpos : 0 < K := Nat.succ_pos _
  have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  let ρ : ℝ := min (2 * η) (6 * η / (K : ℝ))
  have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨ρ, hρpos, 1, fun S Q hN hQ hstar hsum => ?_⟩
  let deg (p : ℝ²) : ℕ :=
    (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  let D0 : ℕ := Nat.ceil (2 * η * (S.card : ℝ))
  have hD0_ge : 2 * η * (S.card : ℝ) ≤ (D0 : ℝ) := Nat.le_ceil _
  have hD0_pos : 0 < D0 := Nat.ceil_pos.mpr (by positivity)
  let H := S.filter (fun p => 2 * η * (S.card : ℝ) ≤ (deg p : ℝ))
  let L := S.filter (fun p => ¬ (2 * η * (S.card : ℝ) ≤ (deg p : ℝ)))
  have hsumR : ∑ p ∈ S, (deg p : ℝ) = 4 * (Q.card : ℝ) := by exact_mod_cast hsum
  have hsplit : ∑ p ∈ S, (deg p : ℝ) = ∑ p ∈ H, (deg p : ℝ) + ∑ p ∈ L, (deg p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not S _ (fun p => (deg p : ℝ))).symm
  have hLsum : ∑ p ∈ L, (deg p : ℝ) ≤ 2 * η * (S.card : ℝ) ^ 2 := by
    have h1 : ∑ p ∈ L, (deg p : ℝ) ≤ ∑ _p ∈ L, 2 * η * (S.card : ℝ) :=
      Finset.sum_le_sum fun p hp => (not_le.mp (Finset.mem_filter.mp hp).2).le
    have hLle : (L.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith [mul_pos hη hSposR]
  have hHsum : 3 * ∑ p ∈ H, (deg p : ℝ) ≤ (H.card : ℝ) * (S.card : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ H, 3 * (deg p : ℝ)
      _ ≤ ∑ _p ∈ H, (S.card : ℝ) := Finset.sum_le_sum fun p hp => by
          exact_mod_cast hstar p (Finset.mem_filter.mp hp).1
      _ = (H.card : ℝ) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hHcard : 6 * η * (S.card : ℝ) ≤ (H.card : ℝ) := by
    have hmul : (6 * η * (S.card : ℝ)) * (S.card : ℝ) ≤ (H.card : ℝ) * (S.card : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hSposR
  have hKlt : S.card < 3 * (2 ^ K * D0) := by
    have h1 : 1 / (6 * η) < (K : ℝ) := by
      have hc : 1 / (6 * η) ≤ (Nat.ceil (1 / (6 * η)) : ℝ) := Nat.le_ceil _
      have hk : (K : ℝ) = (Nat.ceil (1 / (6 * η)) : ℝ) + 1 := by simp [K]
      linarith
    have h2 : (K : ℝ) < (2 ^ K : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    have h3 : 1 / (6 * η) < (2 ^ K : ℝ) := h1.trans h2
    have h4 : (S.card : ℝ) < 3 * ((2 ^ K : ℝ) * (D0 : ℝ)) := by
      have h6 : (0 : ℝ) < 6 * η := by positivity
      have h5 : (1 : ℝ) < (2 ^ K : ℝ) * (6 * η) := (div_lt_iff₀ h6).mp h3
      have h7 : (S.card : ℝ) < (2 ^ K : ℝ) * (6 * η * (S.card : ℝ)) := by nlinarith
      have h8 : 0 ≤ (2 ^ K : ℝ) := by positivity
      nlinarith
    exact_mod_cast h4
  let B (j : Fin K) : Finset ℝ² :=
    H.filter (fun p => 2 ^ (j : ℕ) * D0 ≤ deg p ∧ deg p < 2 ^ ((j : ℕ) + 1) * D0)
  have hcover : H ⊆ Finset.univ.biUnion B := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hdeg_ge : D0 ≤ deg p := Nat.ceil_le.mpr (Finset.mem_filter.mp hp).2
    have hdeg_lt : deg p < 2 ^ K * D0 := by
      have hs : 3 * deg p ≤ S.card := hstar p hpS
      omega
    let q := deg p / D0
    have hq_pos : 0 < q := Nat.div_pos hdeg_ge hD0_pos
    let j := Nat.log 2 q
    have hj_le : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
    have hj_lt : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) q
    have hlow : 2 ^ j * D0 ≤ deg p :=
      (Nat.mul_le_mul_right D0 hj_le).trans (Nat.div_mul_le_self (deg p) D0)
    have hhigh : deg p < 2 ^ (j + 1) * D0 := by
      have h1 : deg p < (q + 1) * D0 := by
        have hmod := Nat.div_add_mod (deg p) D0
        have hmlt := Nat.mod_lt (deg p) hD0_pos
        dsimp only [q]
        nlinarith
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right D0 hj_lt)
    have hjK : j < K := by
      have hpow : 2 ^ j < 2 ^ K := by
        by_contra hge
        have hle : 2 ^ K ≤ 2 ^ j := not_lt.mp hge
        have hmul := Nat.mul_le_mul_right D0 hle
        omega
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    exact Finset.mem_biUnion.mpr ⟨⟨j, hjK⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hp, hlow, hhigh⟩⟩
  have hsumB : (H.card : ℝ) ≤ ∑ j : Fin K, ((B j).card : ℝ) := by
    have hnat : H.card ≤ ∑ j : Fin K, (B j).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hex : ∃ j : Fin K, (H.card : ℝ) / (K : ℝ) ≤ ((B j).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ j : Fin K, ((B j).card : ℝ) < ∑ _j : Fin K, (H.card : ℝ) / (K : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hKpos⟩, Finset.mem_univ _⟩ (fun j _ => hall j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt hKposR)] at hlt
    linarith
  obtain ⟨j, hj⟩ := hex
  refine ⟨B j, 2 ^ (j : ℕ) * D0,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_, ?_, ?_⟩
  · have h1 : ρ ≤ 6 * η / (K : ℝ) := min_le_right _ _
    have h2 : (6 * η / (K : ℝ)) * (S.card : ℝ) ≤ (H.card : ℝ) / (K : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hHcard hKposR.le
    nlinarith
  · have h1 : ρ ≤ 2 * η := min_le_left _ _
    have hpow : (1 : ℝ) ≤ (2 ^ (j : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_two_pow (n := (j : ℕ))
    have hD : (D0 : ℝ) ≤ ((2 ^ (j : ℕ) * D0 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    nlinarith
  · have hBpos : 0 < (B j).card := by
      have hHpos : (0 : ℝ) < (H.card : ℝ) := by nlinarith
      have hposR : (0 : ℝ) < ((B j).card : ℝ) := (div_pos hHpos hKposR).trans_le hj
      exact Nat.cast_pos.mp hposR
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hBpos
    have hp0H := (Finset.mem_filter.mp hp0).1
    have hp0_ge := (Finset.mem_filter.mp hp0).2.1
    have hp0S := (Finset.mem_filter.mp hp0H).1
    exact (Nat.mul_le_mul_left 3 hp0_ge).trans (hstar p0 hp0S)
  · intro p hp
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hp
    refine ⟨hlo, ?_⟩
    have heq : 2 ^ ((j : ℕ) + 1) * D0 = 2 * (2 ^ (j : ℕ) * D0) := by ring
    change deg p < 2 * (2 ^ (j : ℕ) * D0)
    omega
