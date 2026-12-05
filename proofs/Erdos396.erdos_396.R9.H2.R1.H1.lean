import OMAReductions.R_Erdos396_erdos_396_R9_H2_R1

/-! Prime-square sieve bound for `B`-smooth shifted progressions `M * (t + 1) - 1 - i`. -/

private lemma sum_inv_sq_Ioc_le (B : ℕ) (hB : 1 ≤ B) :
    ∀ S : ℕ, B ≤ S → ∑ p ∈ Finset.Ioc B S, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / (B : ℚ) - 1 / (S : ℚ) := by
  intro S
  induction S with
  | zero => intro h; omega
  | succ s ih =>
    intro hBs
    by_cases hEq : B = s + 1
    · subst hEq; simp
    · have hBs' : B ≤ s := by omega
      have hIoc : Finset.Ioc B (s + 1) = insert (s + 1) (Finset.Ioc B s) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : s + 1 ∉ Finset.Ioc B s := by simp
      rw [hIoc, Finset.sum_insert hnot]
      have hstep : (1 : ℚ) / ((s + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / (s : ℚ) - 1 / ((s + 1 : ℕ) : ℚ) := by
        have hs : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
        have hs1 : (0 : ℚ) < (s : ℚ) + 1 := by positivity
        push_cast
        rw [div_sub_div _ _ hs.ne' hs1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith [ih hBs']

private lemma sum_div_sq_le (B S T : ℕ) (hB : 1 ≤ B) :
    ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, T / p ^ 2 ≤ T / B := by
  have hq : ((∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
    rw [Nat.cast_sum]
    have hterm : ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, ((T / p ^ 2 : ℕ) : ℚ) ≤
        ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (T : ℚ) * ((1 : ℚ) / (p : ℚ) ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 : 1 ≤ p := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
      have hppos : (0 : ℚ) < (p : ℚ) ^ 2 := by
        have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
        positivity
      rw [mul_one_div, le_div_iff₀ hppos]
      exact_mod_cast Nat.div_mul_le_self T (p ^ 2)
    have hsub : ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2 ≤
        ∑ p ∈ Finset.Ioc B S, (1 : ℚ) / (p : ℚ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have htel : ∑ p ∈ Finset.Ioc B S, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / (B : ℚ) := by
      by_cases hBS : B ≤ S
      · have hS0 : (0 : ℚ) ≤ 1 / (S : ℚ) := by positivity
        linarith [sum_inv_sq_Ioc_le B hB S hBS]
      · have hemp : Finset.Ioc B S = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        positivity
    calc ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, ((T / p ^ 2 : ℕ) : ℚ)
        ≤ ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (T : ℚ) * ((1 : ℚ) / (p : ℚ) ^ 2) := hterm
      _ = (T : ℚ) * ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (T : ℚ) * (1 / (B : ℚ)) := mul_le_mul_of_nonneg_left (hsub.trans htel) (by positivity)
      _ = (T : ℚ) / (B : ℚ) := by ring
  have hBpos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (by omega : 0 < B)
  have hmulQ : ((∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, T / p ^ 2 : ℕ) : ℚ) * (B : ℚ) ≤ (T : ℚ) :=
    (le_div_iff₀ hBpos).mp hq
  have hmulN : (∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, T / p ^ 2) * B ≤ T := by
    exact_mod_cast hmulQ
  exact (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr hmulN

private lemma card_sq_dvd_le {k B M T i p : ℕ} (hkM : k + 1 < M) (hi : i ≤ k)
    (hMsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q ≤ B) (hp : p.Prime) (hBp : B < p) :
    ((Finset.range T).filter fun t => p ^ 2 ∣ M * (t + 1) - 1 - i).card ≤ T / p ^ 2 + 1 := by
  have hnotM : ¬ p ∣ M := fun h => by have := hMsmooth p hp h; omega
  have hcop : Nat.Coprime (p ^ 2) M := (hp.coprime_iff_not_dvd.mpr hnotM).pow_left 2
  have hdiff : ∀ t1 t2 : ℕ, t1 ≤ t2 → p ^ 2 ∣ M * (t1 + 1) - 1 - i →
      p ^ 2 ∣ M * (t2 + 1) - 1 - i → p ^ 2 ∣ t2 - t1 := by
    intro t1 t2 hle h1 h2
    have hM1 : 1 + i ≤ M * (t1 + 1) := by
      have := Nat.le_mul_of_pos_right M (by omega : 0 < t1 + 1); omega
    have hM12 : M * (t1 + 1) ≤ M * (t2 + 1) := Nat.mul_le_mul_left M (by omega)
    have hsub : (M * (t2 + 1) - 1 - i) - (M * (t1 + 1) - 1 - i) = M * (t2 - t1) := by
      have hms : M * (t2 + 1) - M * (t1 + 1) = M * (t2 - t1) := by
        rw [← Nat.mul_sub_left_distrib]; congr 1; omega
      omega
    exact hcop.dvd_of_dvd_mul_left (hsub ▸ Nat.dvd_sub h2 h1)
  have hmaps : ∀ t ∈ (Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i),
      t / p ^ 2 ∈ Finset.range (T / p ^ 2 + 1) := by
    intro t ht
    have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htT.le))
  have hinj : Set.InjOn (fun t => t / p ^ 2)
      ((Finset.range T).filter fun t => p ^ 2 ∣ M * (t + 1) - 1 - i) := by
    intro t1 ht1 t2 ht2 hdiv
    dsimp only at hdiv
    have h1 := (Finset.mem_filter.mp ht1).2
    have h2 := (Finset.mem_filter.mp ht2).2
    have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have h1d := Nat.div_add_mod t1 (p ^ 2)
    have h2d := Nat.div_add_mod t2 (p ^ 2)
    rw [hdiv] at h1d
    have hsum : t1 + t2 % p ^ 2 = t2 + t1 % p ^ 2 := by linarith
    have h1m := Nat.mod_lt t1 hp2pos
    have h2m := Nat.mod_lt t2 hp2pos
    rcases le_total t1 t2 with hle | hle
    · obtain ⟨d, hd⟩ := hdiff t1 t2 hle h1 h2
      have ht : t2 = t1 + p ^ 2 * d := by omega
      have h0 : 0 ≤ t1 % p ^ 2 := Nat.zero_le _
      have hlt : p ^ 2 * d < p ^ 2 := by linarith
      have hd0 : d = 0 := by nlinarith
      rw [hd0, mul_zero] at hd; omega
    · obtain ⟨d, hd⟩ := hdiff t2 t1 hle h2 h1
      have ht : t1 = t2 + p ^ 2 * d := by omega
      have h0 : 0 ≤ t2 % p ^ 2 := Nat.zero_le _
      have hlt : p ^ 2 * d < p ^ 2 := by linarith
      have hd0 : d = 0 := by nlinarith
      rw [hd0, mul_zero] at hd; omega
  calc ((Finset.range T).filter fun t => p ^ 2 ∣ M * (t + 1) - 1 - i).card
      ≤ (Finset.range (T / p ^ 2 + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = T / p ^ 2 + 1 := Finset.card_range _

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R1.H1 := by
  intro k B M T hkM hB2 _ hMsmooth
  let S := Nat.sqrt (M * T)
  let badI := fun i : ℕ => ((Finset.Ioc B S).filter Nat.Prime).biUnion
    fun p => (Finset.range T).filter fun t => p ^ 2 ∣ M * (t + 1) - 1 - i
  refine ⟨(Finset.range (k + 1)).biUnion badI, ?_, ?_⟩
  · calc ((Finset.range (k + 1)).biUnion badI).card
        ≤ ∑ i ∈ Finset.range (k + 1), (badI i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (T / B + S + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
          calc (badI i).card
              ≤ ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime,
                  ((Finset.range T).filter fun t => p ^ 2 ∣ M * (t + 1) - 1 - i).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (T / p ^ 2 + 1) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpp : p.Prime := (Finset.mem_filter.mp hp).2
                have hBp : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
                exact card_sq_dvd_le hkM hik hMsmooth hpp hBp
            _ = (∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, T / p ^ 2) +
                  ((Finset.Ioc B S).filter Nat.Prime).card := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ T / B + S + 1 := by
                have h1 := sum_div_sq_le B S T (by omega)
                have h2 : ((Finset.Ioc B S).filter Nat.Prime).card ≤ S := by
                  have hsub := Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Ioc B S))
                  rw [Nat.card_Ioc] at hsub
                  omega
                omega
      _ = (k + 1) * (T / B + S + 1) := by simp
  · intro t htT i hik p hp hBp hdvd
    have hMpos : 1 + i < M * (t + 1) := by
      have := Nat.le_mul_of_pos_right M (by omega : 0 < t + 1); omega
    have hMT : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hp2le : p ^ 2 ≤ M * T := (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
    have hpS : p ≤ S := Nat.le_sqrt.mpr (by simpa [sq] using hp2le)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hpS⟩, hp⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, hdvd⟩
