import OMAStatements.S_mo_237201

open Filter
open scoped Topology

private noncomputable def nearestInt (x : ℝ) : ℤ :=
  ⌊x + 1 / 2⌋

private lemma abs_sub_nearestInt_le (x : ℝ) (j : ℤ) :
    |x - (nearestInt x : ℝ)| ≤ |x - (j : ℝ)| := by
  have h1 : (nearestInt x : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (nearestInt x : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  have hhalf : |x - (nearestInt x : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases lt_trichotomy j (nearestInt x) with hj | rfl | hj
  · have hj' : (j : ℝ) ≤ (nearestInt x : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hj
    have hge : 1 / 2 ≤ x - (j : ℝ) := by linarith
    exact hhalf.trans (hge.trans (le_abs_self _))
  · exact le_rfl
  · have hj' : (nearestInt x : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hj
    have hge : 1 / 2 ≤ (j : ℝ) - x := by linarith
    exact hhalf.trans (hge.trans (abs_sub_comm x (j : ℝ) ▸ le_abs_self _))

private lemma irrational_two_mul {ξ : ℝ} (hξ : Irrational ξ) : Irrational (2 * ξ) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  apply hξ.ne_rat (a / (2 * b))
  push_cast
  have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [eq_div_iff (mul_ne_zero two_ne_zero hb')]
  calc ξ * (2 * (b : ℝ)) = (2 * ξ) * (b : ℝ) := by ring
    _ = ((a : ℝ) / (b : ℝ)) * (b : ℝ) := by rw [hab]
    _ = (a : ℝ) := div_mul_cancel₀ _ hb'

private lemma dirichlet_approx (θ : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ j k : ℤ, 0 < k ∧ k ≤ N ∧ |↑k * θ - ↑j| ≤ 1 / ((N : ℝ) + 1) := by
  let f : ℤ → ℤ := fun m => ⌊Int.fract (θ * m) * ((N : ℝ) + 1)⌋
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have hfu : ∀ m : ℤ, Int.fract (θ * m) * ((N : ℝ) + 1) < (N : ℝ) + 1 :=
    fun m => mul_lt_of_lt_one_left hn (Int.fract_lt_one (θ * m))
  let D := Finset.Icc (0 : ℤ) N
  by_cases H : ∃ m ∈ D, f m = N
  · obtain ⟨m, hm, hf⟩ := H
    have hf' : (N : ℝ) ≤ Int.fract (θ * m) * ((N : ℝ) + 1) := by
      have := Int.floor_le (Int.fract (θ * m) * ((N : ℝ) + 1))
      simpa [f, hf] using this
    have hm0 : 0 < m := by
      have hf0 : f 0 = 0 := by simp [f]
      refine lt_of_le_of_ne (Finset.mem_Icc.mp hm).1 ?_
      intro h0
      rw [← h0, hf0] at hf
      have hN0 : N = 0 := by exact_mod_cast hf.symm
      exact hN.ne hN0.symm
    refine ⟨⌊θ * m⌋ + 1, m, hm0, (Finset.mem_Icc.mp hm).2, ?_⟩
    rw [le_div_iff₀ hn, ← abs_of_pos hn, ← abs_mul]
    have hmul : (↑m * θ - ↑(⌊θ * m⌋ + 1)) * ((N : ℝ) + 1) =
        Int.fract (θ * m) * ((N : ℝ) + 1) - ((N : ℝ) + 1) := by
      push_cast
      simp only [Int.fract]
      ring
    rw [hmul, abs_le]
    refine ⟨by linarith, by linarith [hfu m]⟩
  · push Not at H
    have hD : (Finset.Ico (0 : ℤ) N).card < D.card := by
      rw [Int.card_Icc, Int.card_Ico]
      omega
    have hfu' : ∀ m : ℤ, f m ≤ N := fun m => by
      have : f m < (N : ℤ) + 1 := Int.floor_lt.mpr (by exact_mod_cast hfu m)
      omega
    have hwd : ∀ m ∈ D, f m ∈ Finset.Ico (0 : ℤ) N := fun x hx =>
      Finset.mem_Ico.mpr
        ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hn.le),
          lt_of_le_of_ne (hfu' x) (H x hx)⟩
    obtain ⟨x, hx, y, hy, x_ne_y, hxy⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hD hwd
    have hpair : ∃ a ∈ D, ∃ b ∈ D, a < b ∧ f a = f b := by
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact ⟨x, hx, y, hy, hlt, hxy⟩
      · exact False.elim (x_ne_y heq)
      · exact ⟨y, hy, x, hx, hgt, hxy.symm⟩
    obtain ⟨a, ha, b, hb, a_lt_b, hab⟩ := hpair
    refine ⟨⌊θ * b⌋ - ⌊θ * a⌋, b - a, sub_pos.mpr a_lt_b, ?_, ?_⟩
    · have ha1 := (Finset.mem_Icc.mp ha).1
      have hb2 := (Finset.mem_Icc.mp hb).2
      linarith
    · rw [le_div_iff₀ hn, ← abs_of_pos hn, ← abs_mul]
      have hmul : (↑(b - a) * θ - ↑(⌊θ * b⌋ - ⌊θ * a⌋)) * ((N : ℝ) + 1) =
          Int.fract (θ * b) * ((N : ℝ) + 1) - Int.fract (θ * a) * ((N : ℝ) + 1) := by
        push_cast
        simp only [Int.fract]
        ring
      rw [hmul, abs_le]
      have hfa1 := Int.floor_le (Int.fract (θ * a) * ((N : ℝ) + 1))
      have hfa2 := Int.lt_floor_add_one (Int.fract (θ * a) * ((N : ℝ) + 1))
      have hfb1 := Int.floor_le (Int.fract (θ * b) * ((N : ℝ) + 1))
      have hfb2 := Int.lt_floor_add_one (Int.fract (θ * b) * ((N : ℝ) + 1))
      have hfab : (f a : ℝ) = (f b : ℝ) := by exact_mod_cast hab
      dsimp [f] at hfab
      exact ⟨by linarith, by linarith⟩

private lemma exists_good_odd_approx {θ : ℝ} (hθirr : Irrational θ) (N0 : ℕ) :
    ∃ n : ℕ, N0 ≤ n ∧ 2 ≤ n ∧ ∃ p : ℤ, Odd p ∧ |(n : ℝ) * θ - (p : ℝ)| < 1 / (n : ℝ) := by
  let N : ℕ := max N0 2
  have hN_ge_2 : 2 ≤ N := le_max_right N0 2
  have hN_pos : 0 < N := by omega
  let err : ℕ → ℝ := fun q => |(q : ℝ) * θ - (nearestInt ((q : ℝ) * θ) : ℝ)|
  have herr_pos : ∀ q : ℕ, 0 < q → 0 < err q := by
    intro q hq
    refine abs_pos.mpr (sub_ne_zero.mpr ?_)
    intro heq
    apply hθirr.ne_rat (nearestInt ((q : ℝ) * θ) / q)
    push_cast
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    rw [eq_div_iff hq0, mul_comm]
    exact heq
  have hIcc_ne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨q0, hq0_mem, hq0_min⟩ := (Finset.Icc 1 N).exists_min_image err hIcc_ne
  have hq0_pos : 0 < q0 := (Finset.mem_Icc.mp hq0_mem).1
  have heps_pos : 0 < err q0 := herr_pos q0 hq0_pos
  obtain ⟨M0, hM0⟩ := exists_nat_one_div_lt heps_pos
  let M : ℕ := max M0 N
  have hM_ge_N : N ≤ M := le_max_right M0 N
  have hM_pos : 0 < M := lt_of_lt_of_le hN_pos hM_ge_N
  have hM_lt_eps : 1 / ((M : ℝ) + 1) < err q0 := by
    refine lt_of_le_of_lt ?_ hM0
    apply one_div_le_one_div_of_le (by positivity)
    have : (M0 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left M0 N)
    linarith
  have hIccM_ne : (Finset.Icc 1 M).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM_pos⟩⟩
  obtain ⟨q1, hq1_mem, hq1_min⟩ := (Finset.Icc 1 M).exists_min_image err hIccM_ne
  have hq1_ge1 : 1 ≤ q1 := (Finset.mem_Icc.mp hq1_mem).1
  have hq1_leM : q1 ≤ M := (Finset.mem_Icc.mp hq1_mem).2
  let p1 : ℤ := nearestInt ((q1 : ℝ) * θ)
  have hdelta1_pos : 0 < err q1 := herr_pos q1 hq1_ge1
  have hdelta1_le_M : err q1 ≤ 1 / ((M : ℝ) + 1) := by
    obtain ⟨j, k, hk_pos, hk_le, hjk⟩ := dirichlet_approx θ hM_pos
    have hk_nat : k.toNat ∈ Finset.Icc 1 M := by
      rw [Finset.mem_Icc]
      omega
    have hk_cast : (k.toNat : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hk_pos.le
    have h1 : err k.toNat ≤ |(k : ℝ) * θ - (j : ℝ)| := by
      simpa [err, hk_cast] using abs_sub_nearestInt_le ((k : ℝ) * θ) j
    exact (hq1_min k.toNat hk_nat).trans (h1.trans hjk)
  have hq1_gt_N : N < q1 := by
    by_contra hle
    push Not at hle
    have hmemN : q1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hq1_ge1, hle⟩
    have h1 : err q0 ≤ err q1 := hq0_min q1 hmemN
    linarith [hdelta1_le_M, hM_lt_eps]
  have hq1_ge_N0 : N0 ≤ q1 := (le_max_left N0 2).trans hq1_gt_N.le
  have hq1_ge_2 : 2 ≤ q1 := hN_ge_2.trans hq1_gt_N.le
  have hdelta1_lt_inv : err q1 < 1 / (q1 : ℝ) := by
    refine hdelta1_le_M.trans_lt ?_
    have hpos : (0 : ℝ) < q1 := by positivity
    have hlt : (q1 : ℝ) < (M : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hq1_leM
    exact one_div_lt_one_div_of_lt hpos hlt
  have hcop : Nat.Coprime q1 p1.natAbs := by
    by_contra hncop
    let d := Nat.gcd q1 p1.natAbs
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left p1.natAbs hq1_ge1
    have hd_gt1 : 1 < d := by
      change ¬ d = 1 at hncop
      omega
    have hd_dvd_q : d ∣ q1 := Nat.gcd_dvd_left q1 p1.natAbs
    have hd_dvd_p : (d : ℤ) ∣ p1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right q1 p1.natAbs)
    let q' := q1 / d
    obtain ⟨p', hp'⟩ := hd_dvd_p
    have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq1_ge1 hd_dvd_q) hd_pos
    have hq'_le : q' ≤ M := (Nat.div_le_self q1 d).trans hq1_leM
    have hq'_mem : q' ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hq'_pos, hq'_le⟩
    have hq'_mul : (q' : ℝ) * (d : ℝ) = (q1 : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hd_dvd_q
    have hp'_mul : (p' : ℝ) * (d : ℝ) = (p1 : ℝ) := by
      have : (p1 : ℝ) = (d : ℝ) * (p' : ℝ) := by exact_mod_cast hp'
      linarith
    have hd_real : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt1
    have hdiv_lt : |(q' : ℝ) * θ - (p' : ℝ)| < err q1 := by
      have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
      have heq : |(q1 : ℝ) * θ - (p1 : ℝ)| = (d : ℝ) * |(q' : ℝ) * θ - (p' : ℝ)| := by
        rw [← hq'_mul, ← hp'_mul]
        have : (q' : ℝ) * (d : ℝ) * θ - (p' : ℝ) * (d : ℝ) = (d : ℝ) * ((q' : ℝ) * θ - (p' : ℝ)) := by
          ring
        rw [this, abs_mul, abs_of_pos hd0]
      change _ < |(q1 : ℝ) * θ - (p1 : ℝ)|
      rw [heq]
      nlinarith [abs_nonneg ((q' : ℝ) * θ - (p' : ℝ)),
        show 0 < |(q' : ℝ) * θ - (p' : ℝ)| from by
          have : 0 < err q1 := hdelta1_pos
          change 0 < |(q1 : ℝ) * θ - (p1 : ℝ)| at this
          rw [heq] at this
          exact (mul_pos_iff_of_pos_left hd0).mp this]
    have hle_min : err q1 ≤ err q' := hq1_min q' hq'_mem
    have hle_abs : err q' ≤ |(q' : ℝ) * θ - (p' : ℝ)| := abs_sub_nearestInt_le ((q' : ℝ) * θ) p'
    linarith
  rcases Int.even_or_odd p1 with hp1_even | hp1_odd
  · have hex_better : ∃ q : ℕ, 1 ≤ q ∧ err q < err q1 := by
      obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt hdelta1_pos
      let K := max K0 1
      have hK_pos : 0 < K := by omega
      obtain ⟨j, k, hk_pos, _, hjk⟩ := dirichlet_approx θ hK_pos
      have hk_cast : (k.toNat : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk_pos.le
      refine ⟨k.toNat, by omega, ?_⟩
      have h1 : err k.toNat ≤ |(k : ℝ) * θ - (j : ℝ)| := by
        simpa [err, hk_cast] using abs_sub_nearestInt_le ((k : ℝ) * θ) j
      have hK_le : 1 / ((K : ℝ) + 1) ≤ 1 / ((K0 : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (K0 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_left K0 1)
        linarith
      linarith
    classical
    let q2 : ℕ := Nat.find hex_better
    have hq2_spec : 1 ≤ q2 ∧ err q2 < err q1 := Nat.find_spec hex_better
    have hq2_ge1 : 1 ≤ q2 := hq2_spec.1
    have hdelta2_lt : err q2 < err q1 := hq2_spec.2
    have hq2_min : ∀ q : ℕ, 1 ≤ q → q < q2 → err q1 ≤ err q := by
      intro q hq1 hq2
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hex_better hq2 ⟨hq1, hlt⟩
    have hq2_gt_M : M < q2 := by
      by_contra hle
      push Not at hle
      have hmemM : q2 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hq2_ge1, hle⟩
      have := hq1_min q2 hmemM
      linarith
    have hq1_lt_q2 : q1 < q2 := lt_of_le_of_lt hq1_leM hq2_gt_M
    have hq2_ge_N0 : N0 ≤ q2 := hq1_ge_N0.trans hq1_lt_q2.le
    have hq2_ge_2 : 2 ≤ q2 := hq1_ge_2.trans hq1_lt_q2.le
    have hdelta1_le_inv_q2 : err q1 ≤ 1 / (q2 : ℝ) := by
      have hq2m_pos : 0 < q2 - 1 := by omega
      obtain ⟨j, k, hk_pos, hk_le, hjk⟩ := dirichlet_approx θ hq2m_pos
      have hk_nat_ge1 : 1 ≤ k.toNat := by omega
      have hk_nat_lt : k.toNat < q2 := by omega
      have hk_cast : (k.toNat : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk_pos.le
      have h1 : err q1 ≤ err k.toNat := hq2_min k.toNat hk_nat_ge1 hk_nat_lt
      have h2 : err k.toNat ≤ |(k : ℝ) * θ - (j : ℝ)| := by
        simpa [err, hk_cast] using abs_sub_nearestInt_le ((k : ℝ) * θ) j
      have h3 : ((q2 - 1 : ℕ) : ℝ) + 1 = (q2 : ℝ) := by
        have : (q2 - 1) + 1 = q2 := by omega
        exact_mod_cast this
      rw [h3] at hjk
      exact h1.trans (h2.trans hjk)
    have hdelta2_lt_inv_q2 : err q2 < 1 / (q2 : ℝ) := hdelta2_lt.trans_le hdelta1_le_inv_q2
    let p2 : ℤ := nearestInt ((q2 : ℝ) * θ)
    let D : ℤ := p2 * (q1 : ℤ) - p1 * (q2 : ℤ)
    have hD_bound : |(D : ℝ)| < 2 := by
      have hD_eq : (D : ℝ) =
          (q2 : ℝ) * ((q1 : ℝ) * θ - (p1 : ℝ)) - (q1 : ℝ) * ((q2 : ℝ) * θ - (p2 : ℝ)) := by
        push_cast [D]
        ring
      have hq1_pos_r : (0 : ℝ) < (q1 : ℝ) := by positivity
      have hq2_pos_r : (0 : ℝ) < (q2 : ℝ) := by positivity
      have htri : |(D : ℝ)| ≤ (q2 : ℝ) * err q1 + (q1 : ℝ) * err q2 := by
        rw [hD_eq]
        refine (abs_sub_le _ 0 _).trans ?_
        simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hq2_pos_r, abs_of_pos hq1_pos_r]
        exact le_rfl
      have hterm1 : (q2 : ℝ) * err q1 ≤ 1 := by
        calc (q2 : ℝ) * err q1 ≤ (q2 : ℝ) * (1 / (q2 : ℝ)) := by gcongr
          _ = 1 := mul_one_div_cancel hq2_pos_r.ne'
      have hterm2 : (q1 : ℝ) * err q2 < 1 := by
        have hq1_lt_q2_r : (q1 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq1_lt_q2
        calc (q1 : ℝ) * err q2 < (q1 : ℝ) * (1 / (q2 : ℝ)) := by gcongr
          _ < (q2 : ℝ) * (1 / (q2 : ℝ)) := by gcongr
          _ = 1 := mul_one_div_cancel hq2_pos_r.ne'
      linarith
    have hD_ne_zero : D ≠ 0 := by
      intro hD0
      have heq : p2 * (q1 : ℤ) = p1 * (q2 : ℤ) := sub_eq_zero.mp hD0
      have hdvd_nat : q1 ∣ p1.natAbs * q2 := by
        have h1 : p2.natAbs * q1 = p1.natAbs * q2 := by
          have := congrArg Int.natAbs heq
          simpa [Int.natAbs_mul] using this
        exact ⟨p2.natAbs, by linarith⟩
      have hdvd_q_nat : q1 ∣ q2 := hcop.dvd_of_dvd_mul_left hdvd_nat
      obtain ⟨kn, hkn⟩ := hdvd_q_nat
      have hkn_ge1 : 1 ≤ kn := by
        by_contra hlt
        have : kn = 0 := by omega
        subst this
        omega
      let k : ℤ := (kn : ℤ)
      have hk : (q2 : ℤ) = (q1 : ℤ) * k := by dsimp [k]; exact_mod_cast hkn
      have hk_ge1 : (1 : ℤ) ≤ k := by dsimp [k]; exact_mod_cast hkn_ge1
      have hp2_eq : p2 = p1 * k := by
        have hq1_ne : (q1 : ℤ) ≠ 0 := by omega
        have : p2 * (q1 : ℤ) = (p1 * k) * (q1 : ℤ) := by rw [heq, hk]; ring
        exact mul_right_cancel₀ hq1_ne this
      have hdelta2_ge : err q1 ≤ err q2 := by
        have hq2_r : (q2 : ℝ) = (q1 : ℝ) * (k : ℝ) := by exact_mod_cast hk
        have hp2_r : (p2 : ℝ) = (p1 : ℝ) * (k : ℝ) := by exact_mod_cast hp2_eq
        have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
        change |(q1 : ℝ) * θ - (p1 : ℝ)| ≤ |(q2 : ℝ) * θ - (p2 : ℝ)|
        rw [hq2_r, hp2_r]
        have : (q1 : ℝ) * (k : ℝ) * θ - (p1 : ℝ) * (k : ℝ) = (k : ℝ) * ((q1 : ℝ) * θ - (p1 : ℝ)) := by
          ring
        rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ))]
        nlinarith [abs_nonneg ((q1 : ℝ) * θ - (p1 : ℝ))]
      linarith
    have hD_int_lt : -2 < D ∧ D < 2 := by
      exact_mod_cast abs_lt.mp hD_bound
    have hp2_odd : Odd p2 := by
      rcases Int.even_or_odd p2 with hp2_even | hp2_odd
      · obtain ⟨r, hr⟩ := hp1_even
        obtain ⟨s, hs⟩ := hp2_even
        exfalso
        have hDeven : D = 2 * (s * (q1 : ℤ) - r * (q2 : ℤ)) := by
          dsimp [D]
          rw [hr, hs]
          ring
        omega
      · exact hp2_odd
    exact ⟨q2, hq2_ge_N0, hq2_ge_2, p2, hp2_odd, hdelta2_lt_inv_q2⟩
  · exact ⟨q1, hq1_ge_N0, hq1_ge_2, p1, hp1_odd, hdelta1_lt_inv⟩

theorem OMA.solution : type_of% @OMA.S_mo_237201.main := by
  intro ξ hξpos hξirr
  have hθirr : Irrational (2 * ξ) := irrational_two_mul hξirr
  have hfreq : ∃ᶠ n in atTop, OMA.S_mo_237201.scaledFract ξ n ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Filter.frequently_atTop]
    intro N0
    obtain ⟨n, hnN0, hn2, p, hp_odd, hbound⟩ := exists_good_odd_approx hθirr N0
    obtain ⟨m, rfl⟩ := hp_odd
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h_half : |(n : ℝ) * ξ - (m : ℝ) - 1 / 2| < 1 / 4 := by
      have heq : (n : ℝ) * (2 * ξ) - ((2 * m + 1 : ℤ) : ℝ) =
          2 * ((n : ℝ) * ξ - (m : ℝ) - 1 / 2) := by
        push_cast
        ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbound
      have h1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn_ge2
      linarith
    have hfloor : ⌊(n : ℝ) * ξ⌋ = m := by
      rw [Int.floor_eq_iff]
      obtain ⟨hl, hr⟩ := abs_lt.mp h_half
      exact ⟨by linarith, by linarith⟩
    have hsf : OMA.S_mo_237201.scaledFract ξ n =
        (n : ℝ) * ((n : ℝ) * (2 * ξ) - ((2 * m + 1 : ℤ) : ℝ)) := by
      unfold OMA.S_mo_237201.scaledFract
      rw [Int.fract, hfloor]
      push_cast
      ring
    have habs_sf : |OMA.S_mo_237201.scaledFract ξ n| < 1 := by
      rw [hsf, abs_mul, abs_of_pos hn_pos]
      calc (n : ℝ) * |(n : ℝ) * (2 * ξ) - ((2 * m + 1 : ℤ) : ℝ)|
          < (n : ℝ) * (1 / (n : ℝ)) := by gcongr
        _ = 1 := mul_one_div_cancel hn_pos.ne'
    refine ⟨n, hnN0, abs_le.mp habs_sf.le⟩
  obtain ⟨L, -, s, hs_mono, hs_tend⟩ :=
    tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc (-1 : ℝ) 1) hfreq
  exact ⟨L, s, hs_mono, hs_tend⟩
