import OMAStatements.S_mo_376217

open Asymptotics Filter Finset

namespace OMA_mo_376217_Proof

private lemma primeCounting_nth_prime (N : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime N) = N + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.count_succ, ← Nat.primeCounting', Nat.primeCounting'_nth_eq,
    if_pos (Nat.prime_nth_prime N)]

private lemma sum_primeFactors_gapProduct_le (n : ℕ) :
    ∑ p ∈ (OMA.S_mo_376217.gapProduct n).primeFactors, p ≤
      ∑ m ∈ Ioo (Nat.nth Nat.Prime (n - 1)) (Nat.nth Nat.Prime n),
        ∑ p ∈ m.primeFactors, p := by
  have hsub :
      (OMA.S_mo_376217.gapProduct n).primeFactors ⊆
        (Ioo (Nat.nth Nat.Prime (n - 1)) (Nat.nth Nat.Prime n)).biUnion Nat.primeFactors := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hq with ⟨hq_prime, hq_dvd, _⟩
    rw [OMA.S_mo_376217.gapProduct, hq_prime.prime.dvd_finsetProd_iff] at hq_dvd
    rcases hq_dvd with ⟨m, hm_mem, hq_dvd_m⟩
    rw [mem_biUnion]
    refine ⟨m, hm_mem, ?_⟩
    rw [Nat.mem_primeFactors]
    have hm_pos : 0 < m := lt_trans (Nat.prime_nth_prime (n - 1)).pos (mem_Ioo.mp hm_mem).1
    exact ⟨hq_prime, hq_dvd_m, hm_pos.ne'⟩
  have hbi :
      ∀ s : Finset ℕ,
        ∑ p ∈ s.biUnion Nat.primeFactors, p ≤ ∑ m ∈ s, ∑ p ∈ m.primeFactors, p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [biUnion_insert, sum_insert ha]
      have hunion :
          ∑ p ∈ a.primeFactors ∪ s.biUnion Nat.primeFactors, p ≤
            ∑ p ∈ a.primeFactors, p + ∑ p ∈ s.biUnion Nat.primeFactors, p := by
        rw [← sum_union_inter]
        exact Nat.le_add_right _ _
      exact hunion.trans (Nat.add_le_add_left ih _)
  calc
    ∑ p ∈ (OMA.S_mo_376217.gapProduct n).primeFactors, p
        ≤ ∑ p ∈ (Ioo (Nat.nth Nat.Prime (n - 1)) (Nat.nth Nat.Prime n)).biUnion Nat.primeFactors, p :=
      sum_le_sum_of_subset hsub
    _ ≤ ∑ m ∈ Ioo (Nat.nth Nat.Prime (n - 1)) (Nat.nth Nat.Prime n),
          ∑ p ∈ m.primeFactors, p :=
      hbi _

private lemma sum_Icc_primeFactors_le (X : ℕ) :
    ∑ m ∈ Icc 1 X, ∑ p ∈ m.primeFactors, p ≤ Nat.primeCounting X * X := by
  have hrew :
      ∀ m ∈ Icc 1 X,
        ∑ p ∈ m.primeFactors, p =
          ∑ p ∈ Nat.primesLE X, if p ∣ m then p else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmX : m ≤ X := (mem_Icc.mp hm).2
    have hfilt : m.primeFactors = (Nat.primesLE X).filter (fun p => p ∣ m) := by
      ext p
      simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        exact ⟨⟨le_trans (Nat.le_of_dvd (by omega) hdvd) hmX, hp⟩, hdvd⟩
      · rintro ⟨⟨_, hp⟩, hdvd⟩
        exact ⟨hp, hdvd, by omega⟩
    rw [hfilt, sum_filter]
  rw [sum_congr rfl hrew, sum_comm]
  have hterm :
      ∀ p ∈ Nat.primesLE X, (∑ m ∈ Icc 1 X, if p ∣ m then p else 0) ≤ X := by
    intro p hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
    rw [← sum_filter, sum_const, smul_eq_mul]
    have hsub : ((Icc 1 X).filter (fun m => p ∣ m)) ⊆ (Icc 1 (X / p)).image (fun k => p * k) := by
      intro m hm
      rw [mem_filter, mem_Icc] at hm
      rcases hm with ⟨⟨hm1, hmX⟩, ⟨k, rfl⟩⟩
      rw [mem_image]
      refine ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · omega
        · exact hk
      · exact (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)
    calc
      ((Icc 1 X).filter (fun m => p ∣ m)).card * p
          ≤ ((Icc 1 (X / p)).image (fun k => p * k)).card * p :=
        Nat.mul_le_mul_right p (card_le_card hsub)
      _ ≤ (Icc 1 (X / p)).card * p :=
        Nat.mul_le_mul_right p card_image_le
      _ = (X / p) * p := by simp
      _ ≤ X := Nat.div_mul_le_self X p
  calc
    ∑ p ∈ Nat.primesLE X, ∑ m ∈ Icc 1 X, (if p ∣ m then p else 0)
        ≤ ∑ _p ∈ Nat.primesLE X, X := sum_le_sum hterm
    _ = (Nat.primesLE X).card * X := by simp
    _ = Nat.primeCounting X * X := by rw [Nat.primesLE_card_eq_primeCounting]

private lemma sum_primeDivisorSum_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, OMA.S_mo_376217.primeDivisorSum n ≤
      ((N + 1 : ℕ) : ℝ) * (Nat.nth Nat.Prime N : ℝ) := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hdisj :
      Set.PairwiseDisjoint (Icc 1 N : Set ℕ)
        (fun n => Ioo (Nat.nth Nat.Prime (n - 1)) (Nat.nth Nat.Prime n)) := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro m hma hmb
    rw [mem_Ioo] at hma hmb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : a ≤ b - 1 := by omega
      have hp : Nat.nth Nat.Prime a ≤ Nat.nth Nat.Prime (b - 1) := hmono.monotone hle
      omega
    · have hle : b ≤ a - 1 := by omega
      have hp : Nat.nth Nat.Prime b ≤ Nat.nth Nat.Prime (a - 1) := hmono.monotone hle
      omega
  have hbi_sub :
      (Icc 1 N).biUnion (fun n => Ioo (Nat.nth Nat.Prime (n - 1)) (Nat.nth Nat.Prime n)) ⊆
        Icc 1 (Nat.nth Nat.Prime N) := by
    intro m hm
    rw [mem_biUnion] at hm
    rcases hm with ⟨n, hn, hm_mem⟩
    rw [mem_Icc] at hn
    rw [mem_Ioo] at hm_mem
    rw [mem_Icc]
    have hp1 : 1 ≤ Nat.nth Nat.Prime (n - 1) := (Nat.prime_nth_prime (n - 1)).one_le
    have hpN : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime N := hmono.monotone hn.2
    omega
  have hnat :
      ∑ n ∈ Icc 1 N, ∑ p ∈ (OMA.S_mo_376217.gapProduct n).primeFactors, p ≤
        (N + 1) * Nat.nth Nat.Prime N := by
    calc
      ∑ n ∈ Icc 1 N, ∑ p ∈ (OMA.S_mo_376217.gapProduct n).primeFactors, p
          ≤ ∑ n ∈ Icc 1 N,
              ∑ m ∈ Ioo (Nat.nth Nat.Prime (n - 1)) (Nat.nth Nat.Prime n),
                ∑ p ∈ m.primeFactors, p :=
        sum_le_sum (fun n _ => sum_primeFactors_gapProduct_le n)
      _ = ∑ m ∈ (Icc 1 N).biUnion
            (fun n => Ioo (Nat.nth Nat.Prime (n - 1)) (Nat.nth Nat.Prime n)),
            ∑ p ∈ m.primeFactors, p :=
        (sum_biUnion hdisj).symm
      _ ≤ ∑ m ∈ Icc 1 (Nat.nth Nat.Prime N), ∑ p ∈ m.primeFactors, p :=
        sum_le_sum_of_subset hbi_sub
      _ ≤ Nat.primeCounting (Nat.nth Nat.Prime N) * Nat.nth Nat.Prime N :=
        sum_Icc_primeFactors_le (Nat.nth Nat.Prime N)
      _ = (N + 1) * Nat.nth Nat.Prime N := by rw [primeCounting_nth_prime]
  have hcast :
      ∑ n ∈ Icc 1 N, OMA.S_mo_376217.primeDivisorSum n =
        ((∑ n ∈ Icc 1 N, ∑ p ∈ (OMA.S_mo_376217.gapProduct n).primeFactors, p : ℕ) : ℝ) := by
    simp [OMA.S_mo_376217.primeDivisorSum]
  rw [hcast]
  exact_mod_cast hnat

private lemma nth_prime_le_mul_log {N : ℕ} (hN : 10 ≤ N) :
    (Nat.nth Nat.Prime N : ℝ) ≤ 16 * (N : ℝ) * Real.log (N : ℝ) := by
  set p := Nat.nth Nat.Prime N
  have hp2 : 2 ≤ p := (Nat.prime_nth_prime N).two_le
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hcheb : (p : ℝ) * Real.log 2 - Real.log ((p : ℝ) + 1) ≤
      (Nat.primeCounting p : ℝ) * Real.log (p : ℝ) :=
    (Chebyshev.psi_ge p).trans (Chebyshev.psi_le_primeCounting_mul_log p)
  rw [primeCounting_nth_prime N] at hcheb
  have hlog_le : Real.log (p : ℝ) ≤ Real.log ((p : ℝ) + 1) :=
    Real.log_le_log hp_pos (by linarith)
  have hmain_cheb : (p : ℝ) * (1 / 2 : ℝ) ≤ ((N : ℝ) + 2) * Real.log ((p : ℝ) + 1) := by
    have h1 : (p : ℝ) * (1 / 2 : ℝ) ≤ (p : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 hp_pos.le
    have h2 : ((N + 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ ((N : ℝ) + 1) * Real.log ((p : ℝ) + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith
  have hlog_sqrt : Real.log ((p : ℝ) + 1) ≤ 2 * Real.sqrt ((p : ℝ) + 1) := by
    have hsq_pos : 0 < Real.sqrt ((p : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have h1 : Real.log (Real.sqrt ((p : ℝ) + 1)) ≤ Real.sqrt ((p : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos hsq_pos
    have h2 : Real.log ((p : ℝ) + 1) = 2 * Real.log (Real.sqrt ((p : ℝ) + 1)) := by
      rw [Real.log_sqrt (by linarith)]
      ring
    linarith
  have hsqrt_le : Real.sqrt ((p : ℝ) + 1) ≤ 2 * Real.sqrt (p : ℝ) := by
    calc
      Real.sqrt ((p : ℝ) + 1) ≤ Real.sqrt (4 * (p : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 4 * Real.sqrt (p : ℝ) := Real.sqrt_mul (by norm_num) (p : ℝ)
      _ = 2 * Real.sqrt (p : ℝ) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_bound : Real.sqrt (p : ℝ) ≤ 8 * ((N : ℝ) + 2) := by
    have h1 : (p : ℝ) * (1 / 2 : ℝ) ≤ 4 * ((N : ℝ) + 2) * Real.sqrt (p : ℝ) := by
      have h2 : Real.log ((p : ℝ) + 1) ≤ 4 * Real.sqrt (p : ℝ) := by linarith
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) + 2 by positivity]
    have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hsq_eq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    nlinarith
  have hp_poly : (p : ℝ) ≤ 64 * ((N : ℝ) + 2) ^ 2 := by
    have h1 : Real.sqrt (p : ℝ) ^ 2 ≤ (8 * ((N : ℝ) + 2)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_bound 2
    rw [Real.sq_sqrt hp_pos.le] at h1
    linarith
  have hN_real : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp1_le : (p : ℝ) + 1 ≤ (N : ℝ) ^ 4 := by
    have h1 : 64 * ((N : ℝ) + 2) ^ 2 + 1 ≤ 100 * (N : ℝ) ^ 2 := by nlinarith
    have h2 : 100 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
      have hNsq : (100 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (N : ℝ), show (N : ℝ) ^ 4 = (N : ℝ) ^ 2 * (N : ℝ) ^ 2 by ring]
    linarith
  have hlog_p1 : Real.log ((p : ℝ) + 1) ≤ 4 * Real.log (N : ℝ) := by
    calc
      Real.log ((p : ℝ) + 1) ≤ Real.log ((N : ℝ) ^ 4) :=
        Real.log_le_log (by linarith) hp1_le
      _ = 4 * Real.log (N : ℝ) := by
        rw [Real.log_pow]
        norm_num
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have h3 : (p : ℝ) * (1 / 2 : ℝ) ≤ ((N : ℝ) + 2) * (4 * Real.log (N : ℝ)) :=
    hmain_cheb.trans (mul_le_mul_of_nonneg_left hlog_p1 (by positivity))
  nlinarith

end OMA_mo_376217_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376217.main) := by
  intro hmain
  rw [Asymptotics.isBigO_iff] at hmain
  rcases hmain with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨N₀, hN₀⟩
  set K : ℝ := max C 0 + 1000
  have hK_ge : 1000 ≤ K := by
    dsimp [K]
    linarith [le_max_right C 0]
  have hKC : C + 1 ≤ K := by
    dsimp [K]
    linarith [le_max_left C 0]
  set M : ℕ := max (max N₀ 10) (Nat.ceil (Real.exp (K ^ 2)) + 1)
  have hM_N₀ : N₀ ≤ M := le_trans (le_max_left N₀ 10) (le_max_left _ _)
  have hM_10 : 10 ≤ M := le_trans (le_max_right N₀ 10) (le_max_left _ _)
  have hM_real : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_10
  have hM_exp : Real.exp (K ^ 2) ≤ (M : ℝ) := by
    have h1 : Nat.ceil (Real.exp (K ^ 2)) ≤ M := by
      have := le_max_right (max N₀ 10) (Nat.ceil (Real.exp (K ^ 2)) + 1)
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlogM_ge : K ^ 2 ≤ Real.log (M : ℝ) := by
    rw [← Real.log_exp (K ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hM_exp
  have hlogM_pos : 0 < Real.log (M : ℝ) := by nlinarith
  have hlogM_half : K ≤ Real.log (M : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (K ^ 2) ^ (1 / 2 : ℝ) ≤ Real.log (M : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlogM_ge (by norm_num)
    have h2 : (K ^ 2) ^ (1 / 2 : ℝ) = K := by
      rw [← Real.rpow_natCast K 2, ← Real.rpow_mul (by linarith)]
      norm_num
    linarith
  have hlower_term :
      ∀ n ∈ Icc M (2 * M),
        (M : ℝ) * Real.log (M : ℝ) ^ (3 / 2 : ℝ) ≤ OMA.S_mo_376217.primeDivisorSum n := by
    intro n hn
    have hnM : M ≤ n := (mem_Icc.mp hn).1
    have hn_real : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
    have hbound := hN₀ n (le_trans hM_N₀ hnM)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
    have hlogn_ge : Real.log (M : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) hn_real
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlogM_pos hlogn_ge
    have hlogn_half : K ≤ Real.log (n : ℝ) ^ (1 / 2 : ℝ) :=
      hlogM_half.trans (Real.rpow_le_rpow hlogM_pos.le hlogn_ge (by norm_num))
    have hrpow_split : Real.log (n : ℝ) ^ (3 / 2 : ℝ) =
        Real.log (n : ℝ) * Real.log (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlogn_pos, Real.rpow_one]
    have habs_rhs : |(n : ℝ) * Real.log (n : ℝ)| = (n : ℝ) * Real.log (n : ℝ) :=
      abs_of_nonneg (mul_nonneg (by positivity) hlogn_pos.le)
    rw [habs_rhs] at hbound
    have hsub : 2 * (n : ℝ) * Real.log (n : ℝ) ^ (3 / 2 : ℝ) -
        OMA.S_mo_376217.primeDivisorSum n ≤ C * ((n : ℝ) * Real.log (n : ℝ)) := by
      have := neg_le_of_abs_le hbound
      linarith
    have hC_le : C * ((n : ℝ) * Real.log (n : ℝ)) ≤
        (n : ℝ) * Real.log (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hrpow_split]
      have h1 : C ≤ Real.log (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity) hlogn_pos.le]
    have hpds_n : (n : ℝ) * Real.log (n : ℝ) ^ (3 / 2 : ℝ) ≤
        OMA.S_mo_376217.primeDivisorSum n := by linarith
    have hrpow_mono : Real.log (M : ℝ) ^ (3 / 2 : ℝ) ≤ Real.log (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hlogM_pos.le hlogn_ge (by norm_num)
    have hmul_mono : (M : ℝ) * Real.log (M : ℝ) ^ (3 / 2 : ℝ) ≤
        (n : ℝ) * Real.log (n : ℝ) ^ (3 / 2 : ℝ) :=
      mul_le_mul hn_real hrpow_mono (Real.rpow_nonneg hlogM_pos.le _) (by positivity)
    exact hmul_mono.trans hpds_n
  have hlower_sum :
      (M : ℝ) ^ 2 * Real.log (M : ℝ) * K ≤
        ∑ n ∈ Icc 1 (2 * M), OMA.S_mo_376217.primeDivisorSum n := by
    have hsub : Icc M (2 * M) ⊆ Icc 1 (2 * M) := by
      intro n hn
      rw [mem_Icc] at hn ⊢
      omega
    have hnonneg : ∀ n ∈ Icc 1 (2 * M), 0 ≤ OMA.S_mo_376217.primeDivisorSum n := by
      intro n _
      exact sum_nonneg (fun p _ => Nat.cast_nonneg p)
    have h1 : ∑ n ∈ Icc M (2 * M), OMA.S_mo_376217.primeDivisorSum n ≤
        ∑ n ∈ Icc 1 (2 * M), OMA.S_mo_376217.primeDivisorSum n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnonneg n hn)
    have h2 : ∑ _n ∈ Icc M (2 * M), (M : ℝ) * Real.log (M : ℝ) ^ (3 / 2 : ℝ) ≤
        ∑ n ∈ Icc M (2 * M), OMA.S_mo_376217.primeDivisorSum n :=
      sum_le_sum hlower_term
    have hcard : (Icc M (2 * M)).card = M + 1 := by
      rw [Nat.card_Icc]
      omega
    rw [sum_const, hcard, nsmul_eq_mul] at h2
    have hrpow_M : Real.log (M : ℝ) ^ (3 / 2 : ℝ) =
        Real.log (M : ℝ) * Real.log (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlogM_pos, Real.rpow_one]
    have h3 : (M : ℝ) ^ 2 * Real.log (M : ℝ) * K ≤
        ((M + 1 : ℕ) : ℝ) * ((M : ℝ) * Real.log (M : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [hrpow_M]
      push_cast
      have hM_le : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
      have hK_mul : Real.log (M : ℝ) * K ≤ Real.log (M : ℝ) * Real.log (M : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hlogM_half hlogM_pos.le
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (M : ℝ) by positivity) hlogM_pos.le]
    exact h3.trans (h2.trans h1)
  have hupper_sum :
      ∑ n ∈ Icc 1 (2 * M), OMA.S_mo_376217.primeDivisorSum n ≤
        192 * (M : ℝ) ^ 2 * Real.log (M : ℝ) := by
    have h1 := OMA_mo_376217_Proof.sum_primeDivisorSum_le (2 * M)
    have h2 := OMA_mo_376217_Proof.nth_prime_le_mul_log (N := 2 * M) (by omega)
    have hlog2M : Real.log ((2 * M : ℕ) : ℝ) ≤ 2 * Real.log (M : ℝ) := by
      have hle : ((2 * M : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
        push_cast
        nlinarith
      calc
        Real.log ((2 * M : ℕ) : ℝ) ≤ Real.log ((M : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hle
        _ = 2 * Real.log (M : ℝ) := by
          rw [Real.log_pow]
          norm_num
    have h3 : (Nat.nth Nat.Prime (2 * M) : ℝ) ≤ 64 * (M : ℝ) * Real.log (M : ℝ) := by
      have h2' : (Nat.nth Nat.Prime (2 * M) : ℝ) ≤
          16 * ((2 * M : ℕ) : ℝ) * (2 * Real.log (M : ℝ)) :=
        h2.trans (mul_le_mul_of_nonneg_left hlog2M (by positivity))
      push_cast at h2'
      linarith
    have h4 : ((2 * M + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) := by
      push_cast
      linarith
    have h5 : ((2 * M + 1 : ℕ) : ℝ) * (Nat.nth Nat.Prime (2 * M) : ℝ) ≤
        3 * (M : ℝ) * (64 * (M : ℝ) * Real.log (M : ℝ)) :=
      mul_le_mul h4 h3 (by positivity) (by positivity)
    linarith
  have hcomb : (M : ℝ) ^ 2 * Real.log (M : ℝ) * K ≤ 192 * (M : ℝ) ^ 2 * Real.log (M : ℝ) :=
    hlower_sum.trans hupper_sum
  have hpos : 0 < (M : ℝ) ^ 2 * Real.log (M : ℝ) := by positivity
  have hK_le : K ≤ 192 := by nlinarith
  linarith
