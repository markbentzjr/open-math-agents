import FormalConjectures.ErdosProblems.«294»

-- Problem: Erdős Problem 294 — erdos graham upper
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/294.lean:82 (declaration Erdos294.erdos_294.variants.erdos_graham_upper)
-- Credit: @vkascheev (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Real Finset

namespace OMAHelp

theorem key (p N : ℕ) (hp : p.Prime) (h : (N / p) * Nat.lcmUpto (N / p) < p) :
    ¬ Erdos294.HasUnitFractionSolution p N := by
  rintro ⟨s, hps, hs, hsum⟩
  set L := N / p
  set D := Nat.lcmUpto L
  set J := s.filter (p ∣ ·)
  set R := s.filter (¬ p ∣ ·)
  set E := ∏ n ∈ R, n
  have hp2 := hp.two_le
  have hpos : ∀ n ∈ s, 0 < n := fun n hn => by have := (hs n hn).1; omega
  have hDpos : 0 < D := Nat.lcmUpto_pos L
  have hJm : ∀ n ∈ J, n / p ∈ Icc 1 L := fun n hn => mem_Icc.2
    ⟨(Nat.one_le_div_iff hp.pos).2 (hs n (mem_filter.1 hn).1).1, Nat.div_le_div_right (hs n (mem_filter.1 hn).1).2⟩
  have hdivJ : ∀ n ∈ J, n / p ∣ D := fun n hn => dvd_lcm (f := id) (hJm n hn)
  have hnat : p * D * E = (∑ n ∈ R, p * D * (E / n)) + E * ∑ n ∈ J, D / (n / p) := by
    apply Nat.cast_injective (R := ℚ)
    have e1 : ((p * D * E : ℕ) : ℚ) = ∑ n ∈ s, ((p * D * E : ℕ) : ℚ) * (1 / n) := by
      rw [← mul_sum, hsum, mul_one]
    rw [e1, ← sum_filter_add_sum_filter_not s (p ∣ ·)]
    push_cast
    rw [add_comm, mul_sum]
    congr 1
    · refine sum_congr rfl fun n hn => ?_
      have := hpos n (mem_filter.1 hn).1
      rw [Nat.cast_div (dvd_prod_of_mem _ hn : n ∣ E) (by positivity)]
      field_simp
      rfl
    · refine sum_congr rfl fun n hn => ?_
      have hnp := (mem_filter.1 hn).2
      have := hpos n (mem_filter.1 hn).1
      have : 0 < n / p := Nat.div_pos (Nat.le_of_dvd this hnp) hp.pos
      have : (p : ℚ) ≠ 0 := mod_cast hp.ne_zero
      rw [Nat.cast_div (hdivJ n hn) (by positivity), Nat.cast_div hnp this]
      field_simp
  set A := ∑ n ∈ J, D / (n / p)
  have hdvd : p ∣ E * A := by
    have h2 : p ∣ p * D * E := (dvd_mul_right p D).mul_right E
    rw [hnat] at h2
    exact (Nat.dvd_add_right (dvd_sum fun n _ => (dvd_mul_right p D).mul_right _)).1 h2
  have hApos : 0 < A := by
    have : D / (p / p) ≤ A := single_le_sum (f := fun n => D / (n / p))
      (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hps, dvd_refl p⟩)
    rw [Nat.div_self hp.pos, Nat.div_one] at this
    omega
  have hcard : J.card ≤ L :=
    (card_le_card_of_injOn (fun n => n / p) (t := Icc 1 L) hJm fun a ha b hb e => by
      rw [← Nat.div_mul_cancel (mem_filter.1 ha).2, ← Nat.div_mul_cancel (mem_filter.1 hb).2]
      exact congrArg (· * p) e).trans (by simp)
  have hAle : A ≤ L * D :=
    (sum_le_card_nsmul _ _ _ fun n _ => Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ hcard)
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with h' | h'
  · obtain ⟨n, hn, hpn⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h'
    exact (mem_filter.1 hn).2 hpn
  · have := Nat.le_of_dvd hApos h'
    omega

theorem bound_ev : ∀ᶠ N : ℕ in atTop, (Erdos294.t N : ℝ) ≤ 200 * ((N : ℝ) / log N) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := hlog.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1 / 4))
  have h2 := hlog.eventually_ge_atTop 1
  filter_upwards [h1, h2, eventually_ge_atTop 2] with N h1 h2 hN2
  set x := log (N : ℝ)
  have hx0 : 0 < x := by linarith
  have hNpos : (0 : ℝ) < N := by have : (2 : ℝ) ≤ N := mod_cast hN2
                                 linarith
  have hxN : x < N := by
    have := log_le_sub_one_of_pos hNpos
    linarith
  have hexp : exp x = N := exp_log hNpos
  have hq0 : 0 ≤ 100 * (N : ℝ) / x := by positivity
  have hq1 : 1 ≤ 100 * (N : ℝ) / x := by
    rw [le_div_iff₀ hx0]; linarith
  set n0 := ⌊100 * (N : ℝ) / x⌋₊
  have hn0 : n0 ≠ 0 := (Nat.floor_pos.2 hq1).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n0 hn0
  have hp_gt : 100 * (N : ℝ) / x < p := by
    have h3 := Nat.lt_floor_add_one (100 * (N : ℝ) / x)
    have h4 : (n0 : ℝ) + 1 ≤ p := mod_cast hlt
    linarith
  have hp_le : (p : ℝ) ≤ 200 * ((N : ℝ) / x) := by
    have h3 : (p : ℝ) ≤ 2 * n0 := mod_cast hle
    have h4 := Nat.floor_le hq0
    have : 200 * ((N : ℝ) / x) = 2 * (100 * N / x) := by ring
    linarith
  have hppos : (0 : ℝ) < p := mod_cast hp.pos
  have hkey : (N / p) * Nat.lcmUpto (N / p) < p := by
    set L := N / p
    have hL : (L : ℝ) ≤ x / 100 := by
      have h5 := (div_lt_iff₀ hx0).1 hp_gt
      calc (L : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
        _ ≤ x / 100 := by
          rw [div_le_div_iff₀ hppos (by norm_num)]; nlinarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hD : (Nat.lcmUpto L : ℝ) ≤ exp (0.07 * x) := by
      have hψ := Chebyshev.psi_le_const_mul_self hL0
      rw [Chebyshev.psi_eq_log_lcmUpto] at hψ
      have hl4 : log 4 ≤ 3 := by
        have := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4); linarith
      have hDpos : (0 : ℝ) < Nat.lcmUpto L := mod_cast Nat.lcmUpto_pos L
      calc (Nat.lcmUpto L : ℝ) = exp (log (Nat.lcmUpto L)) := (exp_log hDpos).symm
        _ ≤ exp (0.07 * x) := exp_le_exp.2 (by nlinarith)
    have hlx : log x ≤ x / 4 := by
      have := h1
      simp only [norm_eq_abs, id] at this
      rw [abs_of_pos hx0] at this
      have := le_abs_self (log x)
      linarith
    have hx2 : x ^ 2 ≤ exp (x / 2) := by
      calc x ^ 2 = exp (log x) ^ 2 := by rw [exp_log hx0]
        _ = exp (2 * log x) := by rw [← exp_nat_mul]; norm_num
        _ ≤ exp (x / 2) := exp_le_exp.2 (by linarith)
    have hmain : (x / 100) * exp (0.07 * x) ≤ 100 * (N : ℝ) / x := by
      rw [le_div_iff₀ hx0]
      have e1 : exp (x / 2) * exp (0.07 * x) ≤ exp x := by
        rw [← exp_add]; exact exp_le_exp.2 (by linarith)
      have e2 : x ^ 2 * exp (0.07 * x) ≤ exp (x / 2) * exp (0.07 * x) :=
        mul_le_mul_of_nonneg_right hx2 (exp_pos _).le
      nlinarith [exp_pos (0.07 * x)]
    have : ((L * Nat.lcmUpto L : ℕ) : ℝ) < p := by
      push_cast
      calc (L : ℝ) * Nat.lcmUpto L ≤ (x / 100) * exp (0.07 * x) :=
            mul_le_mul hL hD (by positivity) (by positivity)
        _ < p := by linarith
    exact_mod_cast this
  have ht : Erdos294.t N ≤ p := Nat.sInf_le ⟨hp.pos, key p N hp hkey⟩
  have : (Erdos294.t N : ℝ) ≤ p := mod_cast ht
  linarith

end OMAHelp

theorem OMA.solution : type_of% @Erdos294.erdos_294.variants.erdos_graham_upper := by
  apply Asymptotics.IsBigO.of_bound 200
  filter_upwards [OMAHelp.bound_ev, eventually_ge_atTop 2] with N h hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (log_nonneg hN'))]
  exact h
