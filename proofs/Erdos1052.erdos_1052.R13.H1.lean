import OMAReductions.R_Erdos1052_erdos_1052_R13

-- Step Erdos1052.erdos_1052.R13.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R13
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R13_H1

open EuclideanGeometry 
open scoped BigOperators Classical

set_option maxHeartbeats 1000000 in
private lemma od_T : ∀ m : ℕ, ∑ q ∈ (Finset.range (2 * m + 4)).filter (fun q => 5 ≤ q ∧ q % 2 = 1),
    1 / ((q : ℚ)) ^ 2 ≤ 1 / 8 - 1 / (2 * (2 * (m : ℚ) + 4)) := by
  intro m
  induction m with
  | zero =>
    rw [Finset.filter_eq_empty_iff.mpr (by intro x hx; rw [Finset.mem_range] at hx; omega)]
    norm_num
  | succ m ih =>
    have e : 2 * (m + 1) + 4 = (2 * m + 4) + 1 + 1 := by ring
    rw [e, Finset.range_add_one, Finset.range_add_one, Finset.filter_insert, Finset.filter_insert,
      if_pos (by omega : 5 ≤ 2 * m + 4 + 1 ∧ (2 * m + 4 + 1) % 2 = 1),
      if_neg (by omega : ¬ (5 ≤ 2 * m + 4 ∧ (2 * m + 4) % 2 = 1))]
    rw [Finset.sum_insert (by rw [Finset.mem_filter, Finset.mem_range]; omega)]
    have key : 1 / (((2 * m + 4 + 1 : ℕ) : ℚ)) ^ 2 ≤
        1 / (2 * (2 * (m : ℚ) + 4)) - 1 / (2 * (2 * ((m + 1 : ℕ) : ℚ) + 4)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      nlinarith
    linarith [ih, key]

set_option maxHeartbeats 1000000 in
private lemma od_hsum (R : Finset ℕ) (hR : ∀ q ∈ R, q.Prime ∧ 5 ≤ q) :
    ∑ q ∈ R, 1 / ((q : ℚ)) ^ 2 ≤ 1 / 8 := by
  have hsub : R ⊆ (Finset.range (2 * R.sup (fun x => x) + 4)).filter (fun q => 5 ≤ q ∧ q % 2 = 1) := by
    intro q hq
    obtain ⟨hqp, hq5⟩ := hR q hq
    have hodd : q % 2 = 1 := by
      rcases hqp.eq_two_or_odd with h | h
      · omega
      · exact h
    have hle : q ≤ R.sup (fun x => x) := Finset.le_sup (f := fun x => x) hq
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => (by positivity : (0 : ℚ) ≤ 1 / ((i : ℚ)) ^ 2))
  have h2 := od_T (R.sup (fun x => x))
  have h3 : (0 : ℚ) ≤ 1 / (2 * (2 * ((R.sup (fun x => x) : ℕ) : ℚ) + 4)) := by positivity
  linarith

set_option maxHeartbeats 1000000 in
private lemma od_PL (x : ℕ → ℚ) (hx : ∀ q, 0 ≤ x q) : ∀ T : Finset ℕ, (∑ q ∈ T, x q) < 1 →
    (∏ q ∈ T, (1 + x q)) * (1 - ∑ q ∈ T, x q) ≤ 1 := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | insert a s hj ih =>
    intro hs
    rw [Finset.sum_insert hj] at hs
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hS0 : (0:ℚ) ≤ ∑ q ∈ s, x q := Finset.sum_nonneg (fun q _ => hx q)
    have hP0 : (0:ℚ) ≤ ∏ q ∈ s, (1 + x q) := Finset.prod_nonneg (fun q _ => (by linarith [hx q] : (0:ℚ) ≤ 1 + x q))
    have hxj := hx a
    have h1 := ih (by linarith)
    nlinarith [mul_nonneg hP0 (mul_nonneg hxj hS0), mul_nonneg hP0 (mul_nonneg hxj hxj)]

set_option maxHeartbeats 2000000 in
private lemma od_r13 :
  (∀ (R : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441) ∧
  ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) →
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      (14 / 13 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) ∧
    (∑ p ∈ S, (1 + p).factorization 2 ≤ 15 →
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 7056 / 4225) := by
  refine ⟨?_, ?_⟩
  · intro R e hR
    have hx0 : ∀ q, (0 : ℚ) ≤ 1 / ((q ^ e q : ℕ) : ℚ) := fun q => by positivity
    have hfac : ∀ q ∈ R, 1 / ((q ^ e q : ℕ) : ℚ) ≤ 1 / ((q : ℚ)) ^ 2 := by
      intro q hq
      obtain ⟨hqp, hq5, he⟩ := hR q hq
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hqp.one_lt.le
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      exact pow_le_pow_right₀ hq1 he
    have hs1 : ∑ q ∈ R, 1 / ((q ^ e q : ℕ) : ℚ) ≤ 1 / 8 :=
      (Finset.sum_le_sum hfac).trans (od_hsum R (fun q hq => ⟨(hR q hq).1, (hR q hq).2.1⟩))
    have hP := od_PL (fun q => 1 / ((q ^ e q : ℕ) : ℚ)) hx0 R (by linarith)
    have hP0 : (0 : ℚ) ≤ ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) :=
      Finset.prod_nonneg (fun q _ => by positivity)
    try simp only at hP
    nlinarith
  · intro S hS
    have hv : ∀ p ∈ S, ∀ k : ℕ, 2 ^ k ∣ 1 + p → k ≤ (1 + p).factorization 2 := by
      intro p _ k hk
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hk
    have hodd : ∀ p ∈ S, p % 2 = 1 := by
      intro p hp
      obtain ⟨hpp, hp7, _⟩ := hS p hp
      rcases hpp.eq_two_or_odd with h | h
      · omega
      · exact h
    have hv1 : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
      intro p hp
      exact hv p hp 1 (by have := hodd p hp; rw [pow_one]; omega)
    refine ⟨?_, ?_⟩
    · rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod (fun p _ => by positivity)
      intro p hp
      obtain ⟨hpp, hp7, hp6⟩ := hS p hp
      rcases (show p = 7 ∨ 13 ≤ p by omega) with h | h
      · have h3 : 3 ≤ (1 + p).factorization 2 := hv p hp 3 (by rw [h]; norm_num)
        calc 1 + 1 / (p : ℚ) ≤ (14 / 13 : ℚ) ^ 3 := by rw [h]; norm_num
          _ ≤ (14 / 13 : ℚ) ^ (1 + p).factorization 2 := pow_le_pow_right₀ (by norm_num) h3
      · have hpq : (13 : ℚ) ≤ p := by exact_mod_cast h
        calc 1 + 1 / (p : ℚ) ≤ (14 / 13 : ℚ) ^ 1 := by
              rw [pow_one]
              have : 1 / (p : ℚ) ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) hpq
              linarith
          _ ≤ (14 / 13 : ℚ) ^ (1 + p).factorization 2 := pow_le_pow_right₀ (by norm_num) (hv1 p hp)
    · intro hv15
      set c : ℚ := 38 / 37 with hc
      set w : ℕ → ℚ := fun p => (if p = 7 then (53 / 50 : ℚ) else 1) * (if p = 13 then (21 / 20 : ℚ) else 1)
        with hw
      have hc1 : (1 : ℚ) ≤ c := by rw [hc]; norm_num
      have hfac : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ w p * c ^ (1 + p).factorization 2 := by
        intro p hp
        obtain ⟨hpp, hp7, hp6⟩ := hS p hp
        have hpo := hodd p hp
        by_cases h7 : p = 7
        · have h3 : 3 ≤ (1 + p).factorization 2 := hv p hp 3 (by rw [h7]; norm_num)
          have hwp : w p = 53 / 50 := by rw [hw, h7]; norm_num
          rw [hwp]
          calc 1 + 1 / (p : ℚ) ≤ 53 / 50 * c ^ 3 := by rw [h7, hc]; norm_num
            _ ≤ 53 / 50 * c ^ (1 + p).factorization 2 := by
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc1 h3) (by norm_num)
        by_cases h13 : p = 13
        · have hwp : w p = 21 / 20 := by rw [hw, h13]; norm_num
          rw [hwp]
          calc 1 + 1 / (p : ℚ) ≤ 21 / 20 * c ^ 1 := by rw [h13, hc]; norm_num
            _ ≤ 21 / 20 * c ^ (1 + p).factorization 2 := by
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc1 (hv1 p hp)) (by norm_num)
        have hwp : w p = 1 := by simp [hw, h7, h13]
        rw [hwp, one_mul]
        by_cases h4 : p % 4 = 3
        · have h2 : 2 ≤ (1 + p).factorization 2 := hv p hp 2 (by norm_num; omega)
          have h19 : (19 : ℚ) ≤ p := by exact_mod_cast (show 19 ≤ p by omega)
          calc 1 + 1 / (p : ℚ) ≤ c ^ 2 := by
                have : 1 / (p : ℚ) ≤ 1 / 19 := one_div_le_one_div_of_le (by norm_num) h19
                rw [hc]
                have hcc : ((38 : ℚ) / 37) ^ 2 = 1444 / 1369 := by norm_num
                rw [hcc]
                linarith
            _ ≤ c ^ (1 + p).factorization 2 := pow_le_pow_right₀ hc1 h2
        · have h25 : p ≠ 25 := by rintro rfl; norm_num at hpp
          have h37 : (37 : ℚ) ≤ p := by exact_mod_cast (show 37 ≤ p by omega)
          calc 1 + 1 / (p : ℚ) ≤ c ^ 1 := by
                have : 1 / (p : ℚ) ≤ 1 / 37 := one_div_le_one_div_of_le (by norm_num) h37
                rw [hc, pow_one]
                linarith
            _ ≤ c ^ (1 + p).factorization 2 := pow_le_pow_right₀ hc1 (hv1 p hp)
      have hprod : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ S, (w p * c ^ (1 + p).factorization 2) :=
        Finset.prod_le_prod (fun p _ => by positivity) hfac
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
      have hwS : ∏ p ∈ S, w p ≤ 53 / 50 * (21 / 20) := by
        rw [hw]
        simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq']
        split_ifs <;> norm_num
      have hcp : c ^ (∑ p ∈ S, (1 + p).factorization 2) ≤ c ^ 15 := pow_le_pow_right₀ hc1 hv15
      have hc0 : (0 : ℚ) ≤ c ^ (∑ p ∈ S, (1 + p).factorization 2) := by positivity
      have hw0 : (0 : ℚ) ≤ ∏ p ∈ S, w p := Finset.prod_nonneg (fun p _ => by rw [hw]; positivity)
      have hfin : (53 / 50 * (21 / 20) : ℚ) * c ^ 15 < 7056 / 4225 := by rw [hc]; norm_num
      calc ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ (∏ p ∈ S, w p) * c ^ (∑ p ∈ S, (1 + p).factorization 2) := hprod
        _ ≤ (53 / 50 * (21 / 20)) * c ^ 15 := mul_le_mul hwS hcp hc0 (by norm_num)
        _ < 7056 / 4225 := hfin

theorem leaf : OMA.R_Erdos1052_erdos_1052_R13.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R13.H1
  exact od_r13

end ODStep_Erdos1052_erdos_1052_R13_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R13.H1 := ODStep_Erdos1052_erdos_1052_R13_H1.leaf
