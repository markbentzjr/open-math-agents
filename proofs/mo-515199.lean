import OMAStatements.S_mo_515199
import Mathlib

open Filter Topology Finset

private theorem index_le_decimal (n : ℕ) : n ≤ 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hh : 0 < (10 : ℕ) ^ n := by positivity
    omega

private theorem eventually_le_partial (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hu : ∀ i, d i ≤ 2) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ j ≥ N, j > 0 → d (j-1) ≤ ∑ k ∈ range N, d k := by
  let P : ℕ → ℝ := fun N => ∑ k ∈ range N, d k
  have hm : Monotone P := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun k _ _ => hd k)
  by_cases hb : ∃ K, 2 ≤ P K
  · obtain ⟨K,hK⟩ := hb
    exact ⟨K, fun N hN j _ _ => (hu _).trans (hK.trans (hm hN))⟩
  · by_cases hz : ∀ k, d k = 0
    · exact ⟨0, by simp [hz]⟩
    · obtain ⟨k,hk⟩ := not_forall.mp hz
      have hp : 0 < d k := lt_of_le_of_ne (hd k) (Ne.symm hk)
      have hlim := tendsto_atTop_ciSup hm
        (show BddAbove (Set.range P) from ⟨2, by
          rintro _ ⟨i,rfl⟩
          exact le_of_not_ge (fun he => hb ⟨i,he⟩)⟩)
      have hdiff := (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
      have hzero : Tendsto d atTop (𝓝 0) := by
        simpa only [Function.comp_def, P, Finset.sum_range_succ, add_sub_cancel_left, sub_self] using hdiff
      obtain ⟨L,hL⟩ := eventually_atTop.mp (hzero.eventually (gt_mem_nhds hp))
      refine ⟨max (k+1) (L+1), fun N hN j hj _ => ?_⟩
      have h1 : k < N := by omega
      have h2 : L ≤ j-1 := by omega
      exact (hL _ h2).le.trans (Finset.single_le_sum (f := d) (fun i _ => hd i)
        (Finset.mem_range.mpr h1))

theorem OMA.solution : type_of% @OMA.S_mo_515199.main := by
  intro u hu
  have huu (j : ℕ) := abs_le.mp (hu j)
  obtain ⟨A,hA⟩ := eventually_le_partial (fun k => 1-u (k+1))
    (fun i => by linarith [(huu (i+1)).2]) (fun i => by linarith [(huu (i+1)).1])
  obtain ⟨B,hB⟩ := eventually_le_partial (fun k => 1+u (k+1))
    (fun i => by linarith [(huu (i+1)).1]) (fun i => by linarith [(huu (i+1)).2])
  let C : ℕ := max A B
  have hp : (0 : ℝ) < (10 : ℝ)^C := by positivity
  have ho : (1 : ℝ) ≤ (10 : ℝ)^C := one_le_pow₀ (by norm_num)
  obtain ⟨x,hxi,hx1,hx2⟩ := exists_irrational_btwn
    (show (1 : ℝ) < 1 + 1/(10 : ℝ)^C from lt_add_of_pos_right _ (by positivity))
  refine ⟨x,hxi,⟨hx1.le,?_⟩,?_⟩
  · have h := (div_le_iff₀ hp).mpr (show (1:ℝ) ≤ 1*((10 : ℝ)^C) by simpa using ho)
    linarith
  · intro n
    let N : ℕ := 10^n
    let j : ℕ := ⌊x * (10 : ℝ)^n⌋₊
    have hpos : 0 < N := by dsimp [N]; positivity
    have hcast : (N : ℝ) = (10 : ℝ)^n := by norm_cast
    have hx : (N : ℝ) ≤ x * (10 : ℝ)^n := by
      rw [hcast]
      simpa using mul_le_mul_of_nonneg_right hx1.le (show 0 ≤ (10 : ℝ)^n by positivity)
    have hle : N ≤ j := Nat.le_floor hx
    change |(∑ k ∈ range N, u (k+1)) - u j| ≤ (10 : ℝ)^n - 1
    rw [← hcast]
    have help (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) : f (N-1) ≤ ∑ k ∈ range N, f k :=
      Finset.single_le_sum (fun i _ => hf i) (Finset.mem_range.mpr (by omega))
    have hboth : (1-u j ≤ ∑ k ∈ range N, (1-u (k+1))) ∧
        (1+u j ≤ ∑ k ∈ range N, (1+u (k+1))) := by
      have hjpos : 0 < j := hpos.trans_le hle
      by_cases hNC : C ≤ N
      · simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using
          And.intro (hA N (show A ≤ N by dsimp [C] at hNC; omega) j hle hjpos)
            (hB N (show B ≤ N by dsimp [C] at hNC; omega) j hle hjpos)
      · have hnC : n ≤ C := by
          have hnn : n ≤ N := by
            dsimp [N]
            exact index_le_decimal n
          omega
        have hpow : (10 : ℝ)^n ≤ (10 : ℝ)^C := pow_le_pow_right₀ (by norm_num) hnC
        have hj : j = N := by
          apply (Nat.floor_eq_iff (by positivity)).mpr
          refine ⟨hx,?_⟩
          rw [hcast]
          calc
            x * (10 : ℝ)^n < (1 + 1/(10 : ℝ)^C) * (10 : ℝ)^n :=
              mul_lt_mul_of_pos_right hx2 (by positivity)
            _ ≤ (10 : ℝ)^n + 1 := by
              rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
              exact add_le_add_right ((div_le_one hp).mpr hpow) _
        rw [hj]
        simpa only [Nat.sub_add_cancel (show 1 ≤ N by omega)] using
          And.intro (help (fun k => 1-u (k+1)) (fun i => by linarith [(huu (i+1)).2]))
            (help (fun k => 1+u (k+1)) (fun i => by linarith [(huu (i+1)).1]))
    have hminus := hboth.1
    rw [Finset.sum_sub_distrib] at hminus
    have hplus := hboth.2
    rw [Finset.sum_add_distrib] at hplus
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hplus hminus
    exact abs_le.mpr ⟨by linarith [hplus], by linarith [hminus]⟩