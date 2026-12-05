import OMAStatements.S_oeis_a188474

-- Problem: A188474: A generalized Deutsch triangle.
-- Upstream: formal-conjectures statements/oeis-a188474.lean:0 (declaration OMA.S_oeis_a188474.main)
-- Credit: @thtsben2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a188474
open PowerSeries

private lemma catalan_eq_mathlib (k : ℕ) : OMA.S_oeis_a188474.catalan k = _root_.catalan k := by
  rw [OMA.S_oeis_a188474.catalan, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]

private noncomputable def catPS : PowerSeries ℤ :=
  mk (fun k => (OMA.S_oeis_a188474.catalan k : ℤ))

private lemma X_mul_catPS_sq : X * catPS ^ 2 = catPS - 1 := by
  ext n
  cases n with
  | zero =>
    simp [catPS, OMA.S_oeis_a188474.catalan]
  | succ n =>
    rw [map_sub, coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero]
    rw [← pow_one X, coeff_X_pow_mul' (catPS ^ 2) 1 (n + 1), if_pos (by omega)]
    simp only [Nat.add_sub_cancel, sq, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i catPS * coeff j catPS)]
    simp only [catPS, coeff_mk]
    have hcat : (∑ x ∈ Finset.range (n + 1),
        (OMA.S_oeis_a188474.catalan x : ℤ) * (OMA.S_oeis_a188474.catalan (n - x) : ℤ)) =
        (OMA.S_oeis_a188474.catalan (n + 1) : ℤ) := by
      simp_rw [catalan_eq_mathlib]
      rw [← Fin.sum_univ_eq_sum_range]
      exact_mod_cast (catalan_succ n).symm
    exact hcat

private def binomZ (n k : ℤ) : ℤ :=
  if n < 0 ∨ k < 0 then 0 else (Nat.choose n.toNat k.toNat : ℤ)

private lemma binomZ_pascal (n k : ℤ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    binomZ n k = binomZ (n - 1) (k - 1) + binomZ (n - 1) k := by
  simp only [binomZ]
  have h1 : ¬ (n < 0 ∨ k < 0) := by omega
  have h2 : ¬ (n - 1 < 0 ∨ k - 1 < 0) := by omega
  have h3 : ¬ (n - 1 < 0 ∨ k < 0) := by omega
  rw [if_neg h1, if_neg h2, if_neg h3]
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n = (n' : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = (k' : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  rw [hn', hk']
  have h1' : ((n' : ℤ) + 1).toNat = n' + 1 := by omega
  have h2' : ((k' : ℤ) + 1).toNat = k' + 1 := by omega
  have h3' : ((n' : ℤ) + 1 - 1).toNat = n' := by omega
  have h4' : ((k' : ℤ) + 1 - 1).toNat = k' := by omega
  rw [h1', h2', h3', h4', Nat.choose_succ_succ]
  push_cast
  ring

private lemma binomZ_pascal_zero (n : ℤ) (hn : 1 ≤ n) :
    binomZ n 0 = binomZ (n - 1) (-1) + binomZ (n - 1) 0 := by
  simp only [binomZ]
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  have h0 : (0 : ℤ).toNat = 0 := rfl
  rw [h0, Nat.choose_zero_right, Nat.choose_zero_right]
  ring

private def tTerm (m N : ℤ) : ℤ :=
  2 * binomZ (2 * m - 1) (N - 1) - binomZ (2 * m) N

private lemma tTerm_rec_eq (m N : ℕ) (hm : 1 ≤ m) (hN : 3 ≤ N) :
    (binomZ (2 * m) N - binomZ (2 * m) (N - 2)) -
      2 * (binomZ (2 * (m - 1)) N - binomZ (2 * (m - 1)) (N - 2)) =
    tTerm m N - 2 * tTerm m (N - 1) - tTerm m (N - 2) := by
  have hN1 : (1 : ℤ) ≤ N := by omega
  have hN2 : (1 : ℤ) ≤ N - 1 := by omega
  have hm2 : (1 : ℤ) ≤ 2 * m - 1 := by omega
  have hm1 : (1 : ℤ) ≤ 2 * m := by omega
  have hN_2_ge : (1 : ℤ) ≤ N - 2 := by omega
  have hp1 := binomZ_pascal (2 * m) N hm1 hN1
  have hp2 := binomZ_pascal (2 * m) (N - 2) hm1 hN_2_ge
  have hp3 := binomZ_pascal (2 * m - 1) N hm2 hN1
  have hp4 := binomZ_pascal (2 * m - 1) (N - 1) hm2 hN2
  have hp5 := binomZ_pascal (2 * m - 1) (N - 2) hm2 hN_2_ge
  have hp6 := binomZ_pascal (2 * m) (N - 1) hm1 hN2
  have hp7 : binomZ (2 * m - 1) (N - 3) = binomZ (2 * m - 2) (N - 4) + binomZ (2 * m - 2) (N - 3) := by
    by_cases hN3 : N = 3
    · subst hN3
      have h := binomZ_pascal_zero (2 * m - 1) hm2
      rw [show (2 * (m : ℤ) - 1 - 1) = 2 * m - 2 by ring] at h
      simpa using h
    · have h := binomZ_pascal (2 * m - 1) (N - 3) hm2 (by omega)
      rw [show (2 * (m : ℤ) - 1 - 1) = 2 * m - 2 by ring,
        show (N : ℤ) - 3 - 1 = N - 4 by ring] at h
      exact h
  rw [show (N : ℤ) - 2 - 1 = N - 3 by ring] at hp2 hp5
  rw [show (2 * (m : ℤ) - 1 - 1) = 2 * m - 2 by ring] at hp3 hp4 hp5
  rw [show (N : ℤ) - 1 - 1 = N - 2 by ring] at hp4 hp6
  rw [show (2 * ((m : ℤ) - 1)) = 2 * m - 2 by ring]
  simp only [tTerm]
  rw [show (N : ℤ) - 1 - 1 = N - 2 by ring, show (N : ℤ) - 2 - 1 = N - 3 by ring]
  linarith [hp1, hp2, hp3, hp4, hp5, hp6, hp7]

private def R (N : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 1 (N - 1), tTerm m N * (2 : ℤ) ^ (N - 1 - m)

private lemma R_two : R 2 = 1 := by
  simp [R, tTerm, binomZ]

private lemma R_three : R 3 = 2 := by
  simp [R, tTerm, binomZ, Finset.sum_Icc_succ_top]

private lemma tTerm_diag (m : ℕ) (hm : 1 ≤ m) : tTerm m m = 0 := by
  simp only [tTerm, binomZ]
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (2 * (m : ℤ) - 1).toNat = 2 * m - 1 := by omega
  have h2 : ((m : ℤ) - 1).toNat = m - 1 := by omega
  have h3 : (2 * (m : ℤ)).toNat = 2 * m := by omega
  have h4 : (m : ℤ).toNat = m := rfl
  rw [h1, h2, h3, h4]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hch : 2 * Nat.choose (2 * m + 1) m = Nat.choose (2 * (m + 1)) (m + 1) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ (2 * m + 1) m]
    have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
      congr 1; omega
    rw [hsymm]
    omega
  simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel]
  exact_mod_cast (by omega : (2 * Nat.choose (2 * m + 1) m : ℤ) - Nat.choose (2 * (m + 1)) (m + 1) = 0)

private lemma catalan_diff_eq (N : ℕ) (hN : 3 ≤ N) :
    (OMA.S_oeis_a188474.catalan (N - 1) : ℤ) =
      (Nat.choose (2 * N - 2) (N - 1) : ℤ) - (Nat.choose (2 * N - 2) N : ℤ) := by
  have h1 : (OMA.S_oeis_a188474.catalan (N - 1) : ℤ) = (_root_.catalan (N - 1) : ℤ) := by
    rw [catalan_eq_mathlib]
  rw [h1, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  have hmul : N * Nat.choose (2 * (N - 1)) N = (N - 1) * Nat.choose (2 * (N - 1)) (N - 1) := by
    have hcsr := Nat.choose_succ_right_eq (2 * (N - 1)) (N - 1)
    rw [show N - 1 + 1 = N by omega, show 2 * (N - 1) - (N - 1) = N - 1 by omega] at hcsr
    linarith
  have hdvd : N ∣ Nat.choose (2 * (N - 1)) (N - 1) := by
    have hcat := Nat.succ_dvd_centralBinom (N - 1)
    rw [Nat.centralBinom_eq_two_mul_choose, show N - 1 + 1 = N by omega] at hcat
    exact hcat
  have hdiv : Nat.choose (2 * (N - 1)) (N - 1) / N =
      Nat.choose (2 * (N - 1)) (N - 1) - Nat.choose (2 * (N - 1)) N := by
    have hN0 : 0 < N := by omega
    apply Nat.eq_sub_of_add_eq
    have hmul' : N * (Nat.choose (2 * (N - 1)) (N - 1) / N + Nat.choose (2 * (N - 1)) N) =
        N * Nat.choose (2 * (N - 1)) (N - 1) := by
      rw [mul_add, Nat.mul_div_cancel' hdvd, hmul]
      nth_rw 1 [← one_mul (Nat.choose (2 * (N - 1)) (N - 1))]
      rw [← add_mul, show 1 + (N - 1) = N by omega]
    exact mul_left_cancel₀ hN0.ne' hmul'
  rw [show N - 1 + 1 = N by omega, hdiv, show 2 * (N - 1) = 2 * N - 2 by omega]
  have hle : Nat.choose (2 * N - 2) N ≤ Nat.choose (2 * N - 2) (N - 1) := by
    have hmul_le : N * Nat.choose (2 * N - 2) N ≤ N * Nat.choose (2 * N - 2) (N - 1) := by
      rw [show 2 * N - 2 = 2 * (N - 1) by omega, hmul]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
  omega

private lemma catalan_diff_two_eq (N : ℕ) (hN : 3 ≤ N) :
    (OMA.S_oeis_a188474.catalan (N - 1) : ℤ) =
      (Nat.choose (2 * N - 4) (N - 2) : ℤ) - (Nat.choose (2 * N - 4) N : ℤ) := by
  rw [catalan_diff_eq N hN]
  have h1 : Nat.choose (2 * N - 2) (N - 1) =
      Nat.choose (2 * N - 3) (N - 2) + Nat.choose (2 * N - 3) (N - 1) := by
    rw [show 2 * N - 2 = (2 * N - 3) + 1 by omega, show N - 1 = (N - 2) + 1 by omega]
    exact Nat.choose_succ_succ (2 * N - 3) (N - 2)
  have h2 : Nat.choose (2 * N - 2) N =
      Nat.choose (2 * N - 3) (N - 1) + Nat.choose (2 * N - 3) N := by
    have h := Nat.choose_succ_succ (2 * N - 3) (N - 1)
    rw [show (2 * N - 3).succ = 2 * N - 2 by omega, show (N - 1).succ = N by omega] at h
    exact h
  have h3 : Nat.choose (2 * N - 3) (N - 2) =
      Nat.choose (2 * N - 4) (N - 3) + Nat.choose (2 * N - 4) (N - 2) := by
    rw [show 2 * N - 3 = (2 * N - 4) + 1 by omega, show N - 2 = (N - 3) + 1 by omega]
    exact Nat.choose_succ_succ (2 * N - 4) (N - 3)
  have h4 : Nat.choose (2 * N - 3) N =
      Nat.choose (2 * N - 4) (N - 1) + Nat.choose (2 * N - 4) N := by
    have h := Nat.choose_succ_succ (2 * N - 4) (N - 1)
    rw [show (2 * N - 4).succ = 2 * N - 3 by omega, show (N - 1).succ = N by omega] at h
    exact h
  have hsymm : Nat.choose (2 * N - 4) (N - 3) = Nat.choose (2 * N - 4) (N - 1) := by
    rw [← Nat.choose_symm (by omega : N - 1 ≤ 2 * N - 4)]
    congr 1; omega
  push_cast [h1, h2, h3, h4, hsymm]
  ring

private lemma R_rec (N : ℕ) (hN : 3 ≤ N) :
    R N - 4 * R (N - 1) - 4 * R (N - 2) = -(OMA.S_oeis_a188474.catalan (N - 1) : ℤ) := by
  have hR1 : 4 * R (N - 1) = ∑ m ∈ Finset.Icc 1 (N - 2), 2 * tTerm m (N - 1) * (2 : ℤ) ^ (N - 1 - m) := by
    rw [R, show N - 1 - 1 = N - 2 by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hpow : (2 : ℤ) ^ (N - 2 - m) * 4 = 2 * (2 : ℤ) ^ (N - 1 - m) := by
      rw [show N - 1 - m = (N - 2 - m) + 1 by omega, pow_succ]; ring
    rw [show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega, mul_comm 4, mul_assoc, hpow]
    ring
  have hR2 : 4 * R (N - 2) = ∑ m ∈ Finset.Icc 1 (N - 3), tTerm m (N - 2) * (2 : ℤ) ^ (N - 1 - m) := by
    rw [R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hpow : (2 : ℤ) ^ (N - 2 - 1 - m) * 4 = (2 : ℤ) ^ (N - 1 - m) := by
      rw [show N - 1 - m = (N - 2 - 1 - m) + 2 by omega, pow_add]; norm_num
    rw [show ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 by omega, mul_comm 4, mul_assoc, hpow]
  have hR2_ext : 4 * R (N - 2) = ∑ m ∈ Finset.Icc 1 (N - 2), tTerm m (N - 2) * (2 : ℤ) ^ (N - 1 - m) := by
    rw [hR2]
    have hIcc : Finset.Icc 1 (N - 2) = insert (N - 2) (Finset.Icc 1 (N - 3)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega)]
    have hdiag : tTerm ((N - 2 : ℕ) : ℤ) ((N - 2 : ℕ) : ℤ) = 0 := tTerm_diag (N - 2) (by omega)
    rw [show ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 by omega] at hdiag ⊢
    rw [hdiag, zero_mul, zero_add]
  have hR_split : R N = (∑ m ∈ Finset.Icc 1 (N - 2), tTerm m N * (2 : ℤ) ^ (N - 1 - m)) +
      tTerm (N - 1) N := by
    rw [R, show N - 1 = (N - 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ N - 2 + 1)]
    simp only [tsub_self, pow_zero, mul_one]
    congr 2; omega
  rw [hR_split, hR1, hR2_ext]
  have hsum_tel : (∑ m ∈ Finset.Icc 1 (N - 2), tTerm m N * (2 : ℤ) ^ (N - 1 - m)) -
      (∑ m ∈ Finset.Icc 1 (N - 2), 2 * tTerm m (N - 1) * (2 : ℤ) ^ (N - 1 - m)) -
      (∑ m ∈ Finset.Icc 1 (N - 2), tTerm m (N - 2) * (2 : ℤ) ^ (N - 1 - m)) =
      (binomZ (2 * (N - 2)) N - binomZ (2 * (N - 2)) (N - 2)) * 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    let G (m : ℕ) : ℤ := (binomZ (2 * m) N - binomZ (2 * m) (N - 2)) * (2 : ℤ) ^ (N - 1 - m)
    have hterm : ∀ m ∈ Finset.Icc 1 (N - 2),
        tTerm m N * (2 : ℤ) ^ (N - 1 - m) -
          2 * tTerm m (N - 1) * (2 : ℤ) ^ (N - 1 - m) -
          tTerm m (N - 2) * (2 : ℤ) ^ (N - 1 - m) = G m - G (m - 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hrec := tTerm_rec_eq m N hm.1 hN
      have hpow : (2 : ℤ) ^ (N - 1 - (m - 1)) = 2 * (2 : ℤ) ^ (N - 1 - m) := by
        rw [show N - 1 - (m - 1) = (N - 1 - m) + 1 by omega, pow_succ]
        ring
      dsimp only [G]
      rw [hpow, show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega]
      calc tTerm m N * (2 : ℤ) ^ (N - 1 - m) - 2 * tTerm m (N - 1) * (2 : ℤ) ^ (N - 1 - m) -
            tTerm m (N - 2) * (2 : ℤ) ^ (N - 1 - m)
          = (tTerm m N - 2 * tTerm m (N - 1) - tTerm m (N - 2)) * (2 : ℤ) ^ (N - 1 - m) := by ring
        _ = ((binomZ (2 * m) N - binomZ (2 * m) (N - 2)) -
              2 * (binomZ (2 * ((m : ℤ) - 1)) N - binomZ (2 * ((m : ℤ) - 1)) (N - 2))) *
              (2 : ℤ) ^ (N - 1 - m) := by
            rw [← hrec]
        _ = (binomZ (2 * m) N - binomZ (2 * m) (N - 2)) * (2 : ℤ) ^ (N - 1 - m) -
              (binomZ (2 * ((m : ℤ) - 1)) N - binomZ (2 * ((m : ℤ) - 1)) (N - 2)) *
                (2 * (2 : ℤ) ^ (N - 1 - m)) := by
            ring
    have htel_sum : ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 k, (G m - G (m - 1)) = G k - G 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_Icc_succ_top (by omega), ihk]
        simp only [Nat.add_sub_cancel]
        ring
    rw [Finset.sum_congr rfl hterm, htel_sum]
    have hG0 : G 0 = 0 := by
      simp [G, binomZ, Nat.choose_eq_zero_of_lt (by omega : 0 < N),
        Nat.choose_eq_zero_of_lt (by omega : 0 < ((N : ℤ) - 2).toNat)]
    rw [hG0, sub_zero]
    dsimp only [G]
    rw [show N - 1 - (N - 2) = 1 by omega, pow_one,
      show ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 by omega]
  have ht_last : tTerm (N - 1) N = (OMA.S_oeis_a188474.catalan (N - 1) : ℤ) := by
    rw [catalan_diff_eq N hN]
    simp only [tTerm, binomZ]
    rw [if_neg (by omega), if_neg (by omega)]
    push_cast [show 1 ≤ N by omega]
    have h1 : (2 * ((N : ℤ) - 1) - 1).toNat = 2 * N - 3 := by omega
    have h2 : ((N : ℤ) - 1).toNat = N - 1 := by omega
    have h3 : (2 * ((N : ℤ) - 1)).toNat = 2 * N - 2 := by omega
    have h4 : (N : ℤ).toNat = N := rfl
    rw [h1, h2, h3, h4]
    have hch : 2 * Nat.choose (2 * N - 3) (N - 1) = Nat.choose (2 * N - 2) (N - 1) := by
      rw [show 2 * N - 2 = (2 * N - 3) + 1 by omega, show N - 1 = (N - 2) + 1 by omega,
        Nat.choose_succ_succ (2 * N - 3) (N - 2)]
      have hsymm : Nat.choose (2 * N - 3) (N - 2) = Nat.choose (2 * N - 3) (N - 1) := by
        rw [← Nat.choose_symm (by omega : N - 1 ≤ 2 * N - 3)]
        congr 1; omega
      rw [hsymm, show (N - 2).succ = N - 1 by omega, show N - 2 + 1 = N - 1 by omega]
      omega
    omega
  have hG_last : (binomZ (2 * (N - 2)) N - binomZ (2 * (N - 2)) (N - 2)) * 2 =
      -2 * (OMA.S_oeis_a188474.catalan (N - 1) : ℤ) := by
    rw [catalan_diff_two_eq N hN]
    simp only [binomZ]
    rw [if_neg (by omega), if_neg (by omega)]
    push_cast [show 2 ≤ N by omega]
    have h1 : (2 * ((N : ℤ) - 2)).toNat = 2 * N - 4 := by omega
    have h2 : (N : ℤ).toNat = N := rfl
    have h3 : ((N : ℤ) - 2).toNat = N - 2 := by omega
    rw [h1, h2, h3]
    ring
  linarith

private lemma R_eq_A137398 (N : ℕ) (hN : 2 ≤ N) : R N = (A137398 N : ℤ) := by
  let F : PowerSeries ℤ := mk fun k => if k < 2 then 0 else R k
  let A : PowerSeries ℤ := mk fun k => (A137398 k : ℤ)
  have hF : (1 - 4 * X - 4 * X ^ 2) * F = X + 2 * X ^ 2 - X * catPS := by
    ext k
    rcases k with _ | _ | _ | k
    · simp [F, sub_mul]
    · change coeff 1 ((1 - 4 * X - 4 * X ^ 2) * F) = coeff 1 (X + 2 * X ^ 2 - X * catPS)
      rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, map_sub, map_add]
      have h41 : coeff 1 (4 * X * F) = 0 := by
        rw [mul_assoc, show (4 : PowerSeries ℤ) * (X * F) = (4 : ℤ) • (X * F) by simp, map_zsmul,
          ← pow_one X, coeff_X_pow_mul' F 1 1, if_pos le_rfl, Nat.sub_self, coeff_mk]
        simp
      have h42 : coeff 1 (4 * X ^ 2 * F) = 0 := by
        rw [mul_assoc, show (4 : PowerSeries ℤ) * (X ^ 2 * F) = (4 : ℤ) • (X ^ 2 * F) by simp, map_zsmul,
          coeff_X_pow_mul' F 2 1, if_neg (by omega)]
        simp
      have hXC : coeff 1 (X * catPS) = 1 := by
        rw [← pow_one X, coeff_X_pow_mul' catPS 1 1, if_pos le_rfl, Nat.sub_self]
        dsimp only [catPS]; rw [coeff_mk]
        simp [OMA.S_oeis_a188474.catalan]
      have hX2 : coeff 1 (2 * X ^ 2 : PowerSeries ℤ) = 0 := by
        rw [show (2 : PowerSeries ℤ) * X ^ 2 = (2 : ℤ) • X ^ 2 by simp, map_zsmul, coeff_X_pow]; simp
      rw [h41, h42, hXC, hX2, coeff_mk]
      simp [coeff_X]
    · have hX2 : coeff 2 (X ^ 2 * F) = 0 := by
        rw [coeff_X_pow_mul' F 2 2, if_pos le_rfl, Nat.sub_self, coeff_mk]; simp
      have hX1 : coeff 2 (X * F) = 0 := by
        rw [← pow_one X, coeff_X_pow_mul' F 1 2, if_pos (by omega), coeff_mk]; simp
      have hXC : coeff 2 (X * catPS) = 1 := by
        rw [← pow_one X, coeff_X_pow_mul' catPS 1 2, if_pos (by omega),
          show 2 - 1 = 1 by rfl]
        dsimp only [catPS]; rw [coeff_mk]
        simp [OMA.S_oeis_a188474.catalan]
      change coeff 2 ((1 - 4 * X - 4 * X ^ 2) * F) = coeff 2 (X + 2 * X ^ 2 - X * catPS)
      rw [sub_mul, sub_mul, one_mul, map_sub, map_sub]
      rw [map_sub (coeff 2) (X + 2 * X ^ 2), map_add (coeff 2) X (2 * X ^ 2)]
      have h41 : coeff 2 (4 * X * F) = 4 * coeff 2 (X * F) := by
        rw [mul_assoc, show (4 : PowerSeries ℤ) * (X * F) = (4 : ℤ) • (X * F) by simp, map_zsmul]; rfl
      have h42 : coeff 2 (4 * X ^ 2 * F) = 4 * coeff 2 (X ^ 2 * F) := by
        rw [mul_assoc, show (4 : PowerSeries ℤ) * (X ^ 2 * F) = (4 : ℤ) • (X ^ 2 * F) by simp, map_zsmul]; rfl
      have h2X2 : coeff 2 (2 * X ^ 2 : PowerSeries ℤ) = 2 := by
        rw [show (2 : PowerSeries ℤ) * X ^ 2 = (2 : ℤ) • X ^ 2 by simp, map_zsmul, coeff_X_pow]; simp
      rw [h41, h42, hX1, hX2, hXC, h2X2, coeff_mk]
      simp [R_two, coeff_X]
    · change coeff (k + 3) ((1 - 4 * X - 4 * X ^ 2) * F) = coeff (k + 3) (X + 2 * X ^ 2 - X * catPS)
      rw [sub_mul, sub_mul, one_mul, map_sub, map_sub]
      rw [map_sub (coeff (k + 3)) (X + 2 * X ^ 2), map_add (coeff (k + 3)) X (2 * X ^ 2)]
      have h41 : coeff (k + 3) (4 * X * F) = 4 * coeff (k + 2) F := by
        rw [mul_assoc, show (4 : PowerSeries ℤ) * (X * F) = (4 : ℤ) • (X * F) by simp, map_zsmul,
          ← pow_one X, coeff_X_pow_mul' F 1 (k + 3), if_pos (by omega)]
        rfl
      have h42 : coeff (k + 3) (4 * X ^ 2 * F) = 4 * coeff (k + 1) F := by
        rw [mul_assoc, show (4 : PowerSeries ℤ) * (X ^ 2 * F) = (4 : ℤ) • (X ^ 2 * F) by simp, map_zsmul,
          coeff_X_pow_mul' F 2 (k + 3), if_pos (by omega)]
        rfl
      have hXC : coeff (k + 3) (X * catPS) = (OMA.S_oeis_a188474.catalan (k + 2) : ℤ) := by
        rw [← pow_one X, coeff_X_pow_mul' catPS 1 (k + 3), if_pos (by omega),
          show k + 3 - 1 = k + 2 by omega]
        dsimp only [catPS]; rw [coeff_mk]
      have hX1 : coeff (k + 3) (X : PowerSeries ℤ) = 0 := by simp [coeff_X]
      have hX2 : coeff (k + 3) (2 * X ^ 2 : PowerSeries ℤ) = 0 := by
        rw [show (2 : PowerSeries ℤ) * X ^ 2 = (2 : ℤ) • X ^ 2 by simp, map_zsmul, coeff_X_pow]
        simp
      rw [h41, h42, hXC, hX1, hX2, coeff_mk, coeff_mk, coeff_mk]
      rw [if_neg (by omega), if_neg (by omega)]
      rcases k with _ | k
      · norm_num [R_two, R_three, OMA.S_oeis_a188474.catalan, Nat.choose]
      · rw [if_neg (by omega)]
        simpa using R_rec (k + 4) (by omega)
  have hA : (1 - X - 2 * X ^ 2 - X * catPS) * A = X ^ 2 := by
    ext k
    rcases k with _ | _ | _ | k
    · simp [A, A137398, sub_mul]
    · change coeff 1 ((1 - X - 2 * X ^ 2 - X * catPS) * A) = coeff 1 (X ^ 2 : PowerSeries ℤ)
      rw [sub_mul, sub_mul, sub_mul, one_mul, map_sub, map_sub, map_sub]
      have h1 : coeff 1 (X * A) = 0 := by
        rw [← pow_one X, coeff_X_pow_mul' A 1 1, if_pos le_rfl, Nat.sub_self, coeff_mk]; simp [A137398]
      have h2 : coeff 1 (2 * X ^ 2 * A) = 0 := by
        rw [mul_assoc, show (2 : PowerSeries ℤ) * (X ^ 2 * A) = (2 : ℤ) • (X ^ 2 * A) by simp,
          map_zsmul, coeff_X_pow_mul' A 2 1, if_neg (by omega)]
        simp
      have h3 : coeff 1 (X * catPS * A) = 0 := by
        rw [mul_assoc, ← pow_one X, coeff_X_pow_mul' (catPS * A) 1 1, if_pos le_rfl,
          Nat.sub_self, coeff_mul]
        simp [A, A137398]
      have hX2 : coeff 1 (X ^ 2 : PowerSeries ℤ) = 0 := by simp [coeff_X_pow]
      rw [h1, h2, h3, hX2, coeff_mk]
      simp [A137398]
    · change coeff 2 ((1 - X - 2 * X ^ 2 - X * catPS) * A) = coeff 2 (X ^ 2 : PowerSeries ℤ)
      rw [sub_mul, sub_mul, sub_mul, one_mul, map_sub, map_sub, map_sub]
      have h1 : coeff 2 (X * A) = 0 := by
        rw [← pow_one X, coeff_X_pow_mul' A 1 2, if_pos (by omega), coeff_mk]; simp [A137398]
      have h2 : coeff 2 (2 * X ^ 2 * A) = 0 := by
        rw [mul_assoc, show (2 : PowerSeries ℤ) * (X ^ 2 * A) = (2 : ℤ) • (X ^ 2 * A) by simp,
          map_zsmul, coeff_X_pow_mul' A 2 2, if_pos le_rfl, Nat.sub_self, coeff_mk]
        simp [A137398]
      have h3 : coeff 2 (X * catPS * A) = 0 := by
        rw [mul_assoc, ← pow_one X, coeff_X_pow_mul' (catPS * A) 1 2, if_pos (by omega),
          coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i catPS * coeff j A)]
        simp [Finset.sum_range_succ, A, A137398]
      have hX2 : coeff 2 (X ^ 2 : PowerSeries ℤ) = 1 := by simp [coeff_X_pow]
      rw [h1, h2, h3, hX2, coeff_mk]
      simp [A137398]
    · rcases k with _ | k
      · change coeff 3 ((1 - X - 2 * X ^ 2 - X * catPS) * A) = coeff 3 (X ^ 2 : PowerSeries ℤ)
        rw [sub_mul, sub_mul, sub_mul, one_mul, map_sub, map_sub, map_sub]
        have h1 : coeff 3 (X * A) = 1 := by
          rw [← pow_one X, coeff_X_pow_mul' A 1 3, if_pos (by omega), coeff_mk]; simp [A137398]
        have h2 : coeff 3 (2 * X ^ 2 * A) = 0 := by
          rw [mul_assoc, show (2 : PowerSeries ℤ) * (X ^ 2 * A) = (2 : ℤ) • (X ^ 2 * A) by simp,
            map_zsmul, coeff_X_pow_mul' A 2 3, if_pos (by omega), coeff_mk]
          simp [A137398]
        have h3 : coeff 3 (X * catPS * A) = 1 := by
          rw [mul_assoc, ← pow_one X, coeff_X_pow_mul' (catPS * A) 1 3, if_pos (by omega),
            coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i catPS * coeff j A)]
          simp [Finset.sum_range_succ, catPS, A, A137398, OMA.S_oeis_a188474.catalan]
        have hX2 : coeff 3 (X ^ 2 : PowerSeries ℤ) = 0 := by simp [coeff_X_pow]
        rw [h1, h2, h3, hX2, coeff_mk]
        simp [A137398]
      · change coeff (k + 4) ((1 - X - 2 * X ^ 2 - X * catPS) * A) = coeff (k + 4) (X ^ 2 : PowerSeries ℤ)
        have hX2 : coeff (k + 4) (X ^ 2 : PowerSeries ℤ) = 0 := by simp [coeff_X_pow]
        rw [sub_mul, sub_mul, sub_mul, one_mul, map_sub, map_sub, map_sub, hX2, coeff_mk]
        have h1 : coeff (k + 4) (X * A) = (A137398 (k + 3) : ℤ) := by
          rw [← pow_one X, coeff_X_pow_mul' A 1 (k + 4), if_pos (by omega),
            show k + 4 - 1 = k + 3 by omega, coeff_mk]
        have h2 : coeff (k + 4) (2 * X ^ 2 * A) = 2 * (A137398 (k + 2) : ℤ) := by
          rw [mul_assoc, show (2 : PowerSeries ℤ) * (X ^ 2 * A) = (2 : ℤ) • (X ^ 2 * A) by simp,
            map_zsmul, coeff_X_pow_mul' A 2 (k + 4), if_pos (by omega),
            show k + 4 - 2 = k + 2 by omega, coeff_mk]; rfl
        have h3 : coeff (k + 4) (X * catPS * A) =
            (A137398 (k + 3) : ℤ) +
              ∑ j ∈ Finset.Icc 1 (k + 1), (OMA.S_oeis_a188474.catalan j : ℤ) * (A137398 (k + 3 - j) : ℤ) := by
          rw [mul_assoc, ← pow_one X, coeff_X_pow_mul' (catPS * A) 1 (k + 4), if_pos (by omega),
            show k + 4 - 1 = k + 3 by omega, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i catPS * coeff j A)]
          have hrange : Finset.range (k + 4) = insert 0 (Finset.Icc 1 (k + 3)) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hrange, Finset.sum_insert (by simp)]
          have h0 : coeff 0 catPS * coeff (k + 3 - 0) A = (A137398 (k + 3) : ℤ) := by
            simp [catPS, OMA.S_oeis_a188474.catalan, A]
          rw [h0]
          congr 1
          have hsplit : Finset.Icc 1 (k + 3) = Finset.Icc 1 (k + 1) ∪ Finset.Ioc (k + 1) (k + 3) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 => by
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)]
          have htail : ∑ j ∈ Finset.Ioc (k + 1) (k + 3), coeff j catPS * coeff (k + 3 - j) A = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [Finset.mem_Ioc] at hj
            have hA0 : coeff (k + 3 - j) A = 0 := by
              rw [coeff_mk]
              rcases eq_or_lt_of_le (by omega : k + 3 - j ≤ 1) with h | h
              · rw [h]; simp [A137398]
              · have : k + 3 - j = 0 := by omega
                rw [this]; simp [A137398]
            rw [hA0, mul_zero]
          rw [htail, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [catPS, A]
        rw [h1, h2, h3]
        have hrec : A137398 (k + 4) = 2 * A137398 (k + 3) + 2 * A137398 (k + 2) +
            ∑ j ∈ Finset.Icc 1 (k + 1), OMA.S_oeis_a188474.catalan j * A137398 (k + 3 - j) := by
          rw [A137398]
        push_cast [hrec]
        ring
  have hprod : (1 - 4 * X - 4 * X ^ 2) * X ^ 2 =
      (1 - X - 2 * X ^ 2 - X * catPS) * (X + 2 * X ^ 2 - X * catPS) := by
    have hsq : X ^ 2 * catPS ^ 2 = X * catPS - X := by
      calc X ^ 2 * catPS ^ 2 = X * (X * catPS ^ 2) := by ring
        _ = X * (catPS - 1) := by rw [X_mul_catPS_sq]
        _ = X * catPS - X := by ring
    calc (1 - 4 * X - 4 * X ^ 2) * X ^ 2
        = X ^ 2 - 4 * X ^ 3 - 4 * X ^ 4 := by ring
      _ = (1 - X - 2 * X ^ 2) * (X + 2 * X ^ 2) - X * catPS + (X * catPS - X) := by ring
      _ = (1 - X - 2 * X ^ 2) * (X + 2 * X ^ 2) - X * catPS * ((1 - X - 2 * X ^ 2) + (X + 2 * X ^ 2)) +
            X ^ 2 * catPS ^ 2 := by rw [hsq]; ring
      _ = (1 - X - 2 * X ^ 2 - X * catPS) * (X + 2 * X ^ 2 - X * catPS) := by ring
  have h1_ne : 1 - X - 2 * X ^ 2 - X * catPS ≠ 0 := by
    intro h
    have h0 := congr_arg (coeff 0) h
    simp at h0
  have h2_ne : (1 - 4 * X - 4 * X ^ 2 : PowerSeries ℤ) ≠ 0 := by
    intro h
    have h0 := congr_arg (coeff 0) h
    simp at h0
  have hA_eq : (1 - 4 * X - 4 * X ^ 2) * A = X + 2 * X ^ 2 - X * catPS := by
    apply mul_left_cancel₀ h1_ne
    calc (1 - X - 2 * X ^ 2 - X * catPS) * ((1 - 4 * X - 4 * X ^ 2) * A)
        = (1 - 4 * X - 4 * X ^ 2) * ((1 - X - 2 * X ^ 2 - X * catPS) * A) := by ring
      _ = (1 - 4 * X - 4 * X ^ 2) * X ^ 2 := by rw [hA]
      _ = (1 - X - 2 * X ^ 2 - X * catPS) * (X + 2 * X ^ 2 - X * catPS) := hprod
  have hFA : F = A := by
    apply mul_left_cancel₀ h2_ne
    rw [hF, hA_eq]
  have hN_coeff := congr_arg (coeff N) hFA
  simp only [F, A, coeff_mk, if_neg (by omega : ¬ N < 2)] at hN_coeff
  exact hN_coeff

private lemma rowSum_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), T n k = (R (n + 2) : ℚ) := by
  have hswap : ∑ k ∈ Finset.range (n + 1), T n k =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) * (2 : ℚ) ^ (j - 1) *
          ∑ k ∈ Finset.range (n + 2 - j),
            ((Nat.choose (n + 2 - j) (n - k + 1) : ℕ) : ℚ) *
            ((Nat.choose (n + 2 - j) (k + 1) : ℕ) : ℚ) := by
    simp only [T]
    have hpad : ∀ k ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.Icc 1 (n - k + 1),
          ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) *
            ((Nat.choose (n + 2 - j) (n - k + 1) : ℕ) : ℚ) *
            ((Nat.choose (n + 2 - j) (k + 1) : ℕ) : ℚ) * (2 : ℚ) ^ (j - 1)) =
        ∑ j ∈ Finset.Icc 1 (n + 1),
          if k < n + 2 - j then
            ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) *
              ((Nat.choose (n + 2 - j) (n - k + 1) : ℕ) : ℚ) *
              ((Nat.choose (n + 2 - j) (k + 1) : ℕ) : ℚ) * (2 : ℚ) ^ (j - 1)
          else 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun j _ => rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (n + 1)).filter (fun k => k < n + 2 - j) = Finset.range (n + 2 - j) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hswap]
  have hvand : ∀ j ∈ Finset.Icc 1 (n + 1),
      ∑ k ∈ Finset.range (n + 2 - j),
        ((Nat.choose (n + 2 - j) (n - k + 1) : ℕ) : ℚ) *
        ((Nat.choose (n + 2 - j) (k + 1) : ℕ) : ℚ) =
      ((Nat.choose (2 * (n + 2 - j)) (n + 2) : ℕ) : ℚ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set m := n + 2 - j
    have hm_le : m ≤ n + 1 := by omega
    have hnat : ∑ k ∈ Finset.range m, Nat.choose m (n - k + 1) * Nat.choose m (k + 1) =
        Nat.choose (2 * m) (n + 2) := by
      have hv := Nat.add_choose_eq m m (n + 2)
      rw [show m + m = 2 * m by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i l => Nat.choose m i * Nat.choose m l)] at hv
      rw [hv]
      have h0 : Nat.choose m 0 * Nat.choose m (n + 2 - 0) = 0 := by
        rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega : m < n + 2), mul_zero]
      rw [Finset.sum_range_succ', h0, add_zero]
      have hsplit : Finset.range (n + 2) = Finset.range m ∪ Finset.Ico m (n + 2) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have htail : ∑ k ∈ Finset.Ico m (n + 2), Nat.choose m (k + 1) * Nat.choose m (n + 2 - (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [Nat.choose_eq_zero_of_lt (by omega : m < k + 1), zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [mul_comm, show n + 2 - (k + 1) = n - k + 1 by omega]
    exact_mod_cast hnat
  have hterm : ∀ j ∈ Finset.Icc 1 (n + 1),
      ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) * (2 : ℚ) ^ (j - 1) *
        ((Nat.choose (2 * (n + 2 - j)) (n + 2) : ℕ) : ℚ) =
      (tTerm (n + 2 - j : ℕ) (n + 2) : ℚ) * (2 : ℚ) ^ (n + 2 - 1 - (n + 2 - j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set m := n + 2 - j
    have hm1 : 1 ≤ m := by omega
    have hj_eq : j = n + 2 - m := by omega
    have hpow : j - 1 = n + 2 - 1 - m := by omega
    rw [hpow]
    have hmul : (n + 2) * Nat.choose (2 * m) (n + 2) = 2 * m * Nat.choose (2 * m - 1) (n + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * m - 1) (n + 1)
      rw [show 2 * m - 1 + 1 = 2 * m by omega, show n + 1 + 1 = n + 2 by omega] at h1
      linarith
    have hm_ne : (m : ℚ) ≠ 0 := by positivity
    have hdiv : ((j : ℚ) / (m : ℚ)) * (Nat.choose (2 * m) (n + 2) : ℚ) =
        (tTerm m (n + 2) : ℚ) := by
      simp only [tTerm, binomZ]
      rw [if_neg (by omega), if_neg (by omega)]
      have h1 : (2 * (m : ℤ) - 1).toNat = 2 * m - 1 := by omega
      have h2 : (((n + 2 : ℕ) : ℤ) - 1).toNat = n + 1 := by omega
      have h3 : (2 * (m : ℤ)).toNat = 2 * m := by omega
      have h4 : ((n + 2 : ℕ) : ℤ).toNat = n + 2 := rfl
      push_cast
      rw [h1, h3]
      rw [show ((n : ℤ) + 2 - 1).toNat = n + 1 by omega, show ((n : ℤ) + 2).toNat = n + 2 by omega]
      have hmul_q : ((n + 2 : ℕ) : ℚ) * (Nat.choose (2 * m) (n + 2) : ℚ) =
          2 * (m : ℚ) * (Nat.choose (2 * m - 1) (n + 1) : ℚ) := by exact_mod_cast hmul
      have hj_q : (j : ℚ) = (n + 2 : ℚ) - (m : ℚ) := by
        rw [hj_eq]; push_cast [show m ≤ n + 2 by omega]; ring
      field_simp [hm_ne]
      push_cast at hmul_q ⊢
      rw [hj_q]
      linarith
    calc ((j : ℚ) / (m : ℚ)) * (2 : ℚ) ^ (n + 2 - 1 - m) * (Nat.choose (2 * m) (n + 2) : ℚ)
        = ((j : ℚ) / (m : ℚ)) * (Nat.choose (2 * m) (n + 2) : ℚ) * (2 : ℚ) ^ (n + 2 - 1 - m) := by ring
      _ = (tTerm m (n + 2) : ℚ) * (2 : ℚ) ^ (n + 2 - 1 - m) := by rw [hdiv]
  have hsum_q : (∑ j ∈ Finset.Icc 1 (n + 1),
      ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) * (2 : ℚ) ^ (j - 1) *
        ∑ k ∈ Finset.range (n + 2 - j),
          ((Nat.choose (n + 2 - j) (n - k + 1) : ℕ) : ℚ) *
          ((Nat.choose (n + 2 - j) (k + 1) : ℕ) : ℚ)) =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        (tTerm (n + 2 - j : ℕ) (n + 2) : ℚ) * (2 : ℚ) ^ (n + 2 - 1 - (n + 2 - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hvand j hj, hterm j hj]
  rw [hsum_q, R, show n + 2 - 1 = n + 1 by omega]
  push_cast
  refine Finset.sum_bij (fun j _ => n + 2 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨n + 2 - m, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro j _; rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a188474.main := by
  intro n
  rw [rowSum_eq n, R_eq_A137398 (n + 2) (by omega)]
  norm_cast
