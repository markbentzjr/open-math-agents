import FormalConjectures.Wikipedia.RefactorableNumber

/-!
Kennedy–Cooper Theorem (1990): refactorable integers have natural density `0`.
For any finite set `S` of primes and `k : ℕ`, every refactorable `n < N` either is divisible by `2^k`
or has fewer than `k` primes `q ∈ S` dividing `n` exactly once; bounding the latter via the multiplicative
weight `w S n = ∏_{q ∈ S} (1/2)^{1_{q ∥ n}}` over a CRT period `∏ q^2` and using `∑_p 1/p = ∞` gives density `0`.
-/

namespace OMARefacZero

open Finset Filter

private def Ex (q n : ℕ) : Prop := q ∣ n ∧ ¬ q ^ 2 ∣ n

private instance (q n : ℕ) : Decidable (Ex q n) := inferInstanceAs (Decidable (_ ∧ _))

private noncomputable def f (q n : ℕ) : ℝ := if Ex q n then 1 / 2 else 1

private noncomputable def w (S : Finset ℕ) (n : ℕ) : ℝ := ∏ q ∈ S, f q n

private def X (S : Finset ℕ) (n : ℕ) : ℕ := #(S.filter fun q => Ex q n)

private def Q (S : Finset ℕ) : ℕ := ∏ q ∈ S, q ^ 2

private lemma f_mod (q n : ℕ) : f q n = f q (n % q ^ 2) :=
  if_congr (by simp only [Ex, Nat.dvd_mod_iff (dvd_pow_self q two_ne_zero), Nat.dvd_mod_iff dvd_rfl]) rfl rfl

private lemma crt_sum {a b : ℕ} (co : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) (F G : ℕ → ℝ)
    (hF : ∀ n, F n = F (n % a)) (hG : ∀ n, G n = G (n % b)) :
    ∑ n ∈ range (a * b), F n * G n = (∑ n ∈ range a, F n) * (∑ n ∈ range b, G n) := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun n => (n % a, n % b)) (fun p => (Nat.chineseRemainder co p.1 p.2 : ℕ))
    (fun n _ => mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero ha)),
      mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero hb))⟩)
    (fun p _ => mem_range.2 (Nat.chineseRemainder_lt_mul co _ _ ha hb))
    (fun n hn => by
      have h := Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq n a).symm (Nat.mod_modEq n b).symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hn),
        Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul co _ _ ha hb)] at h
      exact h.symm)
    (fun p hp => by
      obtain ⟨ha', hb'⟩ := mem_product.1 hp
      exact Prod.ext
        ((show _ = _ from (Nat.chineseRemainder co p.1 p.2).2.1).trans (Nat.mod_eq_of_lt (mem_range.1 ha')))
        ((show _ = _ from (Nat.chineseRemainder co p.1 p.2).2.2).trans (Nat.mod_eq_of_lt (mem_range.1 hb'))))
    (fun n _ => by rw [← hF, ← hG])

private lemma period_sum (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ n ∈ range (Q S), w S n = ∏ q ∈ S, ∑ r ∈ range (q ^ 2), f q r := by
  induction S using Finset.induction_on with
  | empty => simp [Q, w]
  | insert q s hqs ih =>
    have hq := hS q (mem_insert_self q s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have co : (q ^ 2).Coprime (Q s) := Nat.Coprime.prod_right fun p hp =>
      ((Nat.coprime_primes hq (hs p hp)).2 fun h => hqs (h ▸ hp)).pow _ _
    rw [prod_insert hqs, ← ih hs, show Q (insert q s) = q ^ 2 * Q s from prod_insert hqs]
    simp_rw [w, prod_insert hqs]
    exact crt_sum co (pow_ne_zero 2 hq.ne_zero)
      (prod_pos fun p hp => pow_pos (hs p hp).pos 2).ne' _ _ (f_mod q) fun n =>
      prod_congr rfl fun p hp => by
        rw [f_mod p n, f_mod p (n % Q s)]; dsimp only [Q]
        rw [Nat.mod_mod_of_dvd n (dvd_prod_of_mem (· ^ 2) hp)]

private lemma local_sum {q : ℕ} (hq : q.Prime) :
    ∑ r ∈ range (q ^ 2), f q r ≤ (q : ℝ) ^ 2 * (1 - 1 / (4 * q)) := by
  have hsub : (Ico 1 q).image (q * ·) ⊆ (range (q ^ 2)).filter fun r => Ex q r := fun r hr => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
    obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
    refine mem_filter.2 ⟨mem_range.2 (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hj2 hq.pos),
      dvd_mul_right q j, fun h => ?_⟩
    rw [pow_two] at h; have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_left hq.pos h); omega
  have hc : ((q : ℝ) - 1) ≤ (#((range (q ^ 2)).filter fun r => Ex q r) : ℝ) := by
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ fun _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h, Nat.card_Ico] at h1
    rw [← Nat.cast_one, ← Nat.cast_sub hq.one_le]; exact_mod_cast h1
  have hs : (#((range (q ^ 2)).filter fun r => Ex q r) : ℝ) +
      (#((range (q ^ 2)).filter fun r => ¬ Ex q r) : ℝ) = (q : ℝ) ^ 2 := by
    exact_mod_cast (card_filter_add_card_filter_not (s := range (q ^ 2)) (Ex q)).trans (card_range _)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  simp only [f, sum_ite, sum_const, nsmul_eq_mul, mul_one]
  rw [show (q : ℝ) ^ 2 * (1 - 1 / (4 * q)) = (q : ℝ) ^ 2 - q / 4 by field_simp]
  nlinarith

private lemma count_bound (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (k N : ℕ) :
    (#((range N).filter Nat.IsRefactorable) : ℝ) ≤
      N / 2 ^ k + 1 + 2 ^ k * ((N + Q S) * ∏ q ∈ S, (1 - 1 / (4 * (q : ℝ)))) := by
  classical
  have hsub : (range N).filter Nat.IsRefactorable ⊆
      (range N).filter (2 ^ k ∣ ·) ∪ (range N).filter (X S · < k) := fun n hn => by
    simp only [mem_filter, mem_range, mem_union] at hn ⊢
    by_cases hX : X S n < k
    · exact Or.inr ⟨hn.1, hX⟩
    · refine Or.inl ⟨hn.1, (pow_dvd_pow 2 (by omega : k ≤ X S n)).trans (dvd_trans ?_ hn.2.2)⟩
      have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2.1
      rw [Nat.card_divisors hn0]
      have h2 : ∏ q ∈ S.filter (fun q => Ex q n), (n.factorization q + 1) = 2 ^ X S n := by
        rw [X, ← prod_const]
        refine prod_congr rfl fun q hq => ?_
        obtain ⟨hqS, h1, h2⟩ := mem_filter.1 hq
        have hp := hS q hqS
        have := (hp.pow_dvd_iff_le_factorization hn0).1 (show q ^ 1 ∣ n by simpa using h1)
        have : ¬ 2 ≤ n.factorization q := fun h => h2 ((hp.pow_dvd_iff_le_factorization hn0).2 h)
        omega
      rw [← h2]
      exact prod_dvd_prod_of_subset _ _ _ fun q hq =>
        Nat.mem_primeFactors.2 ⟨hS q (mem_filter.1 hq).1, (mem_filter.1 hq).2.1, hn0⟩
  have hA : (#((range N).filter (2 ^ k ∣ ·)) : ℝ) ≤ N / 2 ^ k + 1 := by
    have hcard : #((range N).filter (2 ^ k ∣ ·)) ≤ N / 2 ^ k + 1 := by
      rw [← card_range (N / 2 ^ k + 1)]
      refine card_le_card_of_injOn (· / 2 ^ k)
        (fun n hn => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (mem_filter.1 hn).1).le)))
        (fun a ha b hb e => by
          dsimp only at e
          rw [← Nat.mul_div_cancel' (mem_filter.1 ha).2, ← Nat.mul_div_cancel' (mem_filter.1 hb).2, e])
    have hdiv : ((N / 2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) / 2 ^ k := by exact_mod_cast (Nat.cast_div_le (α := ℝ))
    have : (#((range N).filter (2 ^ k ∣ ·)) : ℝ) ≤ ((N / 2 ^ k : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  have hfn : ∀ q n, 0 ≤ f q n := fun q n => by unfold f; split_ifs <;> norm_num
  have hB : (#((range N).filter (X S · < k)) : ℝ) ≤ 2 ^ k * ∑ n ∈ range N, w S n := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum]
    refine sum_le_sum fun n _ => ?_
    split_ifs with h
    · rw [w, show ∏ q ∈ S, f q n = (1 / 2 : ℝ) ^ X S n by
        simp only [f, X, prod_ite, prod_const, one_pow, mul_one], Nat.cast_one]
      calc (1 : ℝ) = 2 ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
        _ ≤ 2 ^ k * (1 / 2) ^ X S n := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le) (by positivity)
    · exact mul_nonneg (by positivity) (prod_nonneg fun q _ => hfn q n)
  have hQpos : 0 < Q S := prod_pos fun q hq => pow_pos (hS q hq).pos 2
  have hC : ∑ n ∈ range N, w S n ≤ (N + Q S) * ∏ q ∈ S, (1 - 1 / (4 * (q : ℝ))) := by
    have hleN : N ≤ (N / Q S + 1) * Q S := by
      have := Nat.lt_div_mul_add (a := N) hQpos; rw [Nat.add_mul, one_mul]; omega
    have hupN : (((N / Q S + 1) * Q S : ℕ) : ℝ) ≤ N + Q S := by
      exact_mod_cast (show (N / Q S + 1) * Q S ≤ N + Q S by
        rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self N (Q S); omega)
    have hmul : ∀ M, ∑ n ∈ range (M * Q S), w S n = M * ∑ n ∈ range (Q S), w S n := fun M => by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Nat.succ_mul, sum_range_add, ih, sum_congr rfl fun x _ => show w S (M * Q S + x) = w S x from
          prod_congr rfl fun q hq => by
            rw [f_mod q (M * Q S + x), f_mod q x]
            have hqd : q ^ 2 ∣ Q S := dvd_prod_of_mem (· ^ 2) hq
            rw [← Nat.mod_mod_of_dvd (M * Q S + x) hqd, ← Nat.mod_mod_of_dvd x hqd,
              show M * Q S + x = x + Q S * M by ring, Nat.add_mul_mod_self_left]]
        push_cast; ring
    have h2 : ∏ q ∈ S, ∑ r ∈ range (q ^ 2), f q r ≤ Q S * ∏ q ∈ S, (1 - 1 / (4 * (q : ℝ))) := by
      rw [show (Q S : ℝ) = ∏ q ∈ S, (q : ℝ) ^ 2 by simp [Q], ← prod_mul_distrib]
      exact prod_le_prod (fun q _ => sum_nonneg fun r _ => hfn q r) fun q hq => local_sum (hS q hq)
    have hPnn : 0 ≤ ∏ q ∈ S, (1 - 1 / (4 * (q : ℝ))) := prod_nonneg fun q hq => by
      have : (2 : ℝ) ≤ q := by exact_mod_cast (hS q hq).two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    calc ∑ n ∈ range N, w S n
      _ ≤ ∑ n ∈ range ((N / Q S + 1) * Q S), w S n :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hleN) fun n _ _ => prod_nonneg fun q _ => hfn q n
      _ = ((N / Q S + 1 : ℕ) : ℝ) * ∏ q ∈ S, ∑ r ∈ range (q ^ 2), f q r := by rw [hmul, period_sum S hS]
      _ ≤ ((N / Q S + 1 : ℕ) : ℝ) * (Q S * ∏ q ∈ S, (1 - 1 / (4 * (q : ℝ)))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (((N / Q S + 1) * Q S : ℕ) : ℝ) * ∏ q ∈ S, (1 - 1 / (4 * (q : ℝ))) := by push_cast; ring
      _ ≤ (N + Q S) * ∏ q ∈ S, (1 - 1 / (4 * (q : ℝ))) := mul_le_mul_of_nonneg_right hupN hPnn
  have h3 : (#((range N).filter Nat.IsRefactorable) : ℝ) ≤
      #((range N).filter (2 ^ k ∣ ·)) + #((range N).filter (X S · < k)) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  nlinarith [show (0 : ℝ) ≤ 2 ^ k by positivity]

theorem main : type_of% @RefactorableNumber.refactorable_hasDensity_zero := by
  show Tendsto _ atTop _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  set L : ℝ := 4 * 2 ^ k / ε
  obtain ⟨u, hu⟩ : ∃ u : Finset ℕ, 4 * L < ∑ x ∈ u, Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) x := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le (fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h)
  set S := u.filter Nat.Prime
  have hS : ∀ q ∈ S, q.Prime := fun q hq => (mem_filter.1 hq).2
  rw [show ∑ x ∈ u, Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) x = ∑ q ∈ S, (1 : ℝ) / q by
    rw [sum_filter]; exact sum_congr rfl fun _ _ => by simp [Set.indicator_apply]] at hu
  set P := ∏ q ∈ S, (1 - 1 / (4 * (q : ℝ)))
  have hPnn : 0 ≤ P := prod_nonneg fun q hq => by
    have : (2 : ℝ) ≤ q := by exact_mod_cast (hS q hq).two_le
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hkP : 2 ^ k * P < ε / 4 := by
    have hP : P ≤ Real.exp (-L) := by
      have h1 : P ≤ Real.exp (-(∑ q ∈ S, 1 / (4 * (q : ℝ)))) := by
        rw [← sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod (fun q hq => ?_) fun q _ => by linarith [Real.add_one_le_exp (-(1 / (4 * (q : ℝ))))]
        have : (2 : ℝ) ≤ q := by exact_mod_cast (hS q hq).two_le
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hs4 : ∑ q ∈ S, 1 / (4 * (q : ℝ)) = 1 / 4 * ∑ q ∈ S, (1 : ℝ) / q := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      exact h1.trans (Real.exp_le_exp.2 (by linarith))
    have hexp : Real.exp (-L) < 1 / L := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.add_one_le_exp L])
    have : 2 ^ k * (1 / L) = ε / 4 := by dsimp [L]; field_simp
    nlinarith [show (0 : ℝ) < 2 ^ k by positivity]
  set C : ℝ := 1 + 2 ^ k * (Q S * P)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * C / ε)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNC : C < ε / 4 * N := by
    have : (4 * C / ε : ℝ) < N := hN0.trans (by exact_mod_cast (show N0 < N by omega))
    rw [div_lt_iff₀ hε] at this; linarith
  simp only [Set.partialDensity, Real.dist_eq, sub_zero,
    show ({n : ℕ | n.IsRefactorable} ∩ Set.univ ∩ Set.Iio N) = ↑((range N).filter Nat.IsRefactorable) by
      ext; simp [and_comm],
    show (Set.univ ∩ Set.Iio N : Set ℕ) = ↑(range N) by ext; simp,
    Set.ncard_coe_finset, card_range]
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  have hb := count_bound S hS k N
  have e3 : (N : ℝ) / 2 ^ k = N * (1 / 2) ^ k := by rw [one_div_pow, mul_one_div]
  nlinarith

end OMARefacZero

theorem OMA.solution : type_of% @RefactorableNumber.refactorable_hasDensity_zero := OMARefacZero.main
