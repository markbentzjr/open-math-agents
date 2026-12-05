import OMAStatements.S_mo_424483
import Mathlib

open Finset

lemma le_swap (n i q : ℕ) (hi : 0 < i) (hq : 0 < q) : q ≤ n / i ↔ i ≤ n / q := by
  rw [Nat.le_div_iff_mul_le hi, Nat.le_div_iff_mul_le hq, Nat.mul_comm]

lemma count_fiber (n q d : ℕ) (hq : 0 < q) :
    (((Icc 1 n).filter fun i => d ∣ i ∧ n / i = q).card : ℤ) =
      ((n / q / d : ℕ) : ℤ) - ((n / (q + 1) / d : ℕ) : ℤ) := by
  have hsub : (Ioc 0 (n / (q + 1))).filter (fun i => d ∣ i) ⊆
      (Ioc 0 (n / q)).filter (fun i => d ∣ i) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.div_le_div_left (by omega) hq))
  have he : (Icc 1 n).filter (fun i => d ∣ i ∧ n / i = q) =
      (Ioc 0 (n / q)).filter (fun i => d ∣ i) \
        (Ioc 0 (n / (q + 1))).filter (fun i => d ∣ i) := by
    ext i
    simp only [mem_sdiff, mem_filter, mem_Icc, mem_Ioc]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    have h1 := le_swap n i q hi hq
    have h2 := le_swap n i (q + 1) hi (by omega)
    have h3 : n / q ≤ n := Nat.div_le_self _ _
    by_cases hd : d ∣ i
    · simp only [hd, and_true, true_and]
      omega
    · simp [hd]
  have key := card_sdiff_add_card_eq_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at key
  rw [he]
  generalize n / q / d = a at key ⊢
  generalize n / (q + 1) / d = b at key ⊢
  omega

lemma mob (i q j : ℕ) (hq : 0 < q) (hqj : q ≤ j) :
    (if Nat.gcd i q = 1 then (1 : ℤ) else 0) =
      ∑ d ∈ Icc 1 j, if d ∣ i ∧ d ∣ q then ArithmeticFunction.moebius d else 0 := by
  have key := congrArg (fun F : ArithmeticFunction ℤ => F (Nat.gcd i q))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at key
  have he : (Icc 1 j).filter (fun d => d ∣ i ∧ d ∣ q) = (Nat.gcd i q).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, (Nat.gcd_pos_of_pos_right i hq).ne'⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.2 hq, (Nat.le_of_dvd hq h.2).trans hqj⟩, h⟩
  rw [← sum_filter, he, key]

lemma reindex (d j : ℕ) (hd : 0 < d) (F : ℕ → ℤ) :
    (∑ q ∈ Icc 1 j, if d ∣ q then F q else 0) = ∑ x ∈ Icc 1 (j / d), F (x * d) := by
  have he : (Icc 1 j).filter (fun q => d ∣ q) = (Icc 1 (j / d)).image (fun x => x * d) := by
    ext q
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨q / d, ⟨Nat.div_pos (Nat.le_of_dvd h1 h3) hd, Nat.div_le_div_right h2⟩,
        Nat.div_mul_cancel h3⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos h1 hd, (Nat.le_div_iff_mul_le hd).1 h2⟩, dvd_mul_left d x⟩
  rw [← sum_filter, he, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_right hd h

theorem OMA.solution : type_of% @OMA.S_mo_424483.main := by
  intro n _ j _
  have key : ∀ i ∈ Icc 1 n, (if Nat.gcd i (n / i) = 1 then (1 : ℤ) else 0) =
      (if i ≤ n / (j + 1) then (if Nat.gcd i (n / i) = 1 then (1 : ℤ) else 0) else 0) +
      ∑ d ∈ Icc 1 j, ∑ q ∈ Icc 1 j,
        if d ∣ q then (if d ∣ i ∧ n / i = q then ArithmeticFunction.moebius d else 0)
        else 0 := by
    intro i hi
    rw [mem_Icc] at hi
    have h1 := le_swap n i (j + 1) hi.1 (by omega)
    have hq0 : 0 < n / i := Nat.div_pos hi.2 hi.1
    by_cases h : i ≤ n / (j + 1)
    · rw [if_pos h, sum_eq_zero, add_zero]
      intro d _
      apply sum_eq_zero
      intro q hq
      rw [mem_Icc] at hq
      have : n / i ≠ q := by omega
      simp [this]
    · have hle : n / i ≤ j := by omega
      rw [if_neg h, zero_add, mob i (n / i) j hq0 hle]
      apply sum_congr rfl
      intro d _
      rw [sum_eq_single (n / i)]
      · by_cases hd : d ∣ n / i <;> simp [hd]
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hn
        exact absurd (mem_Icc.2 ⟨hq0, hle⟩) hn
  have hA : Icc 1 (n / (j + 1)) = (Icc 1 n).filter (fun i => i ≤ n / (j + 1)) := by
    ext i
    have := Nat.div_le_self n (j + 1)
    simp only [mem_filter, mem_Icc]
    omega
  unfold OMA.S_mo_424483.f
  rw [card_filter, card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hA, sum_filter, sum_congr rfl key, sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd0 : 0 < d := (mem_Icc.1 hd).1
  rw [sum_comm, mul_sum]
  simp only [sum_ite_irrel, sum_const_zero]
  refine (reindex d j hd0 _).trans ?_
  apply sum_congr rfl
  intro x hx
  have hx0 : 0 < x := (mem_Icc.1 hx).1
  show (∑ i ∈ Icc 1 n, if d ∣ i ∧ n / i = x * d then ArithmeticFunction.moebius d else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul, count_fiber n (x * d) d (Nat.mul_pos hx0 hd0),
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  exact mul_comm _ _
