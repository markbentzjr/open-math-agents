import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1

/-!
Direct proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1.R1.H2` (`F_9` stratum).
Credit: @Carson1903
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1
  (odd_multiple_factor component_divisor)

private lemma prod_mod_three_eq_one {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ s, f x % 3 = 1) : (∏ x ∈ s, f x) % 3 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hf a (Finset.mem_insert_self a s),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

private lemma exists_prime_dvd_mod3_eq_two {m : ℕ} (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  by_contra hall
  push Not at hall
  have hm0 : m ≠ 0 := by omega
  have h1 : (∏ p ∈ m.primeFactors, p ^ m.factorization p) % 3 = 1 := by
    apply prod_mod_three_eq_one
    intro p hp
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have h3m : 3 ∣ m := h3p.trans hp_dvd
      omega
    have hp2 : p % 3 ≠ 2 := hall p hp_prime hp_dvd
    have hp1 : p % 3 = 1 := by omega
    rw [Nat.pow_mod, hp1, one_pow]
    rfl
  have hself : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
  rw [hself] at h1
  omega

private lemma mod_1024_of_dvd_two_pow_512_add_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ 512 + 1) : q % 1024 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq_dvd_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_dvd_2)
  have h512 : (2 : ZMod q) ^ 512 = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have hz : ((2 ^ 512 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at hz
    exact hz
  have h1024 : (2 : ZMod q) ^ (2 ^ 10) = 1 := by
    calc (2 : ZMod q) ^ (2 ^ 10)
        = ((2 : ZMod q) ^ 512) ^ 2 := by rw [← pow_mul, show 512 * 2 = 2 ^ 10 by decide]
      _ = (-1) ^ 2 := by rw [h512]
      _ = 1 := by norm_num
  have h512_ne : (2 : ZMod q) ^ 512 ≠ 1 := by
    rw [h512]
    intro h
    apply h2ne
    calc (2 : ZMod q) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [h]
      _ = 0 := by ring
  have hdvd_pow : orderOf (2 : ZMod q) ∣ 2 ^ 10 := orderOf_dvd_of_pow_eq_one h1024
  obtain ⟨k, hk10, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
  have hk_eq : k = 10 := by
    by_contra hk_ne
    have hk9 : k ≤ 9 := by omega
    have hdiv512 : orderOf (2 : ZMod q) ∣ 512 := by
      rw [hord]
      exact (Nat.pow_dvd_pow 2 hk9).trans (by decide : 2 ^ 9 ∣ 512)
    exact h512_ne (orderOf_dvd_iff_pow_eq_one.mp hdiv512)
  have hord_eq : orderOf (2 : ZMod q) = 1024 := by
    rw [hord, hk_eq]
    norm_num
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have h1024_dvd : 1024 ∣ q - 1 := by
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hflt
  obtain ⟨m, hm⟩ := h1024_dvd
  have hqgt2 : 2 < q := by have := hq.two_le; omega
  omega

private lemma exists_f9_prime_mod3 :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ 512 + 1 ∧ q % 3 = 2 ∧ q ≠ 2 ∧ q ≠ 2424833 ∧
      q ≠ 4097 ∧ q ≠ 7169 ∧ q ≠ 10241 ∧ q ≠ 13313 ∧ q ≠ 16385 ∧ q ≠ 19457 ∧ q ≠ 22529 := by
  have hP_dvd : 7455602825647884208337395736200454918783366342657 ∣ 2 ^ 512 + 1 := by
    refine ⟨1798353297981303396053754179659500751037188384051040347294624419490412099367072358888733875132953399121921, ?_⟩
    have h512 : (2 : ℕ) ^ 512 = (((2 : ℕ) ^ 128) ^ 2) ^ 2 := by rw [← pow_mul, ← pow_mul]
    rw [h512]
    decide
  have hP3 : 7455602825647884208337395736200454918783366342657 % 3 = 2 := by decide
  obtain ⟨q, hq, hqP, hq3⟩ := exists_prime_dvd_mod3_eq_two hP3
  refine ⟨q, hq, hqP.trans hP_dvd, hq3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact (by decide : 7455602825647884208337395736200454918783366342657 % 2 ≠ 0) (Nat.mod_eq_zero_of_dvd hqP)
  · rintro rfl; exact (by decide : 7455602825647884208337395736200454918783366342657 % 2424833 ≠ 0) (Nat.mod_eq_zero_of_dvd hqP)
  · rintro rfl; exact (by decide : 7455602825647884208337395736200454918783366342657 % 4097 ≠ 0) (Nat.mod_eq_zero_of_dvd hqP)
  · rintro rfl; exact (by decide : 7455602825647884208337395736200454918783366342657 % 7169 ≠ 0) (Nat.mod_eq_zero_of_dvd hqP)
  · rintro rfl; exact (by decide : 7455602825647884208337395736200454918783366342657 % 10241 ≠ 0) (Nat.mod_eq_zero_of_dvd hqP)
  · rintro rfl; exact (by decide : 7455602825647884208337395736200454918783366342657 % 13313 ≠ 0) (Nat.mod_eq_zero_of_dvd hqP)
  · rintro rfl; exact (by decide : 7455602825647884208337395736200454918783366342657 % 16385 ≠ 0) (Nat.mod_eq_zero_of_dvd hqP)
  · rintro rfl; exact (by decide : 7455602825647884208337395736200454918783366342657 % 19457 ≠ 0) (Nat.mod_eq_zero_of_dvd hqP)
  · rintro rfl; exact (by decide : 7455602825647884208337395736200454918783366342657 % 22529 ≠ 0) (Nat.mod_eq_zero_of_dvd hqP)

private lemma solve_f9 {n w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n)
    (h48 : 48 ≤ padicValNat 2 n)
    (ha : padicValNat 2 n % 1024 = 512)
    (hSw : S = {2424833, w}) (hwlo : 2626 ≤ w) (hwhi : w ≤ 25260) : False := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  obtain ⟨q, hq, hq_f9, hq3, hq2, hq_ne1, hq_ne2, hq_ne3, hq_ne4, hq_ne5, hq_ne6, hq_ne7, hq_ne8⟩ :=
    exists_f9_prime_mod3
  have hq1024 : q % 1024 = 1 := mod_1024_of_dvd_two_pow_512_add_one hq hq2 hq_f9
  have hq_a : q ∣ 2 ^ padicValNat 2 n + 1 :=
    hq_f9.trans (odd_multiple_factor (b := 2) (d := 512) (m := padicValNat 2 n) (by simpa using ha))
  clear hq_f9
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hqcop : q.Coprime 2 :=
    hq.coprime_iff_not_dvd.mpr fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hqn : q ∣ n := component_divisor hn Nat.prime_two h2n hqcop (by rwa [h2fac])
  have hqnotS : q ∉ S := by
    intro hqS
    rw [hSw] at hqS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
    rcases hqS with rfl | rfl
    · exact hq_ne1 rfl
    · omega
  have hqfac : n.factorization q = 1 := by
    have h1 : 1 ≤ n.factorization q := hq.factorization_pos_of_dvd hpos.ne' hqn
    have hlt2 : n.factorization q < 2 := by
      by_contra hge2
      have hsq : q ^ 2 ∣ n := (Nat.pow_dvd_pow q (by omega)).trans (Nat.ordProj_dvd n q)
      exact hqnotS ((hS q).mpr ⟨hq, hq2, hsq⟩)
    omega
  have h5prime : Nat.Prime 5 := by decide
  have h5notS : 5 ∉ S := fun h5S => by have := (hmin 5 h5S).1; omega
  have h5fac : n.factorization 5 = 1 := by
    have h1 : 1 ≤ n.factorization 5 := h5prime.factorization_pos_of_dvd hpos.ne' h5
    have hlt2 : n.factorization 5 < 2 := by
      by_contra hge2
      have hsq : 5 ^ 2 ∣ n := (Nat.pow_dvd_pow 5 (by omega)).trans (Nat.ordProj_dvd n 5)
      exact h5notS ((hS 5).mpr ⟨h5prime, by decide, hsq⟩)
    omega
  have hqne5 : q ≠ 5 := by omega
  have hsub : ({q, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨h5prime, h5, hpos.ne'⟩
  have hprod_dvd : (1 + q ^ n.factorization q) * (1 + 5 ^ n.factorization 5) ∣ 2 * n := by
    have h1 := Finset.prod_dvd_prod_of_subset ({q, 5} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hqne5, hs] at h1
    exact h1
  have h3q : 3 ∣ 1 + q ^ n.factorization q := by
    rw [hqfac, pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h35 : 3 ∣ 1 + 5 ^ n.factorization 5 := by
    rw [h5fac, pow_one]
    decide
  have h9_2n : 3 ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul h3q h35).trans hprod_dvd
  have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h9_2n
  have h3S : 3 ∈ S := (hS 3).mpr ⟨by decide, by decide, h9n⟩
  have := (hmin 3 h3S).1
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hmin _ _ h5 _ _ _ _ _ _ _ h48 ha _ w hSw hwlo hwhi _ _
  exact False.elim (solve_f9 hn hS hmin h5 h48 ha hSw hwlo hwhi)
