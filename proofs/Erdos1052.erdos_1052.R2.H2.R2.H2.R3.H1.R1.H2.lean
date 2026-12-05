import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1
import Mathlib

namespace Scratch1052R3H1

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

private lemma two_pow_sub_one_dvd {d e : ℕ} : 2 ^ d - 1 ∣ 2 ^ (d * e) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, pow_add]
    have h1 : 1 ≤ 2 ^ (d * e) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have h12 : 1 ≤ 2 ^ (d * e) * 2 ^ d := Nat.mul_pos h1 h2
    have hEq : 2 ^ (d * e) * 2 ^ d - 1 = (2 ^ (d * e) - 1) * 2 ^ d + (2 ^ d - 1) := by
      zify [h1, h2, h12]
      ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

private lemma prime_of_mersenne {t k : ℕ} (ht : t.Prime) (hk : 1 + t = 2 ^ k) :
    2 ≤ k ∧ k.Prime := by
  have ht2 : 2 ≤ t := ht.two_le
  have hk2 : 2 ≤ k := by
    by_contra hklt
    push Not at hklt
    interval_cases k <;> omega
  refine ⟨hk2, Nat.prime_def.mpr ⟨hk2, ?_⟩⟩
  intro d hd
  obtain ⟨e, rfl⟩ := hd
  have hdiv : 2 ^ d - 1 ∣ t := by
    have hsub : 2 ^ (d * e) - 1 = t := by omega
    rw [← hsub]
    exact two_pow_sub_one_dvd
  rcases ht.eq_one_or_self_of_dvd _ hdiv with h1 | hself
  · left
    have h2d : 2 ^ d = 2 ^ 1 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h2d
  · right
    have h2eq : 2 ^ d = 2 ^ (d * e) := by
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h2eq

private lemma prod_odd_of_forall_odd {S : Finset ℕ} (h : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma two_adic_budget {c a : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 ∧ S.card ≤ a + 1 := by
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hP0 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hQ0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).1.ne_zero
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hQodd : Odd (∏ q ∈ S, q) := prod_odd_of_forall_odd fun q hq =>
    (hS q hq).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hq)).1; omega)
  have hodd_rhs : Odd (c * ∏ q ∈ S, q) := hc.mul hQodd
  have hnot2 : ¬ 2 ∣ c * ∏ q ∈ S, q := fun h => by
    rcases hodd_rhs with ⟨k, hk⟩
    rcases h with ⟨m, hm⟩
    omega
  have hrhs_eq : 2 * (2 ^ a * c) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
    rw [pow_succ]; ring
  have hfac_eq : (u * ∏ q ∈ S, (1 + q)).factorization 2 =
      (2 ^ (a + 1) * (c * ∏ q ∈ S, q)).factorization 2 := by
    rw [hbal, hrhs_eq]
  rw [Nat.factorization_mul hu0 hP0, Finsupp.add_apply] at hfac_eq
  rw [Nat.factorization_mul (by positivity) (mul_ne_zero hc0 hQ0), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero] at hfac_eq
  have hprod_fac : (∏ q ∈ S, (1 + q)).factorization 2 = ∑ q ∈ S, (1 + q).factorization 2 := by
    rw [Nat.factorization_prod (g := fun q => 1 + q) (fun q _ => by omega), Finsupp.finsetSum_apply]
  have hsum_le : (∑ q ∈ S, (1 + q).factorization 2) ≤ a + 1 := by
    rw [← hprod_fac]
    omega
  have hcard_le : S.card ≤ ∑ q ∈ S, (1 + q).factorization 2 := by
    have h1 : ∀ q ∈ S, 1 ≤ (1 + q).factorization 2 := fun q hq => by
      have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
      have hqo : Odd q := (hS q hq).1.odd_of_ne_two (by omega)
      have h2q : 2 ∣ 1 + q := by rcases hqo with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
      exact Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega) |>.mp h2q
    calc S.card = ∑ _q ∈ S, 1 := by simp
      _ ≤ ∑ q ∈ S, (1 + q).factorization 2 := Finset.sum_le_sum h1
  exact ⟨hsum_le, le_trans hcard_le hsum_le⟩

private lemma prime_dvd_support_of_gt {c a q p : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hq : q ∈ S) (hp : p.Prime) (hgt : max 2 c < p)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ x ∈ (2 ^ a * c).primeFactors, (1 + x ^ (2 ^ a * c).factorization x)) *
      (∏ s ∈ S, (1 + s)) = 2 * (2 ^ a * c) * (∏ s ∈ S, s))
    (hdvd : p ∣ 1 + q) : p ∈ S := by
  have hprod : p ∣ ∏ s ∈ S, (1 + s) := dvd_trans hdvd (Finset.dvd_prod_of_mem _ hq)
  have hlhs : p ∣ 2 * (2 ^ a * c) * (∏ s ∈ S, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod _
  have hp2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega
  have hp2a : ¬ p ∣ 2 ^ a := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpc : ¬ p ∣ c := fun h => by
    have := Nat.le_of_dvd hc.pos h
    omega
  have hp2ac : ¬ p ∣ 2 ^ a * c := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2a h1
    · exact hpc h2
  have hp2b : ¬ p ∣ 2 * (2 ^ a * c) := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2 h1
    · exact hp2ac h2
  have hSprod : p ∣ ∏ s ∈ S, s := (hp.dvd_mul.mp hlhs).resolve_left hp2b
  obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff _).mp hSprod
  have hEq : p = s := (Nat.prime_dvd_prime_iff_eq hp (hS s hs).1).mp hps
  rwa [hEq]

private lemma distinct_sum_ge_two_bound :
    ∀ n : ℕ, ∀ E : Finset ℕ, E.card = n → (∀ x ∈ E, 2 ≤ x) →
      n * (n + 3) ≤ 2 * ∑ x ∈ E, x := by
  intro n
  induction n with
  | zero => intro E hE _; simp [Finset.card_eq_zero.mp hE]
  | succ n ih =>
    intro E hE hge
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    let m := E.max' hne
    have hmE : m ∈ E := Finset.max'_mem E hne
    let E' := E.erase m
    have hcard' : E'.card = n := by
      change (E.erase m).card = n
      rw [Finset.card_erase_of_mem hmE, hE]
      omega
    have hge' : ∀ x ∈ E', 2 ≤ x := fun x hx => hge x (Finset.mem_of_mem_erase hx)
    have hsub : E' ⊆ Finset.Ico 2 m := by
      intro x hx
      have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      have hle : x ≤ m := Finset.le_max' E x hxE
      exact Finset.mem_Ico.mpr ⟨hge x hxE, lt_of_le_of_ne hle hxm⟩
    have hm_ge : n + 2 ≤ m := by
      have h1 := Finset.card_le_card hsub
      rw [hcard', Nat.card_Ico] at h1
      have hm2 : 2 ≤ m := hge m hmE
      omega
    have hih := ih E' hcard' hge'
    have hsum : ∑ x ∈ E, x = (∑ x ∈ E', x) + m := by
      rw [add_comm]
      exact (Finset.add_sum_erase E id hmE).symm
    rw [hsum]
    nlinarith

theorem r1_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        (∀ t ∈ S, ordCompl[2] (1 + t) = 1 →
          2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
            1 + t = 2 ^ (1 + t).factorization 2) ∧
        Set.InjOn (fun t => (1 + t).factorization 2)
          ((S.filter (fun t => ordCompl[2] (1 + t) = 1) : Finset ℕ) : Set ℕ) := by
  intro c _ _ a S b u _ _ hS
  have hchar : ∀ t ∈ S, ordCompl[2] (1 + t) = 1 →
      2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
        1 + t = 2 ^ (1 + t).factorization 2 := by
    intro t ht hoc
    have heq : 1 + t = 2 ^ (1 + t).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
      rw [hoc, mul_one] at h
      exact h.symm
    obtain ⟨h2, hp⟩ := prime_of_mersenne (hS t ht).1 heq
    exact ⟨h2, hp, heq⟩
  refine ⟨hchar, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hxS, hxoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
  obtain ⟨hyS, hyoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
  have hxEq := (hchar x hxS hxoc).2.2
  have hyEq := (hchar y hyS hyoc).2.2
  dsimp only at hxy
  rw [hxy] at hxEq
  omega

theorem r1_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
        (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 ∧ S.card ≤ a + 1 := by
  intro c hc _ a S b u _ hsub hS hbal
  exact two_adic_budget hc hsub hS hbal

theorem r2_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        (S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ t ≤ 4096 * (Ω c + 1))).card ≤ A.card ∧
        ∀ t ∈ S, ordCompl[2] (1 + t) = 1 → 4096 * (Ω c + 1) < t →
          13 ≤ (1 + t).factorization 2 ∧ 1 + t = 2 ^ (1 + t).factorization 2 := by
  intro c _ _ A _ _ a S b u _ hpref _ _
  refine ⟨?_, ?_⟩
  · have hsub : S.filter (fun t => ordCompl[2] (1 + t) = 1 ∧ t ≤ 4096 * (Ω c + 1)) ⊆ A := by
      rw [← hpref]
      intro t ht
      obtain ⟨htS, _, hle⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨htS, hle⟩
    exact Finset.card_le_card hsub
  · intro t _ hoc hgt
    have heq : 1 + t = 2 ^ (1 + t).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
      rw [hoc, mul_one] at h
      exact h.symm
    refine ⟨?_, heq⟩
    by_contra hlt
    push Not at hlt
    have hpow : 2 ^ (1 + t).factorization 2 ≤ 2 ^ 12 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4096 : 4096 ≤ 4096 * (Ω c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega

theorem r2_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
          p ∈ S ∧ r ∈ S ∧ 2 * (p * r) ∣ 1 + q ∧ ordCompl[2] (1 + q) ≠ 1 := by
  intro c hc _ a S b u _ hsub hS hbal q hq p r hp hr hdiv hgt
  have hp_gt : max 2 c < p := lt_of_lt_of_le hgt (min_le_left p r)
  have hr_gt : max 2 c < r := lt_of_lt_of_le hgt (min_le_right p r)
  have hpS : p ∈ S := prime_dvd_support_of_gt hc hq hp hp_gt hS hbal (dvd_trans (dvd_mul_right p r) hdiv)
  have hrS : r ∈ S := prime_dvd_support_of_gt hc hq hr hr_gt hS hbal (dvd_trans (dvd_mul_left r p) hdiv)
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have hqodd : Odd q := (hS q hq).1.odd_of_ne_two (by omega)
  have h2q : 2 ∣ 1 + q := by rcases hqodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hcp : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have hcr : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h; omega
  have h2pr : 2 * (p * r) ∣ 1 + q := (hcp.mul_right hcr).mul_dvd_of_dvd_of_dvd h2q hdiv
  have hcop : Nat.Coprime (p * r) (2 ^ (1 + q).factorization 2) :=
    ((hcp.pow_left _).mul_right (hcr.pow_left _)).symm
  have hoc_dvd : p * r ∣ ordCompl[2] (1 + q) := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [← hfac] at hdiv
    exact hcop.dvd_of_dvd_mul_left hdiv
  have hoc_ne : ordCompl[2] (1 + q) ≠ 1 := by
    intro h1
    rw [h1] at hoc_dvd
    have := Nat.le_of_dvd (by decide) hoc_dvd
    have : 3 ≤ p := by omega
    have : 3 ≤ r := by omega
    nlinarith
  exact ⟨hpS, hrS, h2pr, hoc_ne⟩

theorem r3_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
        let M := S.filter (fun t => ordCompl[2] (1 + t) = 1)
        M.card * (M.card + 3) ≤ 2 * (a + 1) := by
  intro c hc hcore a S b u ha hsub hS hbal M
  obtain ⟨hchar, hinj⟩ := r1_h1 c hc hcore a S ha hsub hS
  obtain ⟨hsum, _⟩ := two_adic_budget hc hsub hS hbal
  let E := M.image (fun t => (1 + t).factorization 2)
  have hEcard : E.card = M.card := Finset.card_image_of_injOn hinj
  have hEge : ∀ x ∈ E, 2 ≤ x := by
    intro x hx
    obtain ⟨t, htM, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨htS, htoc⟩ := Finset.mem_filter.mp htM
    exact (hchar t htS htoc).1
  have htri := distinct_sum_ge_two_bound M.card E hEcard hEge
  have hEsum : ∑ x ∈ E, x = ∑ t ∈ M, (1 + t).factorization 2 := Finset.sum_image (by
    intro x hx y hy hxy
    exact hinj hx hy hxy)
  have hMle : ∑ t ∈ M, (1 + t).factorization 2 ≤ ∑ t ∈ S, (1 + t).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
  omega

theorem r3_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
        ∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y := by
  intro c hc _ a S b u _ _ hS hbal t ht htc
  have htP : t.Prime := (hS t ht).1
  have hdvd_rhs : t ∣ 2 * b * (∏ q ∈ S, q) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ht) _
  rw [← hbal] at hdvd_rhs
  rcases htP.dvd_mul.mp hdvd_rhs with htu | htprod
  · obtain ⟨p, hp, htp⟩ := (htP.prime.dvd_finsetProd_iff _).mp htu
    have h2a0 : 2 ^ a ≠ 0 := by positivity
    have hc0 : c ≠ 0 := hc.pos.ne'
    by_cases hp2 : p = 2
    · left
      subst hp2
      have hcop : Nat.Coprime (2 ^ a) c := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        rcases hc with ⟨k, rfl⟩; rcases h with ⟨m, hm⟩; omega).pow_left a
      have hfac2 : (2 ^ a * c).factorization 2 = a := by
        rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (fun h => by
            rcases hc with ⟨k, rfl⟩; rcases h with ⟨m, hm⟩; omega), add_zero]
      rw [show b = 2 ^ a * c from rfl, hfac2, add_comm] at htp
      exact htp
    · exfalso
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_b : p ∣ 2 ^ a * c := Nat.dvd_of_mem_primeFactors hp
      have hp_not_2a : ¬ p ∣ 2 ^ a := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp (hpP.dvd_of_dvd_pow h))
      have hp_dvd_c : p ∣ c := (hpP.dvd_mul.mp hp_dvd_b).resolve_left hp_not_2a
      have hfacp : b.factorization p = c.factorization p := by
        rw [show b = 2 ^ a * c from rfl, Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hp_not_2a, zero_add]
      rw [hfacp] at htp
      have hpp_dvd : p ^ c.factorization p ∣ c := Nat.ordProj_dvd c p
      have hpp_le : p ^ c.factorization p ≤ c := Nat.le_of_dvd hc.pos hpp_dvd
      have ht_le : t ≤ 1 + p ^ c.factorization p := Nat.le_of_dvd (by omega) htp
      omega
  · right
    exact (htP.prime.dvd_finsetProd_iff _).mp htprod

end Scratch1052R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1.H2 := Scratch1052R3H1.r1_h2
