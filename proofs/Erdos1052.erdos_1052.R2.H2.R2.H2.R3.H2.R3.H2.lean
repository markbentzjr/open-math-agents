import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3
import Mathlib

namespace Scratch1052R3H2

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

private lemma odd_prime_factor_of_ordCompl_ne_one {t Y : ℕ}
    (hoc : ordCompl[2] (1 + t) ≠ 1)
    (hrough : ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) :
    let v := (ordCompl[2] (1 + t)).minFac
    v.Prime ∧ 3 ≤ v ∧ Y < v ∧ v ∣ ordCompl[2] (1 + t) ∧ v ∣ 1 + t := by
  intro v
  have hvP : v.Prime := Nat.minFac_prime hoc
  have hv_oc : v ∣ ordCompl[2] (1 + t) := Nat.minFac_dvd _
  have hv_1t : v ∣ 1 + t := dvd_trans hv_oc (Nat.ordCompl_dvd (1 + t) 2)
  have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + t) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hv_ne2 : v ≠ 2 := fun h => hnot2 (h ▸ hv_oc)
  have hv3 : 3 ≤ v := by have := hvP.two_le; omega
  have hvY : Y < v := by
    by_contra hle
    push Not at hle
    exact hrough ⟨v, Finset.mem_Icc.mpr ⟨hv3, hle⟩, hvP, hv_1t⟩
  exact ⟨hvP, hv3, hvY, hv_oc, hv_1t⟩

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
    have := Nat.le_of_dvd (by decide) h; omega
  have hp2a : ¬ p ∣ 2 ^ a := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpc : ¬ p ∣ c := fun h => by
    have := Nat.le_of_dvd hc.pos h; omega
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
    (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 := by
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
    rcases hodd_rhs with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega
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
  rw [← hprod_fac]
  omega

theorem r1_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ Y : ℕ, c ≤ Y → ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
        ∀ t ∈ S, ordCompl[2] (1 + t) ≠ 1 →
          (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
          ∃ v ∈ S, Y < v ∧ v ∣ 1 + t ∧ 2 * v ≤ 1 + t := by
  intro c hc _ Y hY a S b u _ hsub hS hbal t ht hoc hrough
  obtain ⟨hvP, hv3, hvY, _, hv1t⟩ := odd_prime_factor_of_ordCompl_ne_one hoc hrough
  have hvS : (ordCompl[2] (1 + t)).minFac ∈ S :=
    prime_dvd_support_of_gt hc ht hvP (by omega) hS hbal hv1t
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
  have htodd : Odd t := (hS t ht).1.odd_of_ne_two (by omega)
  have h2t : 2 ∣ 1 + t := by rcases htodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 (ordCompl[2] (1 + t)).minFac :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hvP).mp h; omega
  have h2v : 2 * (ordCompl[2] (1 + t)).minFac ∣ 1 + t := hcop.mul_dvd_of_dvd_of_dvd h2t hv1t
  exact ⟨_, hvS, hvY, hv1t, Nat.le_of_dvd (by omega) h2v⟩

theorem r1_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
          p ∈ S ∧ r ∈ S ∧ 2 * (p * r) ∣ 1 + q ∧ (∑ s ∈ S, (1 + s).factorization 2) ≤ a + 1 := by
  intro c hc _ a S b u _ hsub hS hbal q hq p r hp hr hdiv hgt
  have hpS : p ∈ S := prime_dvd_support_of_gt hc hq hp (lt_of_lt_of_le hgt (min_le_left p r)) hS hbal
    (dvd_trans (dvd_mul_right p r) hdiv)
  have hrS : r ∈ S := prime_dvd_support_of_gt hc hq hr (lt_of_lt_of_le hgt (min_le_right p r)) hS hbal
    (dvd_trans (dvd_mul_left r p) hdiv)
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have hqodd : Odd q := (hS q hq).1.odd_of_ne_two (by omega)
  have h2q : 2 ∣ 1 + q := by rcases hqodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hcp : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have hcr : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h; omega
  have h2pr : 2 * (p * r) ∣ 1 + q := (hcp.mul_right hcr).mul_dvd_of_dvd_of_dvd h2q hdiv
  exact ⟨hpS, hrS, h2pr, two_adic_budget hc hsub hS hbal⟩

theorem r2_h1 :
    ∀ Y : ℕ, ∀ t : ℕ,
      ordCompl[2] (1 + t) ≠ 1 →
      (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
      ((ordCompl[2] (1 + t)).Prime ∧ Y < ordCompl[2] (1 + t)) ∨
      (∃ v w : ℕ, v.Prime ∧ w.Prime ∧ Y < v ∧ Y < w ∧ v * w ∣ ordCompl[2] (1 + t)) := by
  intro Y t hoc hrough
  obtain ⟨hvP, _, hvY, hv_oc, _⟩ := odd_prime_factor_of_ordCompl_ne_one hoc hrough
  let v := (ordCompl[2] (1 + t)).minFac
  obtain ⟨m, hm⟩ := hv_oc
  by_cases hm1 : m = 1
  · left
    have heq : ordCompl[2] (1 + t) = v := by rw [hm, hm1, mul_one]
    rw [heq]
    exact ⟨hvP, hvY⟩
  · right
    let w := m.minFac
    have hwP : w.Prime := Nat.minFac_prime hm1
    have hwm : w ∣ m := Nat.minFac_dvd m
    have hw_oc : w ∣ ordCompl[2] (1 + t) := by rw [hm]; exact dvd_mul_of_dvd_right hwm v
    have hw_1t : w ∣ 1 + t := dvd_trans hw_oc (Nat.ordCompl_dvd (1 + t) 2)
    have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + t) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hw_ne2 : w ≠ 2 := fun h => hnot2 (h ▸ hw_oc)
    have hw3 : 3 ≤ w := by have := hwP.two_le; omega
    have hwY : Y < w := by
      by_contra hle
      push Not at hle
      exact hrough ⟨w, Finset.mem_Icc.mpr ⟨hw3, hle⟩, hwP, hw_1t⟩
    exact ⟨v, w, hvP, hwP, hvY, hwY, by rw [hm]; exact mul_dvd_mul_left v hwm⟩

theorem r2_h2 :
    ∀ c : ℕ, Odd c → ∀ A : Finset ℕ, ∀ Y : ℕ, 4096 * (Ω c + 1) ≤ Y →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        ∀ t ∈ S, ordCompl[2] (1 + t) ≠ 1 →
          (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
          2 * Y < t ∧ t ∉ A := by
  intro c _ A Y hY a S b u hpref hsub hS t ht hoc hrough
  obtain ⟨hvP, _, hvY, _, hv1t⟩ := odd_prime_factor_of_ordCompl_ne_one hoc hrough
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
  have htodd : Odd t := (hS t ht).1.odd_of_ne_two (by omega)
  have h2t : 2 ∣ 1 + t := by rcases htodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 (ordCompl[2] (1 + t)).minFac :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hvP).mp h; omega
  have h2v : 2 * (ordCompl[2] (1 + t)).minFac ≤ 1 + t :=
    Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2t hv1t)
  have h2Yt : 2 * Y < t := by omega
  refine ⟨h2Yt, ?_⟩
  intro htA
  rw [← hpref] at htA
  have hle := (Finset.mem_filter.mp htA).2
  omega

theorem r3_h1 :
    ∀ c : ℕ, ∀ Y : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      ∀ t ∈ S, ordCompl[2] (1 + t) ≠ 1 →
        (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
        1 ≤ (1 + t).factorization 2 ∧ Y < ordCompl[2] (1 + t) ∧
          Odd (ordCompl[2] (1 + t)) ∧
          2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) = 1 + t := by
  intro c Y a S b u hsub hS t ht hoc hrough
  obtain ⟨_, _, hvY, hv_oc, _⟩ := odd_prime_factor_of_ordCompl_ne_one hoc hrough
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
  have htodd : Odd t := (hS t ht).1.odd_of_ne_two (by omega)
  have h2t : 2 ∣ 1 + t := by rcases htodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have h1fac : 1 ≤ (1 + t).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2t
  have hpos : 0 < ordCompl[2] (1 + t) := Nat.ordCompl_pos 2 (by omega)
  have hle : (ordCompl[2] (1 + t)).minFac ≤ ordCompl[2] (1 + t) := Nat.le_of_dvd hpos hv_oc
  have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + t) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hodd : Odd (ordCompl[2] (1 + t)) := Nat.odd_iff.mpr (by omega)
  exact ⟨h1fac, lt_of_lt_of_le hvY hle, hodd, Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2⟩

theorem r3_h2 :
    ∀ c : ℕ, Odd c → ∀ Y : ℕ, c ≤ Y → ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      ∀ T : Finset ℕ, T ⊆ S →
        (∀ t ∈ T, ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
        (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ s ∈ S.filter (fun s => Y < s), s := by
  intro c hc Y hY a S b u _ hS hbal T hTS hTrough
  have hprod_dvd : (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ q ∈ S, (1 + q) :=
    dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordCompl_dvd (1 + t) 2)
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q) hTS)
  have hdvd_all : (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ 2 * b * (∏ q ∈ S, q) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod_dvd u
  have hsplit : (∏ s ∈ S.filter (fun s => ¬ Y < s), s) * (∏ s ∈ S.filter (fun s => Y < s), s) =
      ∏ q ∈ S, q := by
    have := Finset.prod_filter_mul_prod_filter_not S (fun s => Y < s) (fun s => s)
    rw [mul_comm] at this
    exact this
  rw [← hsplit, ← Nat.mul_assoc] at hdvd_all
  have hcop_single : ∀ t ∈ T, ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p ≤ Y) →
      Nat.Coprime (ordCompl[2] (1 + t)) m := by
    intro t ht m hm
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    let p := (Nat.gcd (ordCompl[2] (1 + t)) m).minFac
    have hpP : p.Prime := Nat.minFac_prime hg
    have hp_oc : p ∣ ordCompl[2] (1 + t) := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hp_m : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hp_1t : p ∣ 1 + t := dvd_trans hp_oc (Nat.ordCompl_dvd (1 + t) 2)
    have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + t) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hp_ne2 : p ≠ 2 := fun h => hnot2 (h ▸ hp_oc)
    have hp3 : 3 ≤ p := by have := hpP.two_le; omega
    have hpY : p ≤ Y := (hm p hpP hp_m).resolve_left hp_ne2
    exact hTrough t ht ⟨p, Finset.mem_Icc.mpr ⟨hp3, hpY⟩, hpP, hp_1t⟩
  have hcop_left : Nat.Coprime (∏ t ∈ T, ordCompl[2] (1 + t))
      (2 * b * ∏ s ∈ S.filter (fun s => ¬ Y < s), s) := by
    refine Nat.coprime_prod_left_iff.mpr fun t ht => hcop_single t ht _ ?_
    intro p hpP hpdvd
    rcases hpP.dvd_mul.mp hpdvd with h2b | hSsmall
    · rcases hpP.dvd_mul.mp h2b with h2 | hb
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp h2)
      · rcases hpP.dvd_mul.mp hb with h2a | hpc
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp (hpP.dvd_of_dvd_pow h2a))
        · exact Or.inr (le_trans (Nat.le_of_dvd hc.pos hpc) hY)
    · obtain ⟨s, hs, hps⟩ := (hpP.prime.dvd_finsetProd_iff _).mp hSsmall
      obtain ⟨hsS, hsle⟩ := Finset.mem_filter.mp hs
      have hEq : p = s := (Nat.prime_dvd_prime_iff_eq hpP (hS s hsS).1).mp hps
      exact Or.inr (by omega)
  exact hcop_left.dvd_of_dvd_mul_left hdvd_all

end Scratch1052R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3.H2 := Scratch1052R3H2.r3_h2
