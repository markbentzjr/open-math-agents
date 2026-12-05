import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4.H1.R1.H1.R1
-- The class is empty, so A = 0 works: a mod 944 = 472, so a is an odd multiple of 472, so 2^472 + 1 divides 2^a + 1.
-- Forced simple primes of n: 25342605037666235678081 (prime factor of 2^472 + 1); 2964586199370767 <- 25342605037666235678081 (2964586199370767 divides 25342605037666235678081 + 1).
-- Contradiction: 7^2 divides 2964586199370767 + 1, while every odd prime other than 3 occurs exactly once on the left of the balance equation.
-- Primes of at least 4.3 * 10^7 are certified by Lucas certificates (lucas_primality), smaller ones by norm_num.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_231388057 : Nat.Prime 231388057 := by
  refine lucas_primality 231388057 (5 : ZMod 231388057) ?_ (fun q hq hd => ?_)
  · rw [show 231388057 - 1 = 231388056 from by norm_num]
    reduce_mod_char
  · have e : 231388057 - 1 = [2 ^ 3, 3 ^ 3, 1071241 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 2 = 115694028 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 115694028 = ((231388056 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 3 = 77129352 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 77129352 = ((112171281 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 1071241 = 216 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 216 = ((57968207 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  refine lucas_primality 25342605037666235678081 (3 : ZMod 25342605037666235678081) ?_ (fun q hq hd => ?_)
  · rw [show 25342605037666235678081 - 1 = 25342605037666235678080 from by norm_num]
    reduce_mod_char
  · have e : 25342605037666235678081 - 1 = [2 ^ 7, 5 ^ 1, 59 ^ 1, 41771 ^ 1, 69439 ^ 1, 231388057 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 2 = 12671302518833117839040 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 12671302518833117839040 = ((25342605037666235678080 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 5 = 5068521007533247135616 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 5068521007533247135616 = ((12045453840338671229439 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 59 = 429535678604512469120 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 429535678604512469120 = ((25342605036566724050305 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 41771 = 606703335751268480 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 606703335751268480 = ((6111894263212213026581 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 69439 = 364962125573038720 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 364962125573038720 = ((14472089964485463320930 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_231388057).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 231388057 = 109524257069440 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 109524257069440 = ((20984638124727778467482 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2964586199370767 : Nat.Prime 2964586199370767 := by
  refine lucas_primality 2964586199370767 (10 : ZMod 2964586199370767) ?_ (fun q hq hd => ?_)
  · rw [show 2964586199370767 - 1 = 2964586199370766 from by norm_num]
    reduce_mod_char
  · have e : 2964586199370767 - 1 = [2 ^ 1, 17 ^ 1, 2683 ^ 1, 126961 ^ 1, 255973 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2964586199370767 - 1) / 2 = 1482293099685383 from by norm_num]
      have h2 : (10 : ZMod 2964586199370767) ^ 1482293099685383 = ((2964586199370766 : ℕ) : ZMod 2964586199370767) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2964586199370767 - 1) / 17 = 174387423492398 from by norm_num]
      have h2 : (10 : ZMod 2964586199370767) ^ 174387423492398 = ((2523571498741373 : ℕ) : ZMod 2964586199370767) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2964586199370767 - 1) / 2683 = 1104951993802 from by norm_num]
      have h2 : (10 : ZMod 2964586199370767) ^ 1104951993802 = ((1059192738801920 : ℕ) : ZMod 2964586199370767) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2964586199370767 - 1) / 126961 = 23350369006 from by norm_num]
      have h2 : (10 : ZMod 2964586199370767) ^ 23350369006 = ((1311931882899860 : ℕ) : ZMod 2964586199370767) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2964586199370767 - 1) / 255973 = 11581636342 from by norm_num]
      have h2 : (10 : ZMod 2964586199370767) ^ 11581636342 = ((928636139544625 : ℕ) : ZMod 2964586199370767) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `472` when a power of `3` is the only repeated odd prime power. -/
theorem k_d472 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 472 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 472 = (2 ^ 200) ^ 2 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25342605037666235678081 : 25342605037666235678081 ∈ P :=
    S2 25342605037666235678081 prime_25342605037666235678081 (by norm_num) (hnz (by norm_num)) (R 25342605037666235678081 (by norm_num))
  have g2964586199370767 : 2964586199370767 ∈ P :=
    S1 2964586199370767 prime_2964586199370767 (by norm_num) (hnz (by norm_num)) 25342605037666235678081 g25342605037666235678081 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2964586199370767 g2964586199370767 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff x2 hc3 x4 x5 hc6 x7 hc8 x9 => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp this)) hpos
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 472) = 472 := by
    rw [ha, show 2 * 472 = 944 by norm_num]
    exact hc6
  exact OMA.Helpers.k_d472 hP E (two_pow_add_one_dvd_of_odd_mul (d := 472) hD)
