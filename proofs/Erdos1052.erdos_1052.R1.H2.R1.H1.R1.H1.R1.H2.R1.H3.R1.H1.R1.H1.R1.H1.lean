import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1:
-- 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, and
-- a = padicValNat 2 n is an odd multiple of 353 (a mod 706 = 353).  This case is impossible, so any bound works.

namespace S7E1052L353

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main

-- Section 1. Lucas certificates for the 37-digit prime factor P37 of 2^353 + 1.
-- 2^353 + 1 = 3 * P37 * P70 (factorization from factordb.com; only the divisibility by P37 is used and it is
-- checked below by norm_num).  The certificate pattern is the one of the theorems prime_<p> in
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean (lucas_primality and reduce_mod_char);
-- the prime factorizations of p - 1 were computed for this file.

theorem cast_ne_one_353 {p r : ℕ} (h1 : 1 < r) (h2 : r < p) : ((r : ℕ) : ZMod p) ≠ 1 := by
  intro h
  have h' : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h]; simp
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (lt_trans h1 h2)] at h'
  omega

theorem pr353_22165207135937 : Nat.Prime 22165207135937 := by
  refine lucas_primality 22165207135937 (3 : ZMod 22165207135937) ?_ (fun q hq hd => ?_)
  · rw [show 22165207135937 - 1 = 22165207135936 from by norm_num]
    reduce_mod_char
  · have e : 22165207135937 - 1 = [2 ^ 6, 659 ^ 1, 1217 ^ 1, 431833 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22165207135937 - 1) / 2 = 11082603567968 from by norm_num]
      have h2 : (3 : ZMod 22165207135937) ^ 11082603567968 = ((22165207135936 : ℕ) : ZMod 22165207135937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22165207135937 - 1) / 659 = 33634608704 from by norm_num]
      have h2 : (3 : ZMod 22165207135937) ^ 33634608704 = ((2114190080833 : ℕ) : ZMod 22165207135937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22165207135937 - 1) / 1217 = 18212988608 from by norm_num]
      have h2 : (3 : ZMod 22165207135937) ^ 18212988608 = ((18628637709368 : ℕ) : ZMod 22165207135937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22165207135937 - 1) / 431833 = 51328192 from by norm_num]
      have h2 : (3 : ZMod 22165207135937) ^ 51328192 = ((1996435190482 : ℕ) : ZMod 22165207135937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)

theorem pr353_20390349929234344504446761 : Nat.Prime 20390349929234344504446761 := by
  refine lucas_primality 20390349929234344504446761 (15 : ZMod 20390349929234344504446761) ?_ (fun q hq hd => ?_)
  · rw [show 20390349929234344504446761 - 1 = 20390349929234344504446760 from by norm_num]
    reduce_mod_char
  · have e : 20390349929234344504446761 - 1 = [2 ^ 3, 5 ^ 1, 11 ^ 1, 19 ^ 1, 83 ^ 1, 1325771 ^ 1, 22165207135937 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20390349929234344504446761 - 1) / 2 = 10195174964617172252223380 from by norm_num]
      have h2 : (15 : ZMod 20390349929234344504446761) ^ 10195174964617172252223380 = ((20390349929234344504446760 : ℕ) : ZMod 20390349929234344504446761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20390349929234344504446761 - 1) / 5 = 4078069985846868900889352 from by norm_num]
      have h2 : (15 : ZMod 20390349929234344504446761) ^ 4078069985846868900889352 = ((2551796742568411525876329 : ℕ) : ZMod 20390349929234344504446761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20390349929234344504446761 - 1) / 11 = 1853668175384940409495160 from by norm_num]
      have h2 : (15 : ZMod 20390349929234344504446761) ^ 1853668175384940409495160 = ((18520607317136907937508006 : ℕ) : ZMod 20390349929234344504446761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20390349929234344504446761 - 1) / 19 = 1073176312064965500234040 from by norm_num]
      have h2 : (15 : ZMod 20390349929234344504446761) ^ 1073176312064965500234040 = ((6679348691055795369595274 : ℕ) : ZMod 20390349929234344504446761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20390349929234344504446761 - 1) / 83 = 245666866617281259089720 from by norm_num]
      have h2 : (15 : ZMod 20390349929234344504446761) ^ 245666866617281259089720 = ((8782309147795049250701249 : ℕ) : ZMod 20390349929234344504446761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20390349929234344504446761 - 1) / 1325771 = 15379993927483965560 from by norm_num]
      have h2 : (15 : ZMod 20390349929234344504446761) ^ 15379993927483965560 = ((6532293695440320723874304 : ℕ) : ZMod 20390349929234344504446761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr353_22165207135937).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20390349929234344504446761 - 1) / 22165207135937 = 919925981480 from by norm_num]
      have h2 : (15 : ZMod 20390349929234344504446761) ^ 919925981480 = ((7081846787961673294528998 : ℕ) : ZMod 20390349929234344504446761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)

theorem pr353_3803909572078746837295094051706948091 : Nat.Prime 3803909572078746837295094051706948091 := by
  refine lucas_primality 3803909572078746837295094051706948091 (10 : ZMod 3803909572078746837295094051706948091) ?_ (fun q hq hd => ?_)
  · rw [show 3803909572078746837295094051706948091 - 1 = 3803909572078746837295094051706948090 from by norm_num]
    reduce_mod_char
  · have e : 3803909572078746837295094051706948091 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 23 ^ 1, 31 ^ 2, 353 ^ 1, 797 ^ 1, 20390349929234344504446761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3803909572078746837295094051706948091 - 1) / 2 = 1901954786039373418647547025853474045 from by norm_num]
      have h2 : (10 : ZMod 3803909572078746837295094051706948091) ^ 1901954786039373418647547025853474045 = ((3803909572078746837295094051706948090 : ℕ) : ZMod 3803909572078746837295094051706948091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3803909572078746837295094051706948091 - 1) / 3 = 1267969857359582279098364683902316030 from by norm_num]
      have h2 : (10 : ZMod 3803909572078746837295094051706948091) ^ 1267969857359582279098364683902316030 = ((3745583752606632117355051870845043237 : ℕ) : ZMod 3803909572078746837295094051706948091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3803909572078746837295094051706948091 - 1) / 5 = 760781914415749367459018810341389618 from by norm_num]
      have h2 : (10 : ZMod 3803909572078746837295094051706948091) ^ 760781914415749367459018810341389618 = ((3653228519550324084985149043574819229 : ℕ) : ZMod 3803909572078746837295094051706948091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3803909572078746837295094051706948091 - 1) / 23 = 165387372699075949447612784856823830 from by norm_num]
      have h2 : (10 : ZMod 3803909572078746837295094051706948091) ^ 165387372699075949447612784856823830 = ((2675672524828646277826221981866427973 : ℕ) : ZMod 3803909572078746837295094051706948091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3803909572078746837295094051706948091 - 1) / 31 = 122706760389636994751454646829256390 from by norm_num]
      have h2 : (10 : ZMod 3803909572078746837295094051706948091) ^ 122706760389636994751454646829256390 = ((2035186931815633027486923752644773536 : ℕ) : ZMod 3803909572078746837295094051706948091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3803909572078746837295094051706948091 - 1) / 353 = 10775947796257073193470521392937530 from by norm_num]
      have h2 : (10 : ZMod 3803909572078746837295094051706948091) ^ 10775947796257073193470521392937530 = ((335079560218756949072620392007285377 : ℕ) : ZMod 3803909572078746837295094051706948091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3803909572078746837295094051706948091 - 1) / 797 = 4772784908505328528601121771275970 from by norm_num]
      have h2 : (10 : ZMod 3803909572078746837295094051706948091) ^ 4772784908505328528601121771275970 = ((1949079978632304296829193129571275898 : ℕ) : ZMod 3803909572078746837295094051706948091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr353_20390349929234344504446761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3803909572078746837295094051706948091 - 1) / 20390349929234344504446761 = 186554403690 from by norm_num]
      have h2 : (10 : ZMod 3803909572078746837295094051706948091) ^ 186554403690 = ((2214184545814866539386645549970735903 : ℕ) : ZMod 3803909572078746837295094051706948091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_353 (by norm_num) (by norm_num)

-- Section 2. The class a = 353 mod 706 is impossible.
-- If a is an odd multiple of 353 then 2^353 + 1 divides 2^a + 1, so its prime factor P37 is a simple prime
-- of n; 419 divides P37 + 1, so 419 is a simple prime of n; and 5 divides both 419 + 1 = 420 and 389 + 1 = 390,
-- where 389 is forced by 3^19 + 1 = 4 * 2851 * 101917 and 101917 + 1 = 2 * 131 * 389.  The prime 5 has two sources.
theorem not_odd_mul_353 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    m % (2 * 353) ≠ 353 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro h
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 353) h
  have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
  have e353 : (2 : ℕ) ^ 353 = 2 ^ 176 * 2 ^ 177 := by rw [← pow_add]
  rw [e353] at hd
  have qbig : 3803909572078746837295094051706948091 ∣ 2 ^ 176 * 2 ^ 177 + 1 := ⟨4823455600153457123123528511439005754353486053287558671089866841839923, by norm_num⟩
  have gbig : 3803909572078746837295094051706948091 ∈ P := S2 3803909572078746837295094051706948091 pr353_3803909572078746837295094051706948091 (by norm_num) (hnz (by norm_num)) (qbig.trans hd)
  have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 3803909572078746837295094051706948091 gbig (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 419 g419 389 g389 (by norm_num) (by norm_num)) (by norm_num)

-- Section 3. From a unitary perfect number to the balance equation (as in the main theorems of the parent files).
theorem no_upn_353 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 19)
    (hc : padicValNat 2 n % 706 = 353) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have t1 := not_odd_mul_353 hP E
  rw [ha] at t1
  exact t1 hc

end S7E1052L353

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ hc _ => ?_⟩
  exact (S7E1052L353.no_upn_353 h hiff he hc).elim
