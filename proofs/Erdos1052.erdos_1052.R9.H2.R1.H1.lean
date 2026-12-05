import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R9.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R9.H2.R1
-- Credit: @Timochouk
-- Write a = v_2(n).  By prod_one_add_inv_eq_two (Erdos1052.erdos_1052.R9),
-- (1 + 2^-a) * prod over the odd prime powers m = q^e of (1 + 1/m) = 2.  The m are distinct, >= 7
-- and 1 mod 6, and there are at most a + 1 of them (card_primeFactors_le), so the product is at
-- most F (a + 1) = prod_{i <= a} (1 + 1/(6 i + 7)): the largest of c such numbers is >= 6 c + 7.
-- For a = 6, a = 8 and 10 <= a <= 48 one checks (1 + 2^-a) * F (a + 1) < 2, so a >= 50.

namespace OMA.Timo1052R9

open Finset

/-- `F c = ∏_{i < c} (1 + 1/(6 i + 7))`. -/
noncomputable def F (c : ℕ) : ℝ := ∏ i ∈ range c, (1 + 1 / ((6 * i + 7 : ℕ) : ℝ))

lemma prod_le_F (S : Finset ℕ) (hS : ∀ p ∈ S, 7 ≤ p ∧ p % 6 = 1) :
    ∏ p ∈ S, (1 + 1 / (p : ℝ)) ≤ F S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [F]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ p ∈ s, 7 ≤ p ∧ p % 6 = 1 := fun p hp => hS p (mem_insert_of_mem hp)
    obtain ⟨ha7, ha6⟩ := hS a (mem_insert_self a s)
    have hcard : s.card ≤ (a - 7) / 6 := by
      have := card_le_card_of_injOn (fun p => (p - 7) / 6) (t := range ((a - 7) / 6))
        (fun p hp => by
          obtain ⟨h7, h6⟩ := hs p hp
          have := hlt p hp
          simp only [coe_range, Set.mem_Iio]
          omega)
        (fun p hp q hq h => by
          simp only at h
          obtain ⟨h7, h6⟩ := hs p hp
          obtain ⟨h7', h6'⟩ := hs q hq
          omega)
      simpa using this
    rw [prod_insert ha, card_insert_of_notMem ha, F, prod_range_succ, mul_comm]
    have hstep : (1 : ℝ) + 1 / (a : ℝ) ≤ 1 + 1 / ((6 * s.card + 7 : ℕ) : ℝ) := by
      have : ((6 * s.card + 7 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega)
      have : 1 / (a : ℝ) ≤ 1 / ((6 * s.card + 7 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) this
      linarith
    have hP : 0 ≤ ∏ p ∈ s, (1 + 1 / (p : ℝ)) := prod_nonneg fun p _ => by positivity
    calc (∏ p ∈ s, (1 + 1 / (p : ℝ))) * (1 + 1 / (a : ℝ))
        ≤ F s.card * (1 + 1 / ((6 * s.card + 7 : ℕ) : ℝ)) :=
          mul_le_mul (ih hs) hstep (by positivity) (by unfold F; positivity)
      _ = (∏ i ∈ range s.card, (1 + 1 / ((6 * i + 7 : ℕ) : ℝ))) *
            (1 + 1 / ((6 * s.card + 7 : ℕ) : ℝ)) := rfl

lemma F_mono : Monotone F := by
  apply monotone_nat_of_le_succ
  intro c
  rw [F, F, prod_range_succ]
  have hP : 0 ≤ ∏ i ∈ range c, (1 + 1 / ((6 * i + 7 : ℕ) : ℝ)) := prod_nonneg fun i _ => by positivity
  have : (1 : ℝ) ≤ 1 + 1 / ((6 * c + 7 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ 1 / ((6 * c + 7 : ℕ) : ℝ) := by positivity
    linarith
  nlinarith

theorem main_lemma (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (h6 : 6 ≤ padicValNat 2 n) (hev : Even (padicValNat 2 n))
    (hq : ∀ q ∈ n.primeFactors.erase 2, 7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1) :
    50 ≤ padicValNat 2 n := by
  by_contra hlt
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn0⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R9.prod_one_add_inv_eq_two hn
  rw [← Finset.mul_prod_erase _ _ h2mem, hfa] at hprod
  set a := padicValNat 2 n with ha
  -- the odd prime powers
  have hinj : Set.InjOn (fun q => q ^ n.factorization q) (n.primeFactors.erase 2 : Set ℕ) := by
    intro q hq' q' hq'' h
    simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hq' hq''
    have hp := Nat.prime_of_mem_primeFactors hq'.1
    have hp' := Nat.prime_of_mem_primeFactors hq''.1
    have he : n.factorization q ≠ 0 :=
      (hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq'.1)).ne'
    have hdq : q ∣ q' ^ n.factorization q' := by
      simp only at h
      rw [← h]
      exact dvd_pow_self q he
    exact (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hdq)
  have hT : ∏ q ∈ n.primeFactors.erase 2, (1 + ((q ^ n.factorization q : ℕ) : ℝ)⁻¹) =
      ∏ m ∈ (n.primeFactors.erase 2).image (fun q => q ^ n.factorization q),
        (1 + 1 / (m : ℝ)) := by
    rw [prod_image hinj]
    simp only [one_div]
  have hcard : ((n.primeFactors.erase 2).image (fun q => q ^ n.factorization q)).card ≤ a + 1 := by
    rw [card_image_of_injOn hinj, card_erase_of_mem h2mem]
    have := OMA.R_Erdos1052_erdos_1052_R9.card_primeFactors_le hn
    omega
  have hbound := prod_le_F ((n.primeFactors.erase 2).image (fun q => q ^ n.factorization q))
    (fun m hm => by
      obtain ⟨q, hq', rfl⟩ := mem_image.mp hm
      exact hq q hq')
  have hFm := F_mono hcard
  have hx : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ)⁻¹ := by positivity
  have key : 2 ≤ (1 + ((2 ^ a : ℕ) : ℝ)⁻¹) * F (a + 1) := by
    rw [← hprod, hT]
    apply mul_le_mul_of_nonneg_left (hbound.trans hFm) (by linarith)
  obtain ⟨k, hk⟩ := hev
  rcases (show a = 6 ∨ a = 8 ∨ 10 ≤ a by omega) with h | h | h
  · rw [h] at key
    norm_num [F, prod_range_succ] at key
  · rw [h] at key
    norm_num [F, prod_range_succ] at key
  · have h49 : F (a + 1) ≤ F 49 := F_mono (by omega)
    have hF49 : F 49 < 19925 / 10000 := by norm_num [F, prod_range_succ]
    have h1024 : ((2 ^ a : ℕ) : ℝ)⁻¹ ≤ 1 / 1024 := by
      have h2 : (2 ^ 10 : ℕ) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
      have h2' : (1024 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast h2
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2'
    have hFpos : 0 ≤ F (a + 1) := by unfold F; positivity
    nlinarith

end OMA.Timo1052R9

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R1.H1 :=
  OMA.Timo1052R9.main_lemma

-- Re-run after the reduction merged upstream.
