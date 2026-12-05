import FormalConjectures.ErdosProblems.«1004»
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Totient

open Filter
open scoped Topology

theorem OMA.solution : type_of% @Erdos1004.erdos_1004.variants.le_of_isDistinctTotientRun := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1000] with n hn hlogn K hrun
  let z := (n : ℝ) ^ (1 / 3 : ℝ)
  have hz1 : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hz3 : z ^ 3 = n := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hR : z ≤ ⌈z⌉₊ := Nat.le_ceil z
  obtain ⟨p, hp, hRp, hpR⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈z⌉₊ (Nat.ceil_pos.2 (by linarith)).ne'
  let d := p - 1
  have hd0 : 0 < d := by have := hp.two_le; omega
  have hd1 : z ≤ d := hR.trans (by exact_mod_cast (show ⌈z⌉₊ ≤ d by omega))
  have hd4 : (d : ℝ) ≤ 4 * z := by
    have : (p : ℝ) ≤ 2 * ⌈z⌉₊ := by exact_mod_cast hpR
    have : (d : ℝ) ≤ p := by exact_mod_cast (show d ≤ p by omega)
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ z)]
  let a := d * d
  have ha : 0 < a := Nat.mul_pos hd0 hd0
  let t₀ := n / a + 1
  let t := if p ∣ t₀ then t₀ + 1 else t₀
  have ht : t₀ ≤ t ∧ t ≤ t₀ + 1 := by dsimp [t]; split <;> omega
  have htd : ¬ p ∣ t := by
    dsimp [t]; split
    · exact fun hb => hp.not_dvd_one ((Nat.dvd_add_right ‹_›).1 hb)
    · assumption
  let m := t * d; let u := m * d; let v := m * p
  have hu : n < u := by
    rw [show u = t * a by dsimp [u, m, a]; ring]
    exact (Nat.div_lt_iff_lt_mul ha).1 ((Nat.lt_succ_self _).trans_le ht.1)
  have huv_eq : v = u + m := by
    dsimp [v, u]; rw [show p = d + 1 by have := hp.two_le; omega, mul_add, mul_one]
  have huv : u < v := by have := Nat.mul_pos ((Nat.succ_pos _).trans_le ht.1) hd0; omega
  have htoti : Nat.totient u = Nat.totient v := by
    have hpm : ¬ p ∣ m := fun h => (hp.dvd_mul.1 h).elim htd fun hd => by
      have := Nat.le_of_dvd hd0 hd; omega
    have hm : Nat.totient u = d * Nat.totient m := Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.2 hd0) <| by
      have he := Nat.totient_gcd_mul_totient_mul m d
      rw [Nat.gcd_eq_right ⟨t, mul_comm _ _⟩] at he; linarith
    rw [hm, show v = p * m from mul_comm m p, Nat.totient_mul_of_prime_of_not_dvd hp hpm]
  have hu' : (u : ℝ) ≤ n + 2 * (d : ℝ) ^ 2 := by
    have := Nat.mul_le_mul_right a ht.2
    have := Nat.div_mul_le_self n a
    have : u ≤ n + 2 * d ^ 2 := by dsimp only [t₀, u, m, a] at *; nlinarith
    exact_mod_cast this
  have hm' : (m : ℝ) ≤ z ^ 2 + 2 * d := le_of_mul_le_mul_right (a := (d : ℝ)) (by
    have hdN : (n : ℝ) ≤ z ^ 2 * d := by
      rw [← hz3, pow_succ]; exact mul_le_mul_of_nonneg_left hd1 (sq_nonneg _)
    calc (m : ℝ) * d = u := (Nat.cast_mul m d).symm
      _ ≤ n + 2 * (d : ℝ) ^ 2 := hu'
      _ ≤ (z ^ 2 + 2 * d) * d := by nlinarith only [hdN]) (by exact_mod_cast hd0)
  have hv : (v : ℝ) ≤ n + 41 * z ^ 2 := by
    have : (v : ℝ) = u + m := by exact_mod_cast huv_eq
    nlinarith [mul_le_mul hd4 hd4 (by positivity) (by positivity)]
  have hbound : (K : ℝ) ≤ 41 * z ^ 2 := by
    by_contra! h
    have hnv : v ≤ n + K := by exact_mod_cast (by linarith only [hv, h] : (v : ℝ) ≤ n + K)
    exact huv.ne (hrun ⟨by omega, by omega⟩ ⟨by omega, hnv⟩ htoti)
  refine hbound.trans ?_
  have hn0 : (0 : ℝ) < n := by positivity
  have hy := Real.rpow_le_self_of_one_le (by linarith [show 1000 ≤ Real.log n from hlogn] : 1 ≤ Real.log n) (by norm_num : (1 / 3 : ℝ) ≤ 1)
  refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_rpow hn0,
    Real.log_div hn0.ne' (Real.exp_pos _).ne', Real.log_exp]
  push_cast at *
  linarith [show 1000 ≤ Real.log n from hlogn, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 41)]
