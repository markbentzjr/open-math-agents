import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H2_R1
import Mathlib

namespace OMA.Fable

theorem mod_of_dvd_add (m j p r s : ℕ) (hp : 2 ≤ p) (hj : 0 < j) (hjp : 2 * j ≤ p)
    (hd : p ^ r ∣ m + j) (hs1 : 1 ≤ s) (hsr : s ≤ r) : p ^ s ≤ 2 * (m % p ^ s) := by
  have hps : p ≤ p ^ s := Nat.le_self_pow (by omega) p
  obtain ⟨c, hc⟩ := (pow_dvd_pow p hsr).trans hd
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := by
    rcases c with _ | c'
    · rw [Nat.mul_zero] at hc
      omega
    · exact ⟨c', rfl⟩
  have hn : m = p ^ s * c' + (p ^ s - j) := by
    rw [Nat.mul_succ] at hc
    omega
  have hmod : m % p ^ s = p ^ s - j := by
    rw [hn, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  omega

theorem desc_central (m : ℕ) : ∀ L : ℕ, (m + L).descFactorial L * (m + L).centralBinom =
    2 ^ L * (∏ i ∈ Finset.range L, (2 * (m + i) + 1)) * m.centralBinom := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    show (m + L + 1).descFactorial (L + 1) * (m + L + 1).centralBinom =
      2 ^ (L + 1) * (∏ i ∈ Finset.range (L + 1), (2 * (m + i) + 1)) * m.centralBinom
    have h2 : (m + L + 1) * (m + L + 1).centralBinom =
        2 * (2 * (m + L) + 1) * (m + L).centralBinom := Nat.succ_mul_centralBinom_succ (m + L)
    rw [Nat.succ_descFactorial_succ, Finset.prod_range_succ, pow_succ]
    calc (m + L + 1) * (m + L).descFactorial L * (m + L + 1).centralBinom
        = (m + L).descFactorial L * ((m + L + 1) * (m + L + 1).centralBinom) := by ring
      _ = (m + L).descFactorial L * (2 * (2 * (m + L) + 1) * (m + L).centralBinom) := by rw [h2]
      _ = 2 * (2 * (m + L) + 1) * ((m + L).descFactorial L * (m + L).centralBinom) := by ring
      _ = 2 * (2 * (m + L) + 1) *
          (2 ^ L * (∏ i ∈ Finset.range L, (2 * (m + i) + 1)) * m.centralBinom) := by rw [ih]
      _ = 2 ^ L * 2 * ((∏ i ∈ Finset.range L, (2 * (m + i) + 1)) * (2 * (m + L) + 1)) *
          m.centralBinom := by ring

theorem pow_le_mod (p n L j : ℕ) (hp : 2 ≤ p) (hL : p ^ L ∣ n + 1) (h1 : 1 ≤ j) (h2 : j ≤ L) :
    p ^ j ≤ 2 * (n % p ^ j) := by
  have hpos : 0 < p ^ j := Nat.pow_pos (by omega)
  have h3 : 2 ≤ p ^ j := le_trans hp (Nat.le_self_pow (by omega) p)
  obtain ⟨c, hc⟩ := (pow_dvd_pow p h2).trans hL
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := by
    rcases c with _ | c'
    · simp at hc
    · exact ⟨c', rfl⟩
  have hn : n = p ^ j * c' + (p ^ j - 1) := by
    rw [Nat.mul_succ] at hc
    omega
  have hmod : n % p ^ j = p ^ j - 1 := by
    rw [hn, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  omega

theorem le_of_dvd_succ (p n L j : ℕ) (hp : 2 ≤ p) (hn : 0 < n) (hL : p ^ L ∣ n + 1)
    (hj : j ≤ L) : j ≤ n := by
  have h1 : p ^ L ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hL
  have h2 : p ^ j ≤ p ^ L := Nat.pow_le_pow_right (by omega) hj
  have h3 : j < p ^ j := Nat.lt_pow_self (by omega)
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H2_R1.H2 := by
  intro p n L j hp hn hL hj hjL
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, ?_⟩,
    OMA.Fable.pow_le_mod p n L j hp.two_le hL hj hjL⟩
  have h3 := OMA.Fable.le_of_dvd_succ p n L j hp.two_le hn hL hjL
  omega
