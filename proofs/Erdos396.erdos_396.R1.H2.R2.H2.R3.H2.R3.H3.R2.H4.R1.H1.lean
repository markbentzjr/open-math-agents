import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R2.H4.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R2.H4.R1
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): Kummer-type helper lemmas. -/

private lemma od_divdiff (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  have hP : 0 < p ^ j := pow_pos hp j
  have hr := Nat.mod_lt n hP
  have h2n : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have hn := (Nat.mod_add_div n (p ^ j)).symm
    conv_lhs => rw [hn]
    ring
  rw [h2n, Nat.add_mul_div_left _ _ hP]
  clear h2n
  generalize n % p ^ j = r at *
  generalize n / p ^ j = q at *
  generalize p ^ j = P at *
  split_ifs with h
  · rw [Nat.div_eq_of_lt_le (by omega : 1 * P ≤ 2 * r) (by omega : 2 * r < (1 + 1) * P)]; omega
  · rw [Nat.div_eq_of_lt (by omega : 2 * r < P)]; omega

private lemma od_kumdvd (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (hle : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  have hn2 : p ^ j ≤ 2 * n := hle.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
  have hjlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hn2
  have hf := @Nat.factorization_choose' p n n (Nat.log p (2 * n) + 1) hp
    (by rw [← two_mul]; exact Nat.lt_succ_self _)
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, Nat.lt_succ_of_le hjlog⟩,
      by rw [← two_mul]; exact hle⟩
  have hpos : 0 < (Nat.centralBinom n).factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hf]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  exact Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hpos)

theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1.H1
  intro p n j hp
  exact od_divdiff p n j hp

end ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1.H1 := ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1_H1.leaf
