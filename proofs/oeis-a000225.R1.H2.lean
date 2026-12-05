import OMAReductions.R_oeis_a000225_R1
import Mathlib

-- Step oeis-a000225.R1.H2: hypothesis H2 of reduction oeis-a000225.R1
-- Credit: @ehsanmok

/-!
For m = 2^n - 1 with n >= 3 and 0 <= j < k <= m, write k - j = 2^t * u with u odd. Then t < n,
the Fermat number F_t = 2^(2^t) + 1 divides 2^(2^n) - 1 (product formula for Fermat numbers) and
2^j + 2^k = 2^j * ((2^(2^t))^u + 1), hence it divides 2^(2^n) - 2^j - 2^k - 1, which exceeds F_t.
-/

namespace OMA.Step_oeis_a000225_R1_H2

theorem fermat_dvd_mersenne {t n : ℕ} (h : t < n) : 2 ^ (2 ^ t) + 1 ∣ 2 ^ (2 ^ n) - 1 := by
  have h1 : Nat.fermatNumber t ∣ ∏ k ∈ Finset.range n, Nat.fermatNumber k :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr h)
  rw [Nat.prod_fermatNumber] at h1
  have h2 : Nat.fermatNumber n - 2 = 2 ^ (2 ^ n) - 1 := by
    unfold Nat.fermatNumber; omega
  rw [h2] at h1
  exact h1

theorem fermat_dvd_sum {t u j : ℕ} (hu : Odd u) :
    2 ^ (2 ^ t) + 1 ∣ 2 ^ j + 2 ^ (j + 2 ^ t * u) := by
  have h1 : 2 ^ (2 ^ t) + 1 ∣ (2 ^ (2 ^ t)) ^ u + 1 ^ u := hu.nat_add_dvd_pow_add_pow _ _
  rw [one_pow, ← pow_mul] at h1
  have h2 : 2 ^ j + 2 ^ (j + 2 ^ t * u) = 2 ^ j * (2 ^ (2 ^ t * u) + 1) := by
    rw [pow_add]; ring
  rw [h2]
  exact Dvd.dvd.mul_left h1 _

theorem main_proof : OMA.R_oeis_a000225_R1.H2 := by
  intro n hn j k hjk hk
  have hM : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  rw [hM]
  intro hp
  obtain ⟨t, u, hu, hd⟩ := Nat.exists_eq_two_pow_mul_odd (n := k - j) (by omega)
  have hk' : k = j + 2 ^ t * u := by omega
  have hu1 : 1 ≤ u := hu.pos
  have ht : 2 ^ t < 2 ^ n := by
    have : 2 ^ t ≤ 2 ^ t * u := Nat.le_mul_of_pos_right _ hu1
    omega
  have htn : t < n := (Nat.pow_lt_pow_iff_right (by norm_num)).mp ht
  have hd1 := fermat_dvd_mersenne htn
  have hd2 : 2 ^ (2 ^ t) + 1 ∣ 2 ^ j + 2 ^ k := by rw [hk']; exact fermat_dvd_sum hu
  have hab : 2 * 2 ^ j ≤ 2 ^ k := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hjk
  have hbP : 2 * 2 ^ k ≤ 2 ^ (2 ^ n) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hyy : 2 ^ (2 ^ n') * 2 ^ (2 ^ n') = 2 ^ (2 ^ (n' + 1)) := by
    rw [← pow_add, pow_succ]; ring_nf
  have h4 : 4 ≤ 2 ^ n' := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n' := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hy16 : 16 ≤ 2 ^ (2 ^ n') := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 ^ n') := Nat.pow_le_pow_right (by norm_num) h4
  have hxy : 2 ^ (2 ^ t) ≤ 2 ^ (2 ^ n') :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hx1 : 1 ≤ 2 ^ (2 ^ t) := Nat.one_le_two_pow
  have hP16 : 16 * 2 ^ (2 ^ n') ≤ 2 ^ (2 ^ (n' + 1)) := by
    rw [← hyy]; exact Nat.mul_le_mul_right _ hy16
  have hdvd : 2 ^ (2 ^ t) + 1 ∣ 2 ^ (2 ^ (n' + 1)) - 2 ^ j - 2 ^ k - 1 := by
    have he : 2 ^ (2 ^ (n' + 1)) - 2 ^ j - 2 ^ k - 1
        = (2 ^ (2 ^ (n' + 1)) - 1) - (2 ^ j + 2 ^ k) := by omega
    rw [he]
    exact Nat.dvd_sub hd1 hd2
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · omega

end OMA.Step_oeis_a000225_R1_H2

theorem OMA.solution : OMA.R_oeis_a000225_R1.H2 :=
  OMA.Step_oeis_a000225_R1_H2.main_proof
