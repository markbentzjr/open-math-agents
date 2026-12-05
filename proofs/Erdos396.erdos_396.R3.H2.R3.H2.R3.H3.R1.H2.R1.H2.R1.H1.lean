import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1
-- Credit: @futurum-dev
-- Shortening: @AlfredMelson. Cancel the positive gcd directly in a divisibility
-- relation instead of introducing a cofactor and reconstructing the lcm.

/-! Put K = (k+1)! and G = gcd(n - i, K). Since K | n + 1, G divides i + 1,
so i! (k-i)! G divides K. Multiply by n - i, use G * lcm(n - i, K) = (n - i) * K,
and cancel G > 0 from the resulting divisibility by G * m. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro k n m hkn hK hnm hall i hi
  let K := (k + 1).factorial
  have hKpos : 0 < K := Nat.factorial_pos _
  let G := Nat.gcd (n - i) K
  have hG1 : G ∣ n - i := Nat.gcd_dvd_left _ _
  have hG2 : G ∣ K := Nat.gcd_dvd_right _ _
  have hGi : G ∣ i + 1 := by
    have h2 : G ∣ (n - i) + (i + 1) := by
      rw [show n - i + (i + 1) = n + 1 by omega]
      exact dvd_trans hG2 hK
    exact (Nat.dvd_add_right hG1).mp h2
  have hF : i.factorial * (k - i).factorial * (i + 1) ∣ K := by
    have h := Nat.factorial_mul_factorial_dvd_factorial (show i + 1 ≤ k + 1 by omega)
    rw [show k + 1 - (i + 1) = k - i by omega, Nat.factorial_succ i] at h
    calc i.factorial * (k - i).factorial * (i + 1)
        = (i + 1) * i.factorial * (k - i).factorial := by ring
      _ ∣ K := h
  have hFG := dvd_trans (mul_dvd_mul_left (i.factorial * (k - i).factorial) hGi) hF
  have hlcm : Nat.lcm (n - i) K ∣ m := Nat.lcm_dvd (hall i hi) (dvd_trans hK hnm)
  have hgl : G * Nat.lcm (n - i) K = (n - i) * K := Nat.gcd_mul_lcm _ _
  have hGpos : 0 < G := Nat.pos_of_dvd_of_pos hG2 hKpos
  have hmul := (Nat.mul_dvd_mul_left (n - i) hFG).trans
    (hgl ▸ Nat.mul_dvd_mul_left G hlcm)
  apply (Nat.mul_dvd_mul_iff_left hGpos).mp
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul
