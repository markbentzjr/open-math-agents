import OMAReductions.R_erdos_451_R1
import Mathlib

theorem OMA.solution : OMA.R_erdos_451_R1.H1 := by
  intro k hk
  have hex : ∃ n, OMA.S_erdos_451.good k n := by
    have hf := Nat.factorial_pos (2 * k)
    refine ⟨(2 * k).factorial * (2 * k + 2), ?_, ?_⟩
    · nlinarith
    · intro p hp hkp hp2 hdvd
      obtain ⟨i, hi, hd⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hdvd
      rw [Finset.mem_Icc] at hi
      have hpn : p ∣ (2 * k).factorial * (2 * k + 2) :=
        Dvd.dvd.mul_right (Nat.dvd_factorial hp.pos hp2.le) _
      have hle : i ≤ (2 * k).factorial * (2 * k + 2) := by nlinarith
      have h3 : p ∣ i := by
        have h4 := Nat.dvd_sub hpn hd
        rwa [Nat.sub_sub_self hle] at h4
      have := Nat.le_of_dvd (by omega) h3
      omega
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩
