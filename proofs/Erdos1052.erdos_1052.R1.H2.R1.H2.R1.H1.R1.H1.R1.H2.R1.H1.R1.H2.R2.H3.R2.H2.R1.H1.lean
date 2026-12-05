import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H3.R2.H2.R1.H1: writing z = 3t+1, only nine t in the window have 3t+2 dividing the modulus (kernel check in eight chunks), and for each either z or 2z-1 is composite

namespace OMA.P_Erdos1052_window

-- Writing z = 3 t + 1: the only t in the range with 3 t + 2 dividing the modulus are the nine listed ones (checked in eight chunks).
theorem chunk0 : ∀ i < 1000, (2^16*3*5*7*19*31*223*607*3967*8191*19423) % (3 * (13750 + i) + 2) = 0 →
    13750 + i ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ) := by
  decide +kernel

theorem chunk1 : ∀ i < 1000, (2^16*3*5*7*19*31*223*607*3967*8191*19423) % (3 * (14750 + i) + 2) = 0 →
    14750 + i ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ) := by
  decide +kernel

theorem chunk2 : ∀ i < 1000, (2^16*3*5*7*19*31*223*607*3967*8191*19423) % (3 * (15750 + i) + 2) = 0 →
    15750 + i ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ) := by
  decide +kernel

theorem chunk3 : ∀ i < 1000, (2^16*3*5*7*19*31*223*607*3967*8191*19423) % (3 * (16750 + i) + 2) = 0 →
    16750 + i ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ) := by
  decide +kernel

theorem chunk4 : ∀ i < 1000, (2^16*3*5*7*19*31*223*607*3967*8191*19423) % (3 * (17750 + i) + 2) = 0 →
    17750 + i ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ) := by
  decide +kernel

theorem chunk5 : ∀ i < 1000, (2^16*3*5*7*19*31*223*607*3967*8191*19423) % (3 * (18750 + i) + 2) = 0 →
    18750 + i ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ) := by
  decide +kernel

theorem chunk6 : ∀ i < 1000, (2^16*3*5*7*19*31*223*607*3967*8191*19423) % (3 * (19750 + i) + 2) = 0 →
    19750 + i ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ) := by
  decide +kernel

theorem chunk7 : ∀ i < 408, (2^16*3*5*7*19*31*223*607*3967*8191*19423) % (3 * (20750 + i) + 2) = 0 →
    20750 + i ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ) := by
  decide +kernel

theorem step : ∀ z : ℕ, z.Prime → 41249≤z → z≤63472 → z%3=1 → (2*z-1).Prime → ¬ z+1 ∣ 2^16*3*5*7*19*31*223*607*3967*8191*19423 := by
  intro z hz h1 h2 h3 hq hd
  obtain ⟨t, rfl⟩ : ∃ t, z = 3 * t + 1 := ⟨z / 3, by omega⟩
  have hm : (2^16*3*5*7*19*31*223*607*3967*8191*19423) % (3 * t + 2) = 0 := Nat.mod_eq_zero_of_dvd hd
  have use : ∀ a m, (∀ i < m, (2^16*3*5*7*19*31*223*607*3967*8191*19423) % (3 * (a + i) + 2) = 0 → a + i ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ)) →
      a ≤ t → t < a + m → t ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ) := by
    intro a m hc hlo hhi
    have e : a + (t - a) = t := by omega
    have h := hc (t - a) (by omega) (by rw [e]; exact hm)
    rw [e] at h
    exact h
  have ht : t ∈ ({14186, 15706, 16186, 16650, 18434, 18512, 19114, 19221, 19772} : Finset ℕ) := by
    by_cases c0 : t < 14750
    · exact use 13750 1000 chunk0 (by omega) (by omega)
    by_cases c1 : t < 15750
    · exact use 14750 1000 chunk1 (by omega) (by omega)
    by_cases c2 : t < 16750
    · exact use 15750 1000 chunk2 (by omega) (by omega)
    by_cases c3 : t < 17750
    · exact use 16750 1000 chunk3 (by omega) (by omega)
    by_cases c4 : t < 18750
    · exact use 17750 1000 chunk4 (by omega) (by omega)
    by_cases c5 : t < 19750
    · exact use 18750 1000 chunk5 (by omega) (by omega)
    by_cases c6 : t < 20750
    · exact use 19750 1000 chunk6 (by omega) (by omega)
    exact use 20750 408 chunk7 (by omega) (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (exfalso; revert hz; norm_num; done) | (exfalso; revert hq; norm_num; done)

end OMA.P_Erdos1052_window

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H2_R1.H1 :=
  OMA.P_Erdos1052_window.step
