import OMAStatements.S_mo_51132
import Mathlib

namespace OMA.S_mo_51132.Aux

lemma pair (P c i : ℕ) (hi : 0 < i) (hic : i < c)
    (hc : Nat.Coprime P c) :
    i * P / c + ((c - i) * P) / c = P - 1 := by
  have hcpos : 0 < c := by omega
  have hnd : ¬ c ∣ i * P := by
    intro h
    have h2 : c ∣ i := hc.symm.dvd_of_dvd_mul_right h
    exact absurd (Nat.le_of_dvd hi h2) (by omega)
  have hr : 0 < i * P % c := by
    rcases Nat.eq_zero_or_pos (i * P % c) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnd
    · exact h
  have h1 := Nat.div_add_mod (i * P) c
  have hlt := Nat.mod_lt (i * P) hcpos
  have hsum : (c - i) * P + i * P = c * P := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hic.le]
  generalize i * P / c = a at *
  generalize i * P % c = r at *
  generalize hX : (c - i) * P = X at *
  have hlt2 : c * a < c * P := by omega
  have haP : a < P := Nat.lt_of_mul_lt_mul_left hlt2
  have e1 : c * (P - a - 1) = c * P - c * a - c := by
    rw [Nat.sub_sub, Nat.mul_sub, Nat.mul_add, Nat.mul_one]; omega
  have e2 : X / c = P - a - 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  omega

end OMA.S_mo_51132.Aux

open OMA.S_mo_51132

theorem OMA.solution : type_of% @OMA.S_mo_51132.main := by
  intro P Q hP hQ hc
  obtain ⟨m, rfl⟩ : ∃ m, Q = m + 1 := ⟨Q - 1, by omega⟩
  have h1 : ∑ i ∈ Finset.range (m + 1), (i * P) / (m + 1)
      = ∑ j ∈ Finset.range m, ((j + 1) * P) / (m + 1) := by
    rw [Finset.sum_range_succ']; simp
  have h2 : ∑ j ∈ Finset.range m, ((j + 1) * P) / (m + 1)
      = ∑ j ∈ Finset.range m, ((m - 1 - j + 1) * P) / (m + 1) :=
    (Finset.sum_range_reflect (fun j => ((j + 1) * P) / (m + 1)) m).symm
  have h3 : 2 * ∑ j ∈ Finset.range m, ((j + 1) * P) / (m + 1) = ∑ j ∈ Finset.range m, (P - 1) := by
    rw [two_mul]
    nth_rewrite 2 [h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have := Aux.pair P (m + 1) (j + 1) (by omega) (by omega) hc
    have e : m + 1 - (j + 1) = m - 1 - j + 1 := by omega
    rw [e] at this
    exact this
  rw [h1, h3]; simp [Nat.mul_comm]
