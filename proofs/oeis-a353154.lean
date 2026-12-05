import OMAStatements.S_oeis_a353154
import Mathlib

namespace A353154

open OMA.S_oeis_a353154

theorem tri (j : ℕ) : (2 * j) * (2 * j + 1) / 2 = j * (2 * j + 1) := by
  rw [mul_assoc]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem key (v m : ℕ) (hm : Odd m) : a (2 ^ v * m) = 0 ↔ m < 2 ^ (v + 1) := by
  have hP : 0 < 2 ^ v := by positivity
  unfold a
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    obtain ⟨c, rfl⟩ := hm
    rw [pow_succ] at hlt
    obtain ⟨d, rfl⟩ : ∃ d, c = 2 ^ v + d := ⟨c - 2 ^ v, by omega⟩
    have hn : 2 ^ v * (2 * (2 ^ v + d) + 1) = 2 ^ v * (2 * 2 ^ v + 1) + 2 * 2 ^ v * d := by ring
    have hle : 2 * 2 ^ v ≤ 2 ^ v * (2 * (2 ^ v + d) + 1) := by
      rw [mul_comm 2 (2 ^ v)]
      exact Nat.mul_le_mul_left _ (by omega)
    have hmem : 2 * 2 ^ v ∈ (Finset.Icc 1 (2 ^ v * (2 * (2 ^ v + d) + 1))).filter
        (fun k => Even k ∧ k * (k + 1) / 2 ≤ 2 ^ v * (2 * (2 ^ v + d) + 1)) := by
      rw [Finset.mem_filter, Finset.mem_Icc, tri]
      refine ⟨⟨by omega, hle⟩, even_two_mul _, ?_⟩
      rw [hn]
      exact Nat.le_add_right _ _
    have h0 := h _ hmem
    unfold T at h0
    rw [tri, if_pos] at h0
    · omega
    · refine ⟨by rw [hn]; exact Nat.le_add_right _ _, ?_⟩
      rw [hn, Nat.add_sub_cancel_left]
      exact dvd_mul_right _ _
  · intro hlt k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, -⟩, ⟨j, rfl⟩, -⟩ := hk
    rw [← two_mul] at hk1 ⊢
    unfold T
    rw [if_neg]
    rintro ⟨h1, c, h2⟩
    rw [tri] at h1 h2
    have hn : 2 ^ v * m = j * (2 * j + 1 + 2 * c) := by
      have : 2 ^ v * m = j * (2 * j + 1) + 2 * j * c := by omega
      rw [this]; ring
    have hodd : Odd (2 * j + 1 + 2 * c) := ⟨j + c, by ring⟩
    have hcop : Nat.Coprime (2 ^ v) (2 * j + 1 + 2 * c) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
    have hdvd : 2 ^ v ∣ j := by
      apply hcop.dvd_of_dvd_mul_right
      rw [← hn]
      exact dvd_mul_right _ _
    obtain ⟨e, rfl⟩ := hdvd
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h; omega
      · exact h
    have hm' : m = e * (2 * (2 ^ v * e) + 1 + 2 * c) := by
      apply Nat.eq_of_mul_eq_mul_left hP
      rw [hn]; ring
    have h3 : 2 * (2 ^ v * e) + 1 + 2 * c ≤ m := by
      rw [hm']
      exact Nat.le_mul_of_pos_left _ he
    have h4 : 2 ^ v ≤ 2 ^ v * e := Nat.le_mul_of_pos_right _ he
    rw [pow_succ] at hlt
    omega

theorem oddPart_eq (v m : ℕ) (hm : Odd m) : oddPart (2 ^ v * m) = m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hv : padicValNat 2 (2 ^ v * m) = v := by
    rw [padicValNat.mul (by positivity) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by
        intro h
        exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h))]
    rfl
  unfold oddPart
  rw [hv]
  exact Nat.mul_div_cancel_left _ (by positivity)

theorem pred_iff (v m : ℕ) (hm : Odd m) : m ^ 2 < 2 * (2 ^ v * m) ↔ m < 2 ^ (v + 1) := by
  have hm0 : 0 < m := hm.pos
  have : 2 * (2 ^ v * m) = 2 ^ (v + 1) * m := by ring
  rw [this, sq]
  exact Nat.mul_lt_mul_right hm0

end A353154

theorem OMA.solution : type_of% @OMA.S_oeis_a353154.main := by
  ext n
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
    rw [A353154.oddPart_eq v m hm, A353154.pred_iff v m hm]
    exact ⟨h1, (A353154.key v m hm).mp h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
    rw [A353154.oddPart_eq v m hm, A353154.pred_iff v m hm] at h2
    exact ⟨h1, (A353154.key v m hm).mpr h2⟩
