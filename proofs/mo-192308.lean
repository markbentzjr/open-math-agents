import OMAStatements.S_mo_192308
import Mathlib

open OMA.S_mo_192308

theorem OMA.solution : type_of% @OMA.S_mo_192308.main := by
  intro p _ hp2 s
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp2
  have hk : (p - 1) / 2 = p / 2 := by omega
  have hpos : 0 < p / 2 := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  have h01 : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    have := (Fact.out : p.Prime).two_le
    omega
  have h0 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h0' : (0 : ZMod p) ≠ -1 := by
    intro h
    have : (1 : ZMod p) = 0 := by linear_combination h
    exact one_ne_zero this
  constructor
  · rw [Finset.card_eq_one]
    refine ⟨s, ?_⟩
    ext x
    simp [hk, hpos.ne', sub_eq_zero]
  · have : Finset.univ.image (fun x : ZMod p => (x - s) ^ ((p - 1) / 2)) = {0, 1, -1} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x - s = 0
        · left; rw [hx, hk]; exact zero_pow hpos.ne'
        · right; rw [hk]; exact ZMod.pow_div_two_eq_neg_one_or_one p hx
      · rintro (rfl | rfl | rfl)
        · exact ⟨s, by rw [sub_self, hk]; exact zero_pow hpos.ne'⟩
        · exact ⟨s + 1, by simp [hk]⟩
        · obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
          have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
          refine ⟨s + a, ?_⟩
          rw [add_sub_cancel_left, hk]
          rcases ZMod.pow_div_two_eq_neg_one_or_one p ha0 with h | h
          · exact absurd ((ZMod.euler_criterion p ha0).2 h) ha
          · exact h
    rw [this, Finset.card_insert_of_notMem, Finset.card_pair h01]
    simp [h0, h0']
