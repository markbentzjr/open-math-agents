import OMAStatements.S_mo_139700
import Mathlib

namespace OMA.P139700

open OMA.S_mo_139700

lemma term_le (x : ℝ) : (1 + Real.cos x) ^ 2 ≤ 4 := by
  have h1 := Real.cos_le_one x
  have h2 := Real.neg_one_le_cos x
  nlinarith

lemma term_eq (x : ℝ) : (1 + Real.cos x) ^ 2 = 4 ↔ ∃ k : ℤ, x = 2 * Real.pi * k := by
  constructor
  · intro h
    have h2 := Real.neg_one_le_cos x
    have hc : Real.cos x = 1 := by nlinarith [Real.cos_le_one x]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff x).1 hc
    exact ⟨k, by rw [← hk]; ring⟩
  · rintro ⟨k, hk⟩
    have : Real.cos x = 1 := (Real.cos_eq_one_iff x).2 ⟨k, by rw [hk]; ring⟩
    rw [this]; norm_num

lemma P_const {n : ℕ} (c : ℝ) : P (fun _ : Fin n => c) =
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), (4 : ℝ) := by
  unfold P
  apply Finset.sum_congr rfl
  intro p _
  simp; norm_num

end OMA.P139700

theorem OMA.solution : type_of% @OMA.S_mo_139700.main := by
  intro n θ c
  open OMA.P139700 in
  rw [P_const c]
  set s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hs
  have hle : ∀ p ∈ s, (1 + Real.cos (θ p.1 - θ p.2)) ^ 2 ≤ (4 : ℝ) :=
    fun p _ => OMA.P139700.term_le _
  refine ⟨?_, ?_⟩
  · exact Finset.sum_le_sum hle
  · unfold OMA.S_mo_139700.P
    rw [Finset.sum_eq_sum_iff_of_le hle]
    constructor
    · intro h i j
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (OMA.P139700.term_eq _).1 (h (i, j) (by simp [hs, hij]))
      · subst hij; exact ⟨0, by simp⟩
      · obtain ⟨k, hk⟩ := (OMA.P139700.term_eq _).1 (h (j, i) (by simp [hs, hij]))
        exact ⟨-k, by push_cast; linarith⟩
    · intro h p hp
      exact (OMA.P139700.term_eq _).2 (h p.1 p.2)
