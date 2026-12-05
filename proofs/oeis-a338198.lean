import OMAStatements.S_oeis_a338198
import Mathlib

open OMA.S_oeis_a338198 Finset

lemma R (m k : ℕ) : ∑ j ∈ range (m + 3), M (m + 2) j * T j k =
    -m * ∑ j ∈ range (m + 2), M (m + 1) j * T j k + T (m + 2) k - T (m + 1) k - 2 * T m k := by
  have : ∑ j ∈ range m, M (m + 2) j * T j k = -m * ∑ j ∈ range m, M (m + 1) j * T j k := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hj)
    simp only [M]
    split_ifs <;> try omega
    simp [show j+t+1+2-j = t+3 by omega, show j+t+1+1-j = t+2 by omega, Nat.factorial_succ, pow_succ]
    ring
  simp only [sum_range_succ, this]
  generalize ∑ j ∈ range m, M (m + 1) j * T j k = S
  simp [M]
  field_simp
  ring

lemma prodMT : ∀ n k : ℕ, ∑ j ∈ range (n + 1), M n j * T j k = if n = k then 1 else 0
  | 0, k | 1, k => by rcases k with _ | _ | k <;> simp [sum_range_succ, M, T]; norm_num
  | m + 2, k => by
    rw [R, prodMT]
    rcases le_or_gt k m with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      simp [T, add_assoc]
      ring
    · simp [T, h.not_ge]
      split_ifs <;> first | omega | (subst_vars; simp <;> ring)

theorem OMA.solution : type_of% @OMA.S_oeis_a338198.main := fun n k => by
  refine ⟨?_, prodMT n k⟩
  have h : (Matrix.of fun i j : Fin (n+k+1) => M i j) * .of (fun i j : Fin (n+k+1) => T i j) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, Matrix.of_apply]
    rw [← prodMT, sum_subset (range_mono i.2), sum_range]
    intro l _ hl
    simp [M] at hl ⊢
    omega
  rw [sum_subset (range_mono (by omega : n + 1 ≤ n + k + 1)), sum_range]
  · simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using Matrix.ext_iff.2 (mul_eq_one_comm.1 h) ⟨n, by omega⟩ ⟨k, by omega⟩
  intro l _ hl
  simp [T] at hl ⊢
  omega
