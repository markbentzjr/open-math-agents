import OMAStatements.S_mo_263136
import Mathlib

/-!
# mo-263136: a nonempty subset of the sphere properly contained in its rotated image

AI-assisted (Claude). Credit @timlantin.

Witness: the rotation `M` about the z-axis with cos = 3/5, sin = 4/5, the point
`x0 = (1,0,0)`, `A` = the forward orbit `{M^n x0 : n ≥ 0}` and `R = Mᵀ = M⁻¹`.
Then `R (M^(n+1) x0) = M^n x0`, so `A ⊆ R(A)`, while `R x0 ∈ R(A)` is not in `A`:
otherwise `M^(n+1) x0 = x0`, but `5^(n+1) M^(n+1) x0 = (a, b, 0)` with integers
`a ≡ 3`, `b ≡ 4 (mod 5)`, contradicting `a = 5^(n+1)`.
-/

namespace OMA.P263136

/-- Integer numerators of `5^n M^n x0`. -/
def ab : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (3 * (ab n).1 - 4 * (ab n).2, 4 * (ab n).1 + 3 * (ab n).2)

lemma ab_sq (n : ℕ) : (ab n).1 ^ 2 + (ab n).2 ^ 2 = (5 ^ n) ^ 2 := by
  induction n with
  | zero => simp [ab]
  | succ n ih =>
    simp only [ab, pow_succ]
    linear_combination 25 * ih

lemma ab_mod (n : ℕ) : (ab (n + 1)).1 % 5 = 3 ∧ (ab (n + 1)).2 % 5 = 4 := by
  induction n with
  | zero => simp [ab]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [ab]
    constructor <;> omega

/-- The orbit point `M^n x0`. -/
noncomputable def P (n : ℕ) : Fin 3 → ℝ :=
  ![((ab n).1 : ℝ) / 5 ^ n, ((ab n).2 : ℝ) / 5 ^ n, 0]

/-- The inverse rotation. -/
noncomputable def R : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 5, 4 / 5, 0; -4 / 5, 3 / 5, 0; 0, 0, 1]

lemma R_mulVec (v : Fin 3 → ℝ) :
    R.mulVec v = ![3 / 5 * v 0 + 4 / 5 * v 1, -4 / 5 * v 0 + 3 / 5 * v 1, v 2] := by
  ext i
  fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma R_P (n : ℕ) : R.mulVec (P (n + 1)) = P n := by
  rw [R_mulVec]
  have h5 : (5 : ℝ) ^ n ≠ 0 := by positivity
  ext i
  fin_cases i
  · simp [P, ab, pow_succ]; field_simp; ring
  · simp [P, ab, pow_succ]; field_simp; ring
  · simp [P]

lemma not_mem (n : ℕ) : P n ≠ R.mulVec (P 0) := by
  intro h
  have h5 : (5 : ℝ) ^ n ≠ 0 := by positivity
  rw [R_mulVec] at h
  have h0 : ((ab n).1 : ℝ) / 5 ^ n = 3 / 5 := by
    have := congrFun h 0
    simpa [P, ab] using this
  have h1 : ((ab n).2 : ℝ) / 5 ^ n = -4 / 5 := by
    have := congrFun h 1
    simpa [P, ab] using this
  rw [div_eq_iff h5] at h0 h1
  have key : (((ab (n + 1)).1 : ℤ) : ℝ) = ((5 ^ (n + 1) : ℤ) : ℝ) := by
    simp only [ab]
    push_cast
    rw [h0, h1, pow_succ]
    ring
  have key' : (ab (n + 1)).1 = 5 ^ (n + 1) := by exact_mod_cast key
  have hm := (ab_mod n).1
  rw [key', pow_succ] at hm
  omega

end OMA.P263136

open OMA.P263136 in
theorem OMA.solution : type_of% @OMA.S_mo_263136.main := by
  refine ⟨Set.range P, R, ⟨P 0, 0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨n, rfl⟩
    have h5 : (5 : ℝ) ^ n ≠ 0 := by positivity
    have h : (((ab n).1 : ℤ) : ℝ) ^ 2 + ((ab n).2 : ℝ) ^ 2 = (5 ^ n) ^ 2 := by
      exact_mod_cast ab_sq n
    simp only [Fin.sum_univ_three, P, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp
    field_simp
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [Matrix.det_fin_three, R]
    norm_num
  · rw [Set.ssubset_def]
    constructor
    · rintro x ⟨n, rfl⟩
      exact ⟨P (n + 1), ⟨n + 1, rfl⟩, R_P n⟩
    · intro h
      obtain ⟨n, hn⟩ := h ⟨P 0, ⟨0, rfl⟩, rfl⟩
      exact not_mem n hn
