import OMAStatements.S_mo_54589
import Mathlib

open OMA.S_mo_54589

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54589.main) := by
  intro claim
  let c : ℝ := Real.sqrt 2 / 2
  have hc : c^2 = 1/2 := by norm_num [c, div_pow]
  have hne : c ≠ 0 := by rintro h; simp [h] at hc
  let u : Fin 1 → Fin 2 → ℝ := fun _ _ => c
  let f : Fin 1 → ℝ → ℝ := fun _ t => (2*t^2-1)^2
  let g : Fin 2 → ℝ → ℝ := fun i t => if i = 0 then 4*t^2*(1-t^2) else 0
  have hi : LinearIndependent ℝ u := linearIndependent_unique_iff.2 fun h => hne (congrFun h 0)
  have hu (i : Fin 1) : ∑ j, (u i j)^2 = 1 := by
    simp [u, Fin.sum_univ_two, hc] <;> norm_num
  have hs (i : Fin 1) : ∃ j l, j ≠ l ∧ u i j ≠ 0 ∧ u i l ≠ 0 :=
    ⟨0, 1, by decide, hne, hne⟩
  have eqn (x : Fin 2 → ℝ) (hx : (∑ j, (x j)^2) = 1) :
      (∑ i, f i (∑ j, u i j * x j)) = ∑ j, g j (x j) := by
    simp [Fin.sum_univ_two] at hx
    simp [Fin.sum_univ_two, f, u, g]
    rw [show 2*(c*x 0+c*x 1)^2-1 = 2*x 0*x 1 by
      rw [show 2*(c*x 0+c*x 1)^2-1 = 2*c^2*(x 0+x 1)^2-1 by ring, hc]; nlinarith]
    linear_combination 4 * (x 0)^2 * hx
  obtain ⟨a, b, d, hd⟩ := (claim 1 2 (by decide) (by decide) u f g hi hu hs eqn).1 0
  have := hd 0 (by norm_num)
  have := hd 1 (by norm_num)
  have := hd (-1) (by norm_num)
  have := hd (1/2) (by norm_num)
  norm_num [f] at *
  linarith
