import OMAReductions.R_oeis_a243888_R1

open OMA.S_oeis_a243888

theorem OMA.solution : OMA.R_oeis_a243888_R1.H1 := by
  intro n _ _ _ h
  have hr := Nat.mod_modEq n 3
  have hf : f (n % 3) % 3 = f n % 3 :=
    (((hr.pow 2).mul_left 2).add (hr.mul_left 26)).add_right 11
  have hsmall := hf.trans h
  have cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases cases with hr₀ | hr₁ | hr₂
  · norm_num [hr₀, f] at hsmall
  · norm_num [hr₁, f] at hsmall
  · norm_num [hr₂, f] at hsmall
