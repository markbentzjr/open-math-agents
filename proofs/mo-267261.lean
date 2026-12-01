import OMAStatements.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hrexp0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hrexp1 : Real.exp (-t) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr ht
  have hgeom := hasSum_geometric_of_lt_one hrexp0 hrexp1
  have hfun : (fun n : ℕ ↦ Real.exp (-((n : ℝ) * t))) =
      fun n : ℕ ↦ Real.exp (-t) ^ n := by
    funext n
    rw [← Real.exp_nat_mul (-t) n]
    congr 1
    ring
  have hsum : HasSum (fun n : ℕ ↦ Real.exp (-((n : ℝ) * t)))
      (1 / (1 - Real.exp (-t))) := by
    rw [hfun]
    simpa [one_div] using hgeom
  have hden1 : 1 - Real.exp (-t) ≠ 0 := by
    exact sub_ne_zero.mpr hrexp1.ne.symm
  have hden2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by
    have harg : -(t / 2) < t / 2 := by linarith
    have hlt : Real.exp (-(t / 2)) < Real.exp (t / 2) := Real.exp_strictMono harg
    exact sub_ne_zero.mpr (ne_of_gt hlt)
  have hmul : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heq2 : 1 / (1 - Real.exp (-t)) =
      Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [div_eq_div_iff hden1 hden2]
    rw [one_mul]
    rw [mul_sub, mul_one, hmul]
  have hsinh : 2 * Real.sinh (t / 2) =
      Real.exp (t / 2) - Real.exp (-(t / 2)) := by
    rw [Real.sinh_eq]
    ring
  have heq23 : Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) =
      Real.exp (t / 2) / (2 * Real.sinh (t / 2)) := by
    rw [hsinh]
  exact ⟨hsum, heq2, heq2.trans heq23⟩
