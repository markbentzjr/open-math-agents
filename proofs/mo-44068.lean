import OMAStatements.S_mo_44068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Matrix.one_apply]
  · norm_num [pow_two, Matrix.mul_apply]
  · intro n hn
    let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
    change (M ^ (n + 2)) 0 0 = (M ^ (n + 1)) 0 0 + (M ^ n) 0 0
    have hsq : M ^ 2 = M + 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [M, pow_two, Matrix.mul_apply]
    have hpow : M ^ (n + 2) = M ^ (n + 1) + M ^ n := by
      calc
        M ^ (n + 2) = M ^ n * M ^ 2 := by rw [pow_add]
        _ = M ^ n * (M + 1) := by rw [hsq]
        _ = M ^ n * M + M ^ n * 1 := by rw [mul_add]
        _ = M ^ (n + 1) + M ^ n := by rw [← pow_succ, mul_one]
    simpa using congrFun (congrFun hpow 0) 0
