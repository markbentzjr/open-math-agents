import OMAStatements.S_mo_325899

open OMA.S_mo_325899

theorem OMA.solution : type_of% @OMA.S_mo_325899.main := by
  constructor
  · intro a b c d
    funext i
    fin_cases i <;>
      simp [transition, mVec, pVec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · let K : Matrix (Fin 5) (Fin 5) ℚ :=
      !![0,0,0,0,0; 1,0,0,0,0; 1,0,0,0,0; 1,2,2,0,0; 1,4,6,12,0]
    have hk : transition - Matrix.diagonal (fun i => transition i i) = K := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    intro x
    have hcalc : K.mulVec x =
        ![0,x 0,x 0,x 0 + 2*x 1 + 2*x 2,x 0 + 4*x 1 + 6*x 2 + 12*x 3] := by
      funext i
      fin_cases i <;> simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
    rw [hk, hcalc]
    constructor
    · intro h
      have h1 : x 0 = 0 := congrFun h (1 : Fin 5)
      have h3 : x 0 + 2*x 1 + 2*x 2 = 0 := congrFun h (3 : Fin 5)
      have h4 : x 0 + 4*x 1 + 6*x 2 + 12*x 3 = 0 := congrFun h (4 : Fin 5)
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h0,h1,h2⟩
      funext i
      fin_cases i <;> simp [h0,h1,h2] <;> ring