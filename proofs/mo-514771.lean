import OMAStatements.S_mo_514771

open Matrix OMA.S_mo_514771

private lemma rank_outer {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℂ) (v : β → ℂ) (hw : w ≠ 0) (hv : v ≠ 0) :
    (Matrix.vecMulVec w v).rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le w v)
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let C := (Matrix.vecMulVec w v).submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hdet : C.det ≠ 0 := by
    simpa [C, Matrix.det_fin_one, Matrix.vecMulVec_apply] using mul_ne_zero hi hj
  have hr : C.rank = 1 := by simpa using Matrix.rank_of_det_ne_zero hdet
  rw [← hr]
  exact Matrix.rank_submatrix_le _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_514771.main := by
  let e : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
  let A : Family :=
    { toFun := fun p => Matrix.vecMulVec e p
      map_add' := by intro p q; ext i j; simp [Matrix.vecMulVec_apply, mul_add]
      map_smul' := by intro c p; ext i j; simp [Matrix.vecMulVec_apply, mul_left_comm] }
  let B : Family :=
    { toFun := fun p => Matrix.vecMulVec p e
      map_add' := by intro p q; ext i j; simp [Matrix.vecMulVec_apply, add_mul]
      map_smul' := by intro c p; ext i j; simp [Matrix.vecMulVec_apply, mul_assoc] }
  have he : e ≠ 0 := by
    intro hz
    have h := congrFun hz 0
    simp [e] at h
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j => if i = 0 then some j else none, ?_, ?_, ?_⟩
    · intro p i j
      change e i * p j = _
      by_cases hi : i = 0 <;> simp [e, hi]
    · intro i j j' r
      by_cases hi : i = 0 <;> simp [hi] <;> aesop
    · intro i i' j r
      by_cases hi : i = 0 <;> by_cases hi' : i' = 0 <;> simp [hi, hi', *]
  · refine ⟨fun i j => if j = 0 then some i else none, ?_, ?_, ?_⟩
    · intro p i j
      change p i * e j = _
      by_cases hj : j = 0 <;> simp [e, hj]
    · intro i j j' r
      by_cases hj : j = 0 <;> by_cases hj' : j' = 0 <;> simp [hj, hj', *]
    · intro i i' j r
      by_cases hj : j = 0 <;> simp [hj] <;> aesop
  · intro p hp
    exact ⟨rank_outer e p he hp, rank_outer p e hp he⟩
  · intro p q hpq
    have hp : p ≠ 0 := by
      intro hz
      simp [hz] at hpq
    constructor
    · have hA : Matrix.fromCols (A p) (A q) = Matrix.vecMulVec e (Sum.elim p q) := by
        ext i j
        cases j <;> rfl
      rw [hA]
      apply rank_outer e _ he
      intro hz
      apply hp
      funext i
      exact congrFun hz (Sum.inl i)
    · let M := Matrix.fromCols (B p) (B q)
      let col : Fin 2 → Fin 2 ⊕ Fin 2 :=
        fun j => if j = 0 then Sum.inl 0 else Sum.inr 0
      let C := M.submatrix id col
      have hC : C.det = p 0 * q 1 - p 1 * q 0 := by
        rw [Matrix.det_fin_two]
        simp [C, M, col, B, e, Matrix.vecMulVec_apply, mul_comm]
      have hr : C.rank = 2 := by
        have hn : C.det ≠ 0 := hC ▸ hpq
        simpa using Matrix.rank_of_det_ne_zero hn
      have hlow : 2 ≤ M.rank := by
        calc
          2 = C.rank := hr.symm
          _ ≤ M.rank := Matrix.rank_submatrix_le M id col
      have hhigh : M.rank ≤ 2 := by simpa using Matrix.rank_le_card_height M
      exact le_antisymm hhigh hlow
