import OMAStatements.S_mo_120980

private noncomputable def E (i j : Fin 6) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

private lemma E_mul (i j k l : Fin 6) :
    E i j * E k l = if j = k then E i l else 0 := by
  ext r c
  simp only [E, Matrix.mul_apply, Matrix.of_apply]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single j]
    · by_cases hri : r = i <;> by_cases hcl : c = l <;> simp [hri, hcl]
    · intro m _ hm
      simp [hm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · simp only [Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hmj : m = j
    · subst hmj
      simp [hjk]
    · simp [hmj]

private noncomputable def A_mat : Matrix (Fin 6) (Fin 6) ℂ :=
  E 0 1 + E 1 3 + E 2 5 + E 4 0

private noncomputable def B_mat : Matrix (Fin 6) (Fin 6) ℂ :=
  E 0 2 + E 1 4 + E 3 5 + E 5 0

private lemma E_mat_basis (M : Matrix (Fin 6) (Fin 6) ℂ) :
    M = ∑ i : Fin 6, ∑ j : Fin 6, M i j • E i j := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [hi.symm]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private lemma adjoin_AB_eq_top :
    Algebra.adjoin ℂ ({A_mat, B_mat} : Set (Matrix (Fin 6) (Fin 6) ℂ)) = ⊤ := by
  set S := Algebra.adjoin ℂ ({A_mat, B_mat} : Set (Matrix (Fin 6) (Fin 6) ℂ))
  have hA : A_mat ∈ S := Algebra.subset_adjoin (by simp)
  have hB : B_mat ∈ S := Algebra.subset_adjoin (by simp)
  have hAA_eq : A_mat * A_mat = E 0 3 + E 4 1 := by
    simp only [A_mat, add_mul, mul_add, E_mul, Fin.ext_iff]
    norm_num
    abel
  have hBA_eq : B_mat * A_mat = E 0 5 + E 1 0 + E 5 1 := by
    simp only [B_mat, A_mat, add_mul, mul_add, E_mul, Fin.ext_iff]
    norm_num
    abel
  have hBB_eq : B_mat * B_mat = E 3 0 + E 5 2 := by
    simp only [B_mat, add_mul, mul_add, E_mul, Fin.ext_iff]
    norm_num
    abel
  have hAA : A_mat * A_mat ∈ S := S.mul_mem hA hA
  have hBA : B_mat * A_mat ∈ S := S.mul_mem hB hA
  have hBB : B_mat * B_mat ∈ S := S.mul_mem hB hB
  have h00_eq : A_mat * A_mat * (B_mat * B_mat) = E 0 0 := by
    rw [hAA_eq, hBB_eq]
    simp only [add_mul, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have h00 : E 0 0 ∈ S := h00_eq ▸ S.mul_mem hAA hBB
  have h01_eq : E 0 0 * A_mat = E 0 1 := by
    simp only [A_mat, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have h01 : E 0 1 ∈ S := h01_eq ▸ S.mul_mem h00 hA
  have h02_eq : E 0 0 * B_mat = E 0 2 := by
    simp only [B_mat, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have h02 : E 0 2 ∈ S := h02_eq ▸ S.mul_mem h00 hB
  have h03_eq : E 0 1 * A_mat = E 0 3 := by
    simp only [A_mat, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have h03 : E 0 3 ∈ S := h03_eq ▸ S.mul_mem h01 hA
  have h05_eq : E 0 2 * A_mat = E 0 5 := by
    simp only [A_mat, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have h05 : E 0 5 ∈ S := h05_eq ▸ S.mul_mem h02 hA
  have h40_eq : A_mat * A_mat * (B_mat * A_mat) = E 4 0 := by
    rw [hAA_eq, hBA_eq]
    simp only [add_mul, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have h40 : E 4 0 ∈ S := h40_eq ▸ S.mul_mem hAA hBA
  have h13_eq : B_mat * A_mat * (A_mat * A_mat) = E 1 3 := by
    rw [hBA_eq, hAA_eq]
    simp only [add_mul, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have h13 : E 1 3 ∈ S := h13_eq ▸ S.mul_mem hBA hAA
  have hBBB_eq : B_mat * B_mat * B_mat = E 3 2 := by
    rw [hBB_eq]
    simp only [B_mat, add_mul, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have hBBB : B_mat * B_mat * B_mat ∈ S := S.mul_mem hBB hB
  have h35_eq : B_mat * B_mat * B_mat * A_mat = E 3 5 := by
    rw [hBBB_eq]
    simp only [A_mat, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have h35 : E 3 5 ∈ S := h35_eq ▸ S.mul_mem hBBB hA
  have h30_eq : E 3 5 * B_mat = E 3 0 := by
    simp only [B_mat, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have h30 : E 3 0 ∈ S := h30_eq ▸ S.mul_mem h35 hB
  have h10 : E 1 0 ∈ S := by
    have h : E 1 3 * E 3 0 = E 1 0 := by simp [E_mul]
    exact h ▸ S.mul_mem h13 h30
  have hBAA_eq : B_mat * A_mat * A_mat = E 1 1 + E 5 3 := by
    rw [hBA_eq]
    simp only [A_mat, add_mul, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have hBAA : B_mat * A_mat * A_mat ∈ S := S.mul_mem hBA hA
  have h50_eq : B_mat * A_mat * A_mat * (B_mat * B_mat) = E 5 0 := by
    rw [hBAA_eq, hBB_eq]
    simp only [add_mul, mul_add, E_mul, Fin.ext_iff]
    norm_num
  have h50 : E 5 0 ∈ S := h50_eq ▸ S.mul_mem hBAA hBB
  have h25_eq : A_mat - E 0 1 - E 1 3 - E 4 0 = E 2 5 := by
    simp only [A_mat]
    abel
  have h25 : E 2 5 ∈ S := h25_eq ▸ S.sub_mem (S.sub_mem (S.sub_mem hA h01) h13) h40
  have h14_eq : B_mat - E 0 2 - E 3 5 - E 5 0 = E 1 4 := by
    simp only [B_mat]
    abel
  have h14 : E 1 4 ∈ S := h14_eq ▸ S.sub_mem (S.sub_mem (S.sub_mem hB h02) h35) h50
  have h20 : E 2 0 ∈ S := by
    have h : E 2 5 * E 5 0 = E 2 0 := by simp [E_mul]
    exact h ▸ S.mul_mem h25 h50
  have h04 : E 0 4 ∈ S := by
    have h : E 0 1 * E 1 4 = E 0 4 := by simp [E_mul]
    exact h ▸ S.mul_mem h01 h14
  have hi0 : ∀ i : Fin 6, E i 0 ∈ S := by
    intro i
    fin_cases i
    · exact h00
    · exact h10
    · exact h20
    · exact h30
    · exact h40
    · exact h50
  have h0j : ∀ j : Fin 6, E 0 j ∈ S := by
    intro j
    fin_cases j
    · exact h00
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
  have hij : ∀ i j : Fin 6, E i j ∈ S := by
    intro i j
    have h : E i 0 * E 0 j = E i j := by simp [E_mul]
    exact h ▸ S.mul_mem (hi0 i) (h0j j)
  rw [eq_top_iff]
  intro M _
  rw [E_mat_basis M]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem (hij i j) (M i j)

private noncomputable def U_mat (α β : ℂ) : Matrix (Fin 6) (Fin 4) ℂ :=
  Matrix.of fun i k =>
    match i, k with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => α
    | 3, 2 => β
    | 4, 3 => α
    | 5, 3 => β
    | _, _ => 0

private noncomputable def V_mat (α β : ℂ) : Matrix (Fin 4) (Fin 6) ℂ :=
  Matrix.of fun k j =>
    match k, j with
    | 0, 1 => α
    | 0, 2 => β
    | 1, 3 => α
    | 1, 4 => β
    | 2, 5 => 1
    | 3, 0 => 1
    | _, _ => 0

private lemma UV_eq (α β : ℂ) : α • A_mat + β • B_mat = U_mat α β * V_mat α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A_mat, B_mat, E, U_mat, V_mat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma pow_succ_UV {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℂ)
    (V : Matrix (Fin k) (Fin m) ℂ) (n : ℕ) :
    (U * V) ^ (n + 1) = U * (V * U) ^ n * V := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

private lemma aeval_X_mul_eq {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℂ)
    (V : Matrix (Fin k) (Fin m) ℂ) (q : Polynomial ℂ) :
    Polynomial.aeval (U * V) (Polynomial.X * q) = U * Polynomial.aeval (V * U) q * V := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [mul_add, map_add, h₁, h₂, Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    rw [Polynomial.X_mul_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, pow_succ_UV]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

private lemma minpoly_deg_le (α β : ℂ) :
    (minpoly ℂ (α • A_mat + β • B_mat)).natDegree ≤ 6 - 1 := by
  set q : Polynomial ℂ := (V_mat α β * U_mat α β).charpoly
  have hq0 : Polynomial.aeval (V_mat α β * U_mat α β) q = 0 := Matrix.aeval_self_charpoly _
  have hp0 : Polynomial.aeval (α • A_mat + β • B_mat) (Polynomial.X * q) = 0 := by
    rw [UV_eq, aeval_X_mul_eq, hq0, Matrix.mul_zero, Matrix.zero_mul]
  have hp_monic : (Polynomial.X * q).Monic :=
    Polynomial.monic_X.mul (Matrix.charpoly_monic _)
  have hdvd : minpoly ℂ (α • A_mat + β • B_mat) ∣ Polynomial.X * q :=
    minpoly.dvd ℂ _ hp0
  have hdeg : (minpoly ℂ (α • A_mat + β • B_mat)).natDegree ≤ (Polynomial.X * q).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero
  have hq_deg : q.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hXp_deg : (Polynomial.X * q).natDegree ≤ 5 := by
    calc (Polynomial.X * q).natDegree
        ≤ Polynomial.X.natDegree + q.natDegree := Polynomial.natDegree_mul_le
      _ = 1 + 4 := by rw [Polynomial.natDegree_X, hq_deg]
      _ = 5 := by norm_num
  omega

theorem OMA.solution : type_of% @OMA.S_mo_120980.main := by
  exact ⟨6, A_mat, B_mat, by decide, adjoin_AB_eq_top, minpoly_deg_le⟩
