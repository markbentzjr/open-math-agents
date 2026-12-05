import OMAStatements.S_mo_287695

/-!
Disproof for mo-287695, at c = 3/4 and p = 1/2. Take every row equal to the indicator of the first
(n+1)/2 columns. Each row has at least n/2 ones, and every product r r_i^T is (n+1)/2, which is
below 3n/4 for n at least 3. So every row counts, R_max = n, and n is not O(n^(1/3)).
-/

open OMA.S_mo_287695

theorem OMA.mo287695_sum (n : ℕ) :
    ∑ k : Fin n, (if (k : ℕ) < (n + 1) / 2 then 1 else 0 : ℕ) = (n + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < (n + 1) / 2 then 1 else 0) n, Finset.sum_boole]
  have h : (Finset.range n).filter (· < (n + 1) / 2) = Finset.range ((n + 1) / 2) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [h]

def OMA.mo287695_M (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun _ k => if (k : ℕ) < (n + 1) / 2 then 1 else 0

theorem OMA.mo287695_dot (n : ℕ) (j i : Fin n) :
    dotProduct (OMA.mo287695_M n j) (OMA.mo287695_M n i) = (n + 1) / 2 := by
  refine Eq.trans ?_ (OMA.mo287695_sum n)
  unfold dotProduct OMA.mo287695_M
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem OMA.mo287695_lower (n : ℕ) (hn : 3 ≤ n) : n ≤ Rmax (1 / 2) (3 / 4) n := by
  have hdiv : ((n : ℝ)) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) ∧
      4 * (((n + 1) / 2 : ℕ) : ℝ) < 3 * (n : ℝ) := by
    constructor
    · have : n ≤ 2 * ((n + 1) / 2) := by omega
      exact_mod_cast this
    · have : 4 * ((n + 1) / 2) < 3 * n := by omega
      exact_mod_cast this
  have hcount : rowCount n (3 / 4) (OMA.mo287695_M n) = n := by
    unfold rowCount
    have hfalse : ¬ ((3 / 4 : ℝ) * (n : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ)) := by
      linarith [hdiv.2]
    have hpos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
    simp only [OMA.mo287695_dot, hfalse, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
      hpos, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  refine le_csSup ⟨n, ?_⟩ ⟨OMA.mo287695_M n, ?_, ?_, hcount.symm⟩
  · rintro N ⟨M, -, -, rfl⟩
    unfold rowCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  · intro i j
    unfold OMA.mo287695_M
    by_cases h : (j : ℕ) < (n + 1) / 2 <;> simp [h]
  · intro i
    unfold OMA.mo287695_M
    rw [OMA.mo287695_sum n]
    linarith [hdiv.1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287695.main) := by
  intro h
  have hO := (h (3 / 4) (by norm_num) (by norm_num) (1 / 2) (by norm_num) le_rfl).1
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨m, hm⟩ : ∃ m : ℕ, N ≤ m ∧ 3 ≤ m ∧ C < m := by
    obtain ⟨k, hk⟩ := exists_nat_gt C
    refine ⟨N + 3 + k, by omega, by omega, hk.trans_le ?_⟩
    exact_mod_cast (by omega : k ≤ N + 3 + k)
  obtain ⟨hmN, hm3, hmC⟩ := hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hcube : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have h1 := hN (m ^ 3) (hmN.trans hcube)
  have h2 := OMA.mo287695_lower (m ^ 3) (hm3.trans hcube)
  have hroot : (((m ^ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) = m := by
    rw [Nat.cast_pow, show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg m) (by norm_num)
  rw [hroot, Real.norm_natCast, Real.norm_natCast] at h1
  have h3 : ((m ^ 3 : ℕ) : ℝ) ≤ C * m := le_trans (by exact_mod_cast h2) h1
  rw [Nat.cast_pow] at h3
  nlinarith [mul_pos (lt_of_lt_of_le one_pos hm1) (lt_of_lt_of_le one_pos hm1)]
