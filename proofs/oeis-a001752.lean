import OMAStatements.S_oeis_a001752
import Mathlib

namespace OMA.S_oeis_a001752

private def divisionMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((j.val : ℤ) - i.val + 1) / 2

private theorem matrix_eq (n : ℕ) : M n = divisionMatrix n := by
  ext i j
  exact Int.fdiv_eq_ediv_of_nonneg _ (by decide)

private def w (i : ℕ) : ℕ := i ^ 2 / 2 / 2

private def weighted (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (m - i) * w i

private theorem w_add_two (i : ℕ) : w (i + 2) = w i + (i + 1) := by
  unfold w
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [show (i+2)^2 = i^2 + (i+1)*(2*2) by ring]
  exact Nat.add_mul_div_right _ _ (by decide)

private theorem sum_first (m : ℕ) :
    ∑ i ∈ Finset.range m, (i+1) = (m+1).choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (m+1) 1, Nat.choose_one_right]
    simp only [show (1:ℕ)+1 = 2 by rfl]
    omega

private theorem sum_weight (m : ℕ) :
    ∑ i ∈ Finset.range m, (m-i)*(i+1) = (m+2).choose 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have he : ∀ i ∈ Finset.range m, (m+1-i)*(i+1) = (m-i)*(i+1)+(i+1) := by
      intro i hi
      rw [show m+1-i = (m-i)+1 by have := Finset.mem_range.mp hi; omega, Nat.add_mul, one_mul]
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ih, sum_first]
    change (m+2).choose 3 + (m+1).choose 2 + (m+1-m)*(m+1) = (m+2+1).choose 3
    rw [Nat.choose_succ_succ' (m+2) 2,
      Nat.choose_succ_succ' (m+1) 1, Nat.choose_one_right]
    rw [show m+1-m=1 by omega, one_mul]
    simp only [show (1:ℕ)+1 = 2 by rfl, show (2:ℕ)+1 = 3 by rfl]
    omega

private theorem weighted_add_two (m : ℕ) :
    weighted (m+2) = weighted m + (m+2).choose 3 := by
  unfold weighted
  rw [show m+2=2+m by omega, Finset.sum_range_add]
  have hzero : (∑ i ∈ Finset.range 2, (2+m-i)*w i) = 0 := by norm_num [Finset.sum_range_succ,w]
  rw [hzero, zero_add, show (2+m).choose 3 = (m+2).choose 3 by rw [Nat.add_comm 2 m], ← sum_weight]
  have hg : ∀ i ∈ Finset.range m, (2+m-(2+i))*w (2+i) = (m-i)*w i+(m-i)*(i+1) := by
    intro i _
    rw [show 2+m-(2+i)=m-i by omega, show 2+i=i+2 by omega, w_add_two, Nat.mul_add]
  rw [Finset.sum_congr rfl hg, Finset.sum_add_distrib]

private theorem a_add_two (n : ℕ) : a (n+2) = a n + (n+5).choose 3 := by
  unfold a
  rw [show (n+2)/2+1=(n/2+1)+1 by omega, Finset.sum_range_succ']
  have hg : ∀ i ∈ Finset.range (n/2+1),
      (n+2-2*(i+1)+3).choose 3 = (n-2*i+3).choose 3 := by
    intro i hi
    congr 1 <;> omega
  rw [Finset.sum_congr rfl hg]
  simp [Nat.add_comm]

private theorem sequence_eq (n : ℕ) : a n = weighted (n+3) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [a_add_two, ih]
    exact (weighted_add_two (n+3)).symm


lemma pc2_eq (n : ℕ) :
    (Finset.univ : Finset (Fin n)).powersetCard 2 =
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).image
        (fun p => ({p.1, p.2} : Finset (Fin n))) := by
  ext s
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, Prod.exists]
  constructor
  · intro h
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    rcases lt_or_gt_of_ne hxy with h1 | h1
    · exact ⟨x, y, h1, rfl⟩
    · exact ⟨y, x, h1, Finset.pair_comm _ _⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact Finset.card_pair hab.ne

lemma sum_pc2 (n : ℕ) (f : Finset (Fin n) → ℤ) :
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, f s =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), f {p.1, p.2} := by
  rw [pc2_eq, Finset.sum_image]
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
  simp only at h
  have h1 : a ∈ ({c, d} : Finset (Fin n)) := by rw [← h]; simp
  have h2 : b ∈ ({c, d} : Finset (Fin n)) := by rw [← h]; simp
  have h3 : c ∈ ({a, b} : Finset (Fin n)) := by rw [h]; simp
  have h4 : d ∈ ({a, b} : Finset (Fin n)) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
  have : a = c ∧ b = d := by
    rw [Fin.lt_def] at hp hq
    simp only [Fin.ext_iff] at h1 h2 h3 h4 ⊢
    omega
  rw [this.1, this.2]

lemma det2 (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n) (hab : a < b) :
    (M.submatrix (Subtype.val : ({a, b} : Finset (Fin n)) → Fin n) Subtype.val).det =
      M a a * M b b - M a b * M b a := by
  have hne : a ≠ b := hab.ne
  let e : Fin 2 → ({a, b} : Finset (Fin n)) := fun k => ⟨![a, b] k, by fin_cases k <;> simp⟩
  have he : Function.Bijective e := by
    constructor
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [e, Subtype.ext_iff, hne, hne.symm] at hxy ⊢
    · rintro ⟨x, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, by simp [e]⟩
      · exact ⟨1, by simp [e]⟩
  let E := Equiv.ofBijective e he
  have := Matrix.det_submatrix_equiv_self E (M.submatrix (Subtype.val : ({a, b} : Finset (Fin n)) → Fin n) Subtype.val)
  rw [← this, Matrix.det_fin_two]
  simp [E, e, Matrix.submatrix_apply]

lemma gd (d : ℕ) :
    -(((d : ℤ) + 1) / 2 * ((1 - (d : ℤ)) / 2)) = (((d ^ 2 / 2) / 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have e1 : (((2 * k : ℕ) : ℤ) + 1) / 2 = k := by push_cast; omega
    have e2 : (1 - ((2 * k : ℕ) : ℤ)) / 2 = -(k : ℤ) := by push_cast; omega
    have e3 : (2 * k) ^ 2 / 2 / 2 = k * k := by
      have : (2 * k) ^ 2 = 4 * (k * k) := by ring
      rw [this]; generalize k * k = q; omega
    rw [e1, e2, e3]; push_cast; ring
  · have e1 : (((2 * k + 1 : ℕ) : ℤ) + 1) / 2 = k + 1 := by push_cast; omega
    have e2 : (1 - ((2 * k + 1 : ℕ) : ℤ)) / 2 = -(k : ℤ) := by push_cast; omega
    have e3 : (2 * k + 1) ^ 2 / 2 / 2 = k * k + k := by
      have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
      rw [this]; generalize k * k + k = q; omega
    rw [e1, e2, e3]; push_cast; ring

lemma tsum (g : ℕ → ℤ) (hg : g 0 = 0) (n : ℕ) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, (if a < b then g (b - a) else 0) =
      ∑ d ∈ Finset.range (n + 1), ((n : ℤ) - d) * g d := by
  induction n with
  | zero => simp [hg]
  | succ n ih =>
    have h0 : ∑ b ∈ Finset.range (n+1), (if n < b then g (b-n) else 0) = 0 :=
      Finset.sum_eq_zero (fun b hb => by
        have := Finset.mem_range.mp hb
        simp only [ite_eq_right_iff]; intro h; omega)
    have h1 : ∀ x ∈ Finset.range n, ∑ b ∈ Finset.range (n+1), (if x < b then g (b-x) else 0) =
        ∑ b ∈ Finset.range n, (if x < b then g (b-x) else 0) + g (n-x) := by
      intro x hx
      have := Finset.mem_range.mp hx
      rw [Finset.sum_range_succ]; simp [this]
    have h2 : ∑ x ∈ Finset.range n, g (n-x) = ∑ d ∈ Finset.range (n+1), g d := by
      rw [Finset.sum_range_succ' g n, hg, add_zero, ← Finset.sum_range_reflect (fun j => g (j+1)) n]
      apply Finset.sum_congr rfl
      intro x hx
      have := Finset.mem_range.mp hx
      congr 1; omega
    rw [Finset.sum_range_succ, h0, add_zero, Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih, h2]
    rw [Finset.sum_range_succ (fun d => (((n+1 : ℕ) : ℤ) - d) * g d) (n+1)]
    have h3 : ∀ d ∈ Finset.range (n+1), (((n+1 : ℕ) : ℤ) - d) * g d = ((n : ℤ) - d) * g d + g d := by
      intro d _; push_cast; ring
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib]
    simp

private theorem coefficient (n : ℕ) (hn : 2 < n) :
    |(divisionMatrix n).charpoly.coeff (n-2)| = (a (n-3) : ℤ) := by
  open OMA.S_oeis_a001752 in
  have key := Matrix.charpoly_coeff_eq_sum_minors (divisionMatrix n) 2 (by simp; omega)
  rw [Fintype.card_fin] at key
  open OMA.S_oeis_a001752 in
  have hdet : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      ((divisionMatrix n).submatrix (Subtype.val : ({p.1, p.2} : Finset (Fin n)) → Fin n) Subtype.val).det
        = ((((p.2.val - p.1.val) ^ 2 / 2) / 2 : ℕ) : ℤ) := by
    intro p hp
    have hlt : p.1 < p.2 := by simpa using hp
    rw [det2 n _ p.1 p.2 hlt]
    have hlt' : p.1.val < p.2.val := hlt
    have := gd (p.2.val - p.1.val)
    have e1 : ((p.2.val - p.1.val : ℕ) : ℤ) = (p.2.val : ℤ) - p.1.val := by omega
    rw [e1] at this
    have hz1 : ((p.1.val : ℤ) - p.1.val + 1) / 2 = 0 := by omega
    have hz2 : ((p.2.val : ℤ) - p.2.val + 1) / 2 = 0 := by omega
    have e2 : (p.1.val : ℤ) - p.2.val + 1 = 1 - ((p.2.val : ℤ) - p.1.val) := by ring
    simp only [divisionMatrix]
    rw [hz1, hz2, e2]
    rw [← this]; ring
  open OMA.S_oeis_a001752 in
  have hT : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      ((((p.2.val - p.1.val) ^ 2 / 2) / 2 : ℕ) : ℤ) =
      ∑ d ∈ Finset.range (n + 1), ((n : ℤ) - d) * (((d ^ 2 / 2) / 2 : ℕ) : ℤ) := by
    rw [← tsum (fun d => (((d ^ 2 / 2) / 2 : ℕ) : ℤ)) (by simp) n]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have : ∀ a : Fin n, ∑ b : Fin n, (if a < b then ((((b.val - a.val) ^ 2 / 2) / 2 : ℕ) : ℤ) else 0) =
        ∑ b ∈ Finset.range n, (if a.val < b then ((((b - a.val) ^ 2 / 2) / 2 : ℕ) : ℤ) else 0) := by
      intro a
      exact Fin.sum_univ_eq_sum_range (fun b => if a.val < b then ((((b - a.val) ^ 2 / 2) / 2 : ℕ) : ℤ) else 0) n
    simp only [Fin.lt_def] at this ⊢
    simp only [this]
    exact Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range n, (if a < b then ((((b - a) ^ 2 / 2) / 2 : ℕ) : ℤ) else 0)) n
  open OMA.S_oeis_a001752 in
  have hA : ((a (n - 3) : ℕ) : ℤ) = ∑ d ∈ Finset.range (n + 1), ((n : ℤ) - d) * (((d ^ 2 / 2) / 2 : ℕ) : ℤ) := by
    rw [sequence_eq, show n-3+3=n by omega, weighted, Finset.sum_range_succ]
    simp only [Nat.cast_sum, Nat.cast_mul]
    simp only [sub_self, zero_mul, add_zero]
    unfold w
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    push_cast [Nat.cast_sub (by omega : i ≤ n)]
    ring
  rw [key]
  rw [OMA.S_oeis_a001752.sum_pc2 n (fun s => ((OMA.S_oeis_a001752.divisionMatrix n).submatrix (Subtype.val : s → Fin n) Subtype.val).det)]
  rw [Finset.sum_congr rfl hdet, hT, ← hA]
  simp

end OMA.S_oeis_a001752

open OMA.S_oeis_a001752 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001752.main := by
  intro n hn
  rw [matrix_eq]
  exact_mod_cast (show (((divisionMatrix n).charpoly.coeff (n-2)).natAbs : ℤ) = (a (n-3) : ℤ) by
    rw [Int.natCast_natAbs]
    exact coefficient n hn)