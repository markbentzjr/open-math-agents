import OMAStatements.S_mo_389678
import Mathlib

open OMA.S_mo_389678
open scoped Matrix

namespace OMA.MO389678

private lemma mat_inv_one {α : Type*} [Fintype α] [DecidableEq α] :
    (1 : Matrix α α ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.one_mul 1)

private lemma mat_map_one_ofReal {α : Type*} [DecidableEq α] :
    (1 : Matrix α α ℝ).map Complex.ofReal = 1 :=
  Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one

private lemma mat_map_mul_ofReal {α β γ : Type*} [Fintype β]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma mat_det_map_ofReal {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) :
    (M.map Complex.ofReal).det = (M.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom M).symm

private lemma dotProduct_transpose_mulVec {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (M : Matrix β α R) (u : α → R) (w : β → R) :
    u ⬝ᵥ Mᵀ *ᵥ w = M *ᵥ u ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma mulVec_dotProduct {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (M : Matrix β α R) (u : α → R) (w : β → R) :
    M *ᵥ u ⬝ᵥ w = u ⬝ᵥ Mᵀ *ᵥ w :=
  (dotProduct_transpose_mulVec M u w).symm

/-! ### Section 1: Multi-index helpers and multinomial identity -/

private lemma mem_multiIndexFinset_iff {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndexFinset n d ↔ ∑ i : Fin n, α i = d := by
  simp only [multiIndexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ ∑ j : Fin n, α j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma multiIndex_sum {n d : ℕ} (α : MultiIndex n d) : ∑ i : Fin n, α.1 i = d :=
  mem_multiIndexFinset_iff.mp α.2

private lemma prod_factorial_ne_zero {n : ℕ} (γ : Fin n → ℕ) :
    (∏ i : Fin n, ((γ i).factorial : ℝ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma prod_factorial_ne_zero_complex {n : ℕ} (γ : Fin n → ℕ) :
    (∏ i : Fin n, ((γ i).factorial : ℂ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma sum_pow_div_factorial {R : Type*} [CommRing R] [Algebra ℝ R]
    {n : ℕ} (a : Fin n → R) :
    ∀ d : ℕ,
      algebraMap ℝ R ((d.factorial : ℝ)⁻¹) * (∑ i : Fin n, a i) ^ d =
        ∑ α : MultiIndex n d,
          algebraMap ℝ R ((∏ i : Fin n, ((α.1 i).factorial : ℝ))⁻¹) *
            ∏ i : Fin n, a i ^ α.1 i
  | 0 => by
    have huniq : ∀ α : MultiIndex n 0, α = ⟨fun _ => 0, mem_multiIndexFinset_iff.mpr (by simp)⟩ := by
      intro α
      apply Subtype.ext
      funext i
      have hsum : ∑ j : Fin n, α.1 j = 0 := multiIndex_sum α
      exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    have hcard : (Finset.univ : Finset (MultiIndex n 0)) =
        {⟨fun _ => 0, mem_multiIndexFinset_iff.mpr (by simp)⟩} := by
      ext α
      simp [huniq α]
    rw [hcard, Finset.sum_singleton]
    simp
  | d + 1 => by
    have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hmul :
        algebraMap ℝ R ((d + 1 : ℕ) : ℝ) *
          (∑ α : MultiIndex n (d + 1),
            algebraMap ℝ R ((∏ i : Fin n, ((α.1 i).factorial : ℝ))⁻¹) *
              ∏ i : Fin n, a i ^ α.1 i) =
        (∑ i : Fin n, a i) *
          (∑ β : MultiIndex n d,
            algebraMap ℝ R ((∏ i : Fin n, ((β.1 i).factorial : ℝ))⁻¹) *
              ∏ i : Fin n, a i ^ β.1 i) := by
      rw [Finset.mul_sum]
      have hstep1 :
          ∑ α : MultiIndex n (d + 1),
            algebraMap ℝ R ((d + 1 : ℕ) : ℝ) *
              (algebraMap ℝ R ((∏ i : Fin n, ((α.1 i).factorial : ℝ))⁻¹) *
                ∏ i : Fin n, a i ^ α.1 i) =
          ∑ α : MultiIndex n (d + 1), ∑ i : Fin n,
            algebraMap ℝ R ((α.1 i : ℝ) * (∏ j : Fin n, ((α.1 j).factorial : ℝ))⁻¹) *
              ∏ j : Fin n, a j ^ α.1 j := by
        refine Finset.sum_congr rfl fun α _ => ?_
        have hsum : ((d + 1 : ℕ) : ℝ) = ∑ i : Fin n, (α.1 i : ℝ) := by
          exact_mod_cast (multiIndex_sum α).symm
        rw [hsum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← map_mul]
      rw [hstep1, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      have hfilt :
          ∑ α : MultiIndex n (d + 1),
            algebraMap ℝ R ((α.1 i : ℝ) * (∏ j : Fin n, ((α.1 j).factorial : ℝ))⁻¹) *
              ∏ j : Fin n, a j ^ α.1 j =
          ∑ α ∈ (Finset.univ : Finset (MultiIndex n (d + 1))).filter (fun α => α.1 i ≠ 0),
            algebraMap ℝ R ((α.1 i : ℝ) * (∏ j : Fin n, ((α.1 j).factorial : ℝ))⁻¹) *
              ∏ j : Fin n, a j ^ α.1 j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro α _ hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hα
        simp [hα]
      rw [hfilt]
      symm
      refine Finset.sum_bij
        (fun (β : MultiIndex n d) _ =>
          (⟨Function.update β.1 i (β.1 i + 1), mem_multiIndexFinset_iff.mpr (by
            have h1 := multiIndex_sum β
            rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
            have h2 : ∑ j ∈ Finset.univ.erase i, β.1 j + β.1 i = d := by
              rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), h1]
            omega)⟩ : MultiIndex n (d + 1)))
        ?_ ?_ ?_ ?_
      · intro β _
        simp
      · intro β₁ _ β₂ _ heq
        have hval : Function.update β₁.1 i (β₁.1 i + 1) = Function.update β₂.1 i (β₂.1 i + 1) :=
          congrArg Subtype.val heq
        apply Subtype.ext
        funext j
        have hj := congrFun hval j
        by_cases hji : j = i
        · subst hji; simp at hj; omega
        · simp [hji] at hj; exact hj
      · intro α hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        refine ⟨⟨Function.update α.1 i (α.1 i - 1), mem_multiIndexFinset_iff.mpr (by
          have h1 := multiIndex_sum α
          rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
          have h2 : ∑ j ∈ Finset.univ.erase i, α.1 j + α.1 i = d + 1 := by
            rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), h1]
          omega)⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext
        funext j
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [hji]
      · intro β _
        have hprod_fact :
            ∏ j : Fin n, ((Function.update β.1 i (β.1 i + 1) j).factorial : ℝ) =
              ((β.1 i + 1 : ℕ) : ℝ) * ∏ j : Fin n, ((β.1 j).factorial : ℝ) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => ((β.1 j).factorial : ℝ)) (Finset.mem_univ i)]
          simp only [Function.update_self, Nat.factorial_succ, Nat.cast_mul]
          have hrest :
              ∏ x ∈ Finset.univ.erase i, ((Function.update β.1 i (β.1 i + 1) x).factorial : ℝ) =
              ∏ x ∈ Finset.univ.erase i, ((β.1 x).factorial : ℝ) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest]; ring
        have hprod_a :
            ∏ j : Fin n, a j ^ (Function.update β.1 i (β.1 i + 1) j) =
              a i * ∏ j : Fin n, a j ^ β.1 j := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => a j ^ β.1 j) (Finset.mem_univ i)]
          simp only [Function.update_self, pow_succ']
          have hrest :
              ∏ x ∈ Finset.univ.erase i, a x ^ (Function.update β.1 i (β.1 i + 1) x) =
              ∏ x ∈ Finset.univ.erase i, a x ^ β.1 x := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest]; ring
        have hbi : ((β.1 i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hcoeff :
            ((Function.update β.1 i (β.1 i + 1) i : ℕ) : ℝ) *
              (∏ j : Fin n, ((Function.update β.1 i (β.1 i + 1) j).factorial : ℝ))⁻¹ =
            (∏ j : Fin n, ((β.1 j).factorial : ℝ))⁻¹ := by
          rw [Function.update_self, hprod_fact, mul_inv]
          field_simp [hbi, prod_factorial_ne_zero β.1]
        dsimp only
        rw [hcoeff, hprod_a]
        ring
    have hrec := sum_pow_div_factorial a d
    calc
      algebraMap ℝ R (((d + 1).factorial : ℝ)⁻¹) * (∑ i : Fin n, a i) ^ (d + 1)
          = algebraMap ℝ R (((d + 1).factorial : ℝ)⁻¹) *
              ((∑ i : Fin n, a i) * (∑ i : Fin n, a i) ^ d) := by
            rw [pow_succ']
      _ = algebraMap ℝ R (((d + 1).factorial : ℝ)⁻¹) *
            ((∑ i : Fin n, a i) *
              (algebraMap ℝ R ((d.factorial : ℝ)) *
                (algebraMap ℝ R ((d.factorial : ℝ)⁻¹) * (∑ i : Fin n, a i) ^ d))) := by
            have hfd : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
            rw [← mul_assoc (algebraMap ℝ R (d.factorial : ℝ)), ← map_mul, mul_inv_cancel₀ hfd,
              map_one, one_mul]
      _ = algebraMap ℝ R (((d + 1 : ℕ) : ℝ)⁻¹) *
            ((∑ i : Fin n, a i) *
              (∑ β : MultiIndex n d,
                algebraMap ℝ R ((∏ i : Fin n, ((β.1 i).factorial : ℝ))⁻¹) *
                  ∏ i : Fin n, a i ^ β.1 i)) := by
            rw [hrec]
            have hfd : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
            have hsplit : (((d + 1).factorial : ℝ)⁻¹) * (d.factorial : ℝ) =
                (((d + 1 : ℕ) : ℝ)⁻¹) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
              field_simp
            have hcomm : algebraMap ℝ R (((d + 1).factorial : ℝ)⁻¹) *
                ((∑ i : Fin n, a i) * (algebraMap ℝ R (d.factorial : ℝ) *
                  ∑ β : MultiIndex n d,
                    algebraMap ℝ R ((∏ i : Fin n, ((β.1 i).factorial : ℝ))⁻¹) *
                      ∏ i : Fin n, a i ^ β.1 i)) =
                (algebraMap ℝ R (((d + 1).factorial : ℝ)⁻¹) * algebraMap ℝ R (d.factorial : ℝ)) *
                  ((∑ i : Fin n, a i) *
                    ∑ β : MultiIndex n d,
                      algebraMap ℝ R ((∏ i : Fin n, ((β.1 i).factorial : ℝ))⁻¹) *
                        ∏ i : Fin n, a i ^ β.1 i) := by ring
            rw [hcomm, ← map_mul, hsplit]
      _ = ∑ α : MultiIndex n (d + 1),
            algebraMap ℝ R ((∏ i : Fin n, ((α.1 i).factorial : ℝ))⁻¹) *
              ∏ i : Fin n, a i ^ α.1 i := by
            rw [← hmul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd1, map_one, one_mul]

/-! ### Section 2: Partial derivative formula for `multiPDeriv` and `hankelCoeff` -/

private lemma coeff_pderiv_eq {n : ℕ} (i : Fin n) (P : MvPolynomial (Fin n) ℝ) (μ : Fin n →₀ ℕ) :
    MvPolynomial.coeff μ (MvPolynomial.pderiv i P) =
      ((μ i + 1 : ℕ) : ℝ) * MvPolynomial.coeff (μ + Finsupp.single i 1) P := by
  induction P using MvPolynomial.induction_on' generalizing μ with
  | monomial s a =>
    rw [MvPolynomial.pderiv_monomial]
    simp only [MvPolynomial.coeff_monomial]
    by_cases h : s = μ + Finsupp.single i 1
    · subst h
      have hsub : μ + Finsupp.single i 1 - Finsupp.single i 1 = μ := add_tsub_cancel_right _ _
      simp [hsub, mul_comm]
    · rw [if_neg h, mul_zero]
      by_cases h2 : s - Finsupp.single i 1 = μ
      · by_cases hsi : s i = 0
        · simp [hsi]
        · exfalso
          apply h
          ext j
          have hj := congrFun (congrArg DFunLike.coe h2) j
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hj ⊢
          by_cases hji : i = j
          · subst hji; simp at hj ⊢; omega
          · simp [hji] at hj ⊢; exact hj
      · rw [if_neg h2]
  | add p q hp hq =>
    simp [map_add, hp, hq, mul_add]

private lemma coeff_pderiv_iterate {n : ℕ} (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    ∀ (m : ℕ) (μ : Fin n →₀ ℕ),
      MvPolynomial.coeff μ ((MvPolynomial.pderiv i)^[m] P) =
        (∏ k ∈ Finset.range m, ((μ i + k + 1 : ℕ) : ℝ)) *
          MvPolynomial.coeff (μ + Finsupp.single i m) P
  | 0, μ => by simp
  | m + 1, μ => by
    rw [Function.iterate_succ', Function.comp_apply, coeff_pderiv_eq, coeff_pderiv_iterate i P m]
    have hadd : μ + Finsupp.single i 1 + Finsupp.single i m = μ + Finsupp.single i (m + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 m]
    rw [hadd, Finset.prod_range_succ']
    simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, add_zero]
    have hprod :
        ∏ k ∈ Finset.range m, ((μ i + 1 + k + 1 : ℕ) : ℝ) =
        ∏ k ∈ Finset.range m, ((μ i + (k + 1) + 1 : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1; omega
    rw [hprod]
    ring

private lemma prod_range_succ_eq_factorial :
    ∀ m : ℕ, (∏ k ∈ Finset.range m, ((k : ℝ) + 1)) = (m.factorial : ℝ)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.prod_range_succ, prod_range_succ_eq_factorial m, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

private lemma coeff_foldl_pderiv {n : ℕ} (γ : Fin n → ℕ) :
    ∀ (l : List (Fin n)), l.Nodup →
      ∀ (P : MvPolynomial (Fin n) ℝ) (μ : Fin n →₀ ℕ),
        MvPolynomial.coeff μ (l.foldl (fun Q i => (MvPolynomial.pderiv i)^[γ i] Q) P) =
          (∏ i ∈ l.toFinset, ∏ k ∈ Finset.range (γ i), ((μ i + k + 1 : ℕ) : ℝ)) *
            MvPolynomial.coeff (μ + ∑ i ∈ l.toFinset, Finsupp.single i (γ i)) P
  | [], _, P, μ => by simp
  | i :: l, hnd, P, μ => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hi_not_mem, hnd_l⟩
    rw [List.foldl_cons, coeff_foldl_pderiv γ l hnd_l, coeff_pderiv_iterate]
    have hi_notin_fin : i ∉ l.toFinset := by simpa using hi_not_mem
    have hmu_i : (μ + ∑ j ∈ l.toFinset, Finsupp.single j (γ j)) i = μ i := by
      rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
      have hzero : ∑ j ∈ l.toFinset, (Finsupp.single j (γ j)) i = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := fun h => hi_notin_fin (h ▸ hj)
        exact Finsupp.single_eq_of_ne hji.symm
      rw [hzero, add_zero]
    rw [hmu_i, List.toFinset_cons, Finset.prod_insert hi_notin_fin, Finset.sum_insert hi_notin_fin]
    have hadd : μ + ∑ j ∈ l.toFinset, Finsupp.single j (γ j) + Finsupp.single i (γ i) =
        μ + (Finsupp.single i (γ i) + ∑ j ∈ l.toFinset, Finsupp.single j (γ j)) := by
      abel
    rw [hadd]
    ring

private lemma constantCoeff_multiPDeriv {n : ℕ} (γ : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.constantCoeff (multiPDeriv γ P) =
      (∏ i : Fin n, ((γ i).factorial : ℝ)) *
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm γ) P := by
  rw [MvPolynomial.constantCoeff_eq, multiPDeriv,
    coeff_foldl_pderiv γ (List.finRange n) (List.nodup_finRange n) P 0]
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [hfin, zero_add]
  have hprod :
      (∏ i : Fin n, ∏ k ∈ Finset.range (γ i), (((0 : Fin n →₀ ℕ) i + k + 1 : ℕ) : ℝ)) =
      ∏ i : Fin n, ((γ i).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simpa using prod_range_succ_eq_factorial (γ i)
  have hsum : (∑ i : Fin n, Finsupp.single i (γ i)) = Finsupp.equivFunOnFinite.symm γ := by
    ext i
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hprod, hsum]

private lemma hankelCoeff_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) (γ : Fin n → ℕ) :
    hankelCoeff A d γ =
      (∏ i : Fin n, ((γ i).factorial : ℝ)) *
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm γ) ((quadForm A⁻¹) ^ d) :=
  constantCoeff_multiPDeriv γ ((quadForm A⁻¹) ^ d)

/-! ### Section 3: 1D Cholesky coefficients `hermL` and positive definiteness of `B(I_n)` -/

private def hermL : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, 0 => hermL a 1
  | a + 1, k + 1 => hermL a k + ((k + 2 : ℕ) : ℝ) * hermL a (k + 2)

private lemma hermL_eq_zero_of_lt : ∀ a k : ℕ, a < k → hermL a k = 0
  | 0, 0, h => (Nat.lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => (Nat.not_lt_zero _ h).elim
  | a + 1, k + 1, h => by
    have hk1 : a < k := by omega
    have hk2 : a < k + 2 := by omega
    simp [hermL, hermL_eq_zero_of_lt a k hk1, hermL_eq_zero_of_lt a (k + 2) hk2]

private lemma hermL_self : ∀ a : ℕ, hermL a a = 1
  | 0 => rfl
  | a + 1 => by
    simp [hermL, hermL_self a, hermL_eq_zero_of_lt a (a + 2) (by omega)]

private lemma succ_mul_hermL_succ :
    ∀ a k : ℕ, ((k + 1 : ℕ) : ℝ) * hermL (a + 1) (k + 1) = ((a + 1 : ℕ) : ℝ) * hermL a k
  | 0, 0 => by simp [hermL]
  | 0, k + 1 => by simp [hermL]
  | a + 1, 0 => by
    have h1 := succ_mul_hermL_succ a 1
    have hstep : hermL (a + 2) 1 = hermL (a + 1) 0 + ((2 : ℕ) : ℝ) * hermL (a + 1) 2 := rfl
    have hstep0 : hermL (a + 1) 0 = hermL a 1 := rfl
    rw [hstep, h1, ← hstep0]
    push_cast
    ring
  | a + 1, k + 1 => by
    have h1 := succ_mul_hermL_succ a k
    have h2 := succ_mul_hermL_succ a (k + 2)
    have hstepL : hermL (a + 2) (k + 2) =
        hermL (a + 1) (k + 1) + ((k + 3 : ℕ) : ℝ) * hermL (a + 1) (k + 3) := rfl
    have hstepR : hermL (a + 1) (k + 1) =
        hermL a k + ((k + 2 : ℕ) : ℝ) * hermL a (k + 2) := rfl
    rw [hstepL]
    calc
      ((k + 1 + 1 : ℕ) : ℝ) * (hermL (a + 1) (k + 1) + ((k + 3 : ℕ) : ℝ) * hermL (a + 1) (k + 3))
          = hermL (a + 1) (k + 1) + ((k + 1 : ℕ) : ℝ) * hermL (a + 1) (k + 1) +
              ((k + 2 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) * hermL (a + 1) (k + 3)) := by
            push_cast; ring
      _ = hermL (a + 1) (k + 1) + ((a + 1 : ℕ) : ℝ) * hermL a k +
              ((k + 2 : ℕ) : ℝ) * (((a + 1 : ℕ) : ℝ) * hermL a (k + 2)) := by
            rw [h1, h2]
      _ = hermL (a + 1) (k + 1) + ((a + 1 : ℕ) : ℝ) *
              (hermL a k + ((k + 2 : ℕ) : ℝ) * hermL a (k + 2)) := by
            ring
      _ = hermL (a + 1) (k + 1) + ((a + 1 : ℕ) : ℝ) * hermL (a + 1) (k + 1) := by
            rw [← hstepR]
      _ = ((a + 1 + 1 : ℕ) : ℝ) * hermL (a + 1) (k + 1) := by
            push_cast; ring

private lemma hermL_add_two_zero (a : ℕ) :
    hermL (a + 2) 0 = ((a + 1 : ℕ) : ℝ) * hermL a 0 := by
  have h := succ_mul_hermL_succ a 0
  have h0 : hermL (a + 2) 0 = hermL (a + 1) 1 := rfl
  rw [h0]
  simpa using h

private lemma hermL_two_mul_zero :
    ∀ k : ℕ, hermL (2 * k) 0 = ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))
  | 0 => by simp [hermL]
  | k + 1 => by
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, hermL_add_two_zero, hermL_two_mul_zero k]
    have hfact : ((2 * k + 2).factorial : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ)) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkp1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hfact, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hkf, hkp1]
    push_cast; ring

private lemma hermL_two_mul_add_one_zero :
    ∀ k : ℕ, hermL (2 * k + 1) 0 = 0
  | 0 => by simp [hermL]
  | k + 1 => by
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, hermL_add_two_zero, hermL_two_mul_add_one_zero k, mul_zero]

private lemma hermL_sum_shift (M a b : ℕ) (ha : a ≤ M) :
    ∑ k ∈ Finset.range (M + 2), (k.factorial : ℝ) * hermL (a + 1) k * hermL b k =
    ∑ k ∈ Finset.range (M + 2), (k.factorial : ℝ) * hermL a k * hermL (b + 1) k := by
  rw [Finset.sum_range_succ' (fun k => (k.factorial : ℝ) * hermL (a + 1) k * hermL b k) (M + 1)]
  rw [Finset.sum_range_succ' (fun k => (k.factorial : ℝ) * hermL a k * hermL (b + 1) k) (M + 1)]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, hermL]
  have hsplitL :
      ∑ k ∈ Finset.range (M + 1),
        (((k + 1).factorial : ℝ) * (hermL a k + ((k + 2 : ℕ) : ℝ) * hermL a (k + 2)) *
          hermL b (k + 1)) =
      (∑ k ∈ Finset.range (M + 1),
        (k.factorial : ℝ) * hermL a k * (((k + 1 : ℕ) : ℝ) * hermL b (k + 1))) +
      (∑ k ∈ Finset.range (M + 1),
        ((k + 2).factorial : ℝ) * hermL a (k + 2) * hermL b (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hf1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf2, hf1]; ring
  have hsplitR :
      ∑ k ∈ Finset.range (M + 1),
        (((k + 1).factorial : ℝ) * hermL a (k + 1) *
          (hermL b k + ((k + 2 : ℕ) : ℝ) * hermL b (k + 2))) =
      (∑ k ∈ Finset.range (M + 1),
        ((k + 1).factorial : ℝ) * hermL a (k + 1) * hermL b k) +
      (∑ k ∈ Finset.range (M + 1),
        ((k + 1).factorial : ℝ) * hermL a (k + 1) * (((k + 2 : ℕ) : ℝ) * hermL b (k + 2))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplitL, hsplitR]
  have hA :
      (∑ k ∈ Finset.range (M + 1),
        (k.factorial : ℝ) * hermL a k * (((k + 1 : ℕ) : ℝ) * hermL b (k + 1))) =
      hermL a 0 * hermL b 1 +
        ∑ k ∈ Finset.range (M + 1),
          ((k + 1).factorial : ℝ) * hermL a (k + 1) * (((k + 2 : ℕ) : ℝ) * hermL b (k + 2)) := by
    rw [Finset.sum_range_succ' (fun k => (k.factorial : ℝ) * hermL a k * (((k + 1 : ℕ) : ℝ) * hermL b (k + 1))) M]
    rw [Finset.sum_range_succ (fun k => ((k + 1).factorial : ℝ) * hermL a (k + 1) * (((k + 2 : ℕ) : ℝ) * hermL b (k + 2))) M]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add]
    rw [hermL_eq_zero_of_lt a (M + 1) (by omega)]
    ring
  have hB :
      (∑ k ∈ Finset.range (M + 1),
        ((k + 2).factorial : ℝ) * hermL a (k + 2) * hermL b (k + 1)) +
      hermL a 1 * hermL b 0 =
      ∑ k ∈ Finset.range (M + 1),
        ((k + 1).factorial : ℝ) * hermL a (k + 1) * hermL b k := by
    rw [Finset.sum_range_succ (fun k => ((k + 2).factorial : ℝ) * hermL a (k + 2) * hermL b (k + 1)) M]
    rw [Finset.sum_range_succ' (fun k => ((k + 1).factorial : ℝ) * hermL a (k + 1) * hermL b k) M]
    rw [hermL_eq_zero_of_lt a (M + 2) (by omega)]
    simp only [mul_zero, zero_mul, add_zero, zero_add, Nat.factorial_one, Nat.cast_one, one_mul]
  linarith

private lemma sum_hermL_mul_hermL (M : ℕ) :
    ∀ a b : ℕ, a + b ≤ M →
      ∑ k ∈ Finset.range (M + 2), (k.factorial : ℝ) * hermL a k * hermL b k =
        hermL (a + b) 0
  | 0, b, _ => by
    rw [Finset.sum_range_succ' (fun k => (k.factorial : ℝ) * hermL 0 k * hermL b k) (M + 1)]
    have hzero : ∑ k ∈ Finset.range (M + 1),
        ((k + 1).factorial : ℝ) * hermL 0 (k + 1) * hermL b (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hermL]
    rw [hzero]
    simp [hermL]
  | a + 1, b, hab => by
    rw [hermL_sum_shift M a b (by omega), sum_hermL_mul_hermL M a (b + 1) (by omega)]
    have h : a + (b + 1) = a + 1 + b := by omega
    rw [h]

private lemma quadForm_one {n : ℕ} :
    quadForm (1 : Matrix (Fin n) (Fin n) ℝ) = ∑ i : Fin n, MvPolynomial.X i ^ 2 := by
  unfold quadForm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji
    simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma hankelCoeff_one {n d : ℕ} (γ : Fin n → ℕ) (hγ : ∑ i : Fin n, γ i = 2 * d) :
    hankelCoeff (1 : Matrix (Fin n) (Fin n) ℝ) d γ =
      (d.factorial : ℝ) * (2 : ℝ) ^ d * ∏ i : Fin n, hermL (γ i) 0 := by
  rw [hankelCoeff_eq, mat_inv_one, quadForm_one]
  have hexp := sum_pow_div_factorial (R := MvPolynomial (Fin n) ℝ) (fun i : Fin n => MvPolynomial.X i ^ 2) d
  have hfd : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hpow :
      (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ d =
      ∑ κ : MultiIndex n d,
        MvPolynomial.C ((d.factorial : ℝ) * (∏ i : Fin n, ((κ.1 i).factorial : ℝ))⁻¹) *
          ∏ i : Fin n, MvPolynomial.X i ^ (2 * κ.1 i) := by
    have h1 := congrArg (fun P => MvPolynomial.C (d.factorial : ℝ) * P) hexp
    change MvPolynomial.C (d.factorial : ℝ) *
        (MvPolynomial.C ((d.factorial : ℝ)⁻¹) * (∑ i : Fin n, MvPolynomial.X i ^ 2) ^ d) =
      MvPolynomial.C (d.factorial : ℝ) *
        ∑ κ : MultiIndex n d,
          MvPolynomial.C ((∏ i : Fin n, ((κ.1 i).factorial : ℝ))⁻¹) *
            ∏ i : Fin n, (MvPolynomial.X i ^ 2) ^ κ.1 i at h1
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hfd, map_one, one_mul, Finset.mul_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← mul_assoc, ← map_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]
  rw [hpow, MvPolynomial.coeff_sum]
  have hterm : ∀ κ : MultiIndex n d,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm γ)
        (MvPolynomial.C ((d.factorial : ℝ) * (∏ i : Fin n, ((κ.1 i).factorial : ℝ))⁻¹) *
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (2 * κ.1 i)) =
      if (fun i => 2 * κ.1 i) = γ then
        (d.factorial : ℝ) * (∏ i : Fin n, ((κ.1 i).factorial : ℝ))⁻¹
      else 0 := by
    intro κ
    have hmon :
        (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (2 * κ.1 i)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => 2 * κ.1 i)) (1 : ℝ) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
      · simp
      · intro i; simp
    rw [hmon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    by_cases h : (fun i => 2 * κ.1 i) = γ
    · rw [if_pos h, if_pos (congrArg Finsupp.equivFunOnFinite.symm h)]
    · rw [if_neg h, if_neg (fun heq => h (Finsupp.equivFunOnFinite.symm.injective heq))]
  simp_rw [hterm]
  by_cases heven : ∀ i : Fin n, Even (γ i)
  · choose k hk using heven
    have hk2 : ∀ i, γ i = 2 * k i := fun i => by rw [hk i]; omega
    have hksum : ∑ i : Fin n, k i = d := by
      have h2 : 2 * ∑ i : Fin n, k i = 2 * d := by
        rw [Finset.mul_sum, ← hγ]
        refine Finset.sum_congr rfl fun i _ => (hk2 i).symm
      omega
    let κ₀ : MultiIndex n d := ⟨k, mem_multiIndexFinset_iff.mpr hksum⟩
    have hsum_eq :
        (∑ κ : MultiIndex n d,
          if (fun i => 2 * κ.1 i) = γ then
            (d.factorial : ℝ) * (∏ i : Fin n, ((κ.1 i).factorial : ℝ))⁻¹
          else 0) =
        (d.factorial : ℝ) * (∏ i : Fin n, ((k i).factorial : ℝ))⁻¹ := by
      rw [Finset.sum_eq_single κ₀]
      · have heq : (fun i => 2 * κ₀.1 i) = γ := funext fun i => (hk2 i).symm
        rw [if_pos heq]
      · intro κ _ hne
        rw [if_neg]
        intro heq
        apply hne
        apply Subtype.ext
        funext i
        have hi := congrFun heq i
        have hi2 := hk2 i
        dsimp only [κ₀]
        omega
      · intro h; exact (h (Finset.mem_univ κ₀)).elim
    rw [hsum_eq]
    have hLprod :
        ∏ i : Fin n, hermL (γ i) 0 =
        (∏ i : Fin n, ((γ i).factorial : ℝ)) /
          ((2 : ℝ) ^ d * ∏ i : Fin n, ((k i).factorial : ℝ)) := by
      have h1 : ∏ i : Fin n, hermL (γ i) 0 =
          ∏ i : Fin n, (((2 * k i).factorial : ℝ) / ((2 : ℝ) ^ (k i) * ((k i).factorial : ℝ))) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hk2 i, hermL_two_mul_zero]
      rw [h1, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hksum]
      congr 1
      refine Finset.prod_congr rfl fun i _ => by rw [hk2 i]
    rw [hLprod]
    have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    field_simp [h2d, prod_factorial_ne_zero k]
  · push Not at heven
    rcases heven with ⟨i₀, hi₀⟩
    have hodd : ∃ m : ℕ, γ i₀ = 2 * m + 1 := by
      rcases Nat.even_or_odd (γ i₀) with he | ho
      · exact (hi₀ he).elim
      · exact ho
    rcases hodd with ⟨m, hm⟩
    have hL0 : ∏ i : Fin n, hermL (γ i) 0 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hm, hermL_two_mul_add_one_zero])
    have hsum0 :
        (∑ κ : MultiIndex n d,
          if (fun i => 2 * κ.1 i) = γ then
            (d.factorial : ℝ) * (∏ i : Fin n, ((κ.1 i).factorial : ℝ))⁻¹
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun κ _ => ?_
      rw [if_neg]
      intro heq
      have hi := congrFun heq i₀
      omega
    rw [hsum0, hL0, mul_zero, mul_zero]

private lemma hankelMatrix_one_posDef {n d : ℕ} (c : MultiIndex n d → ℝ) (hc : c ≠ 0) :
    0 < c ⬝ᵥ (hankelMatrix (1 : Matrix (Fin n) (Fin n) ℝ) d).mulVec c := by
  let box : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ : Fin n => Finset.range (2 * d + 2))
  have hexpand :
      c ⬝ᵥ (hankelMatrix (1 : Matrix (Fin n) (Fin n) ℝ) d).mulVec c =
      (d.factorial : ℝ) * (2 : ℝ) ^ d *
        ∑ κ ∈ box, (∏ i : Fin n, ((κ i).factorial : ℝ)) *
          (∑ α : MultiIndex n d, c α * ∏ i : Fin n, hermL (α.1 i) (κ i)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, hankelMatrix]
    have h1 :
        ∑ α : MultiIndex n d, c α *
          ∑ β : MultiIndex n d, hankelCoeff (1 : Matrix (Fin n) (Fin n) ℝ) d (fun i => α.1 i + β.1 i) * c β =
        (d.factorial : ℝ) * (2 : ℝ) ^ d *
          ∑ α : MultiIndex n d, ∑ β : MultiIndex n d,
            c α * c β * ∏ i : Fin n, hermL (α.1 i + β.1 i) 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hsum : ∑ i : Fin n, (α.1 i + β.1 i) = 2 * d := by
        rw [Finset.sum_add_distrib, multiIndex_sum α, multiIndex_sum β]; omega
      rw [hankelCoeff_one _ hsum]
      ring
    rw [h1]
    congr 1
    have hprod_sum : ∀ α β : MultiIndex n d,
        ∏ i : Fin n, hermL (α.1 i + β.1 i) 0 =
        ∑ κ ∈ box, (∏ i : Fin n, ((κ i).factorial : ℝ)) *
          (∏ i : Fin n, hermL (α.1 i) (κ i)) *
          (∏ i : Fin n, hermL (β.1 i) (κ i)) := by
      intro α β
      have hstep : ∏ i : Fin n, hermL (α.1 i + β.1 i) 0 =
          ∏ i : Fin n, ∑ k ∈ Finset.range (2 * d + 2),
            (k.factorial : ℝ) * hermL (α.1 i) k * hermL (β.1 i) k := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hle1 : α.1 i ≤ d := by
          have := Finset.single_le_sum (f := α.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          rw [multiIndex_sum α] at this; exact this
        have hle2 : β.1 i ≤ d := by
          have := Finset.single_le_sum (f := β.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          rw [multiIndex_sum β] at this; exact this
        exact (sum_hermL_mul_hermL (2 * d) (α.1 i) (β.1 i) (by omega)).symm
      rw [hstep, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hprod_sum, Finset.mul_sum]
    have hinner :
        ∑ α : MultiIndex n d, ∑ β : MultiIndex n d, ∑ κ ∈ box,
          c α * c β *
            ((∏ i : Fin n, ((κ i).factorial : ℝ)) *
              (∏ i : Fin n, hermL (α.1 i) (κ i)) *
              (∏ i : Fin n, hermL (β.1 i) (κ i))) =
        ∑ α : MultiIndex n d, ∑ κ ∈ box, ∑ β : MultiIndex n d,
          c α * c β *
            ((∏ i : Fin n, ((κ i).factorial : ℝ)) *
              (∏ i : Fin n, hermL (α.1 i) (κ i)) *
              (∏ i : Fin n, hermL (β.1 i) (κ i))) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [hexpand]
  have hpref : 0 < (d.factorial : ℝ) * (2 : ℝ) ^ d := by
    positivity
  refine mul_pos hpref ?_
  have hne : ∃ α₀ : MultiIndex n d, c α₀ ≠ 0 := Function.ne_iff.mp hc
  rcases hne with ⟨α₀, hα₀⟩
  have hmem : α₀.1 ∈ box := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have hle : α₀.1 i ≤ d := by
      have := Finset.single_le_sum (f := α₀.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [multiIndex_sum α₀] at this; exact this
    omega
  have hterm_pos :
      0 < (∏ i : Fin n, ((α₀.1 i).factorial : ℝ)) *
        (∑ α : MultiIndex n d, c α * ∏ i : Fin n, hermL (α.1 i) (α₀.1 i)) ^ 2 := by
    have hcollapse :
        (∑ α : MultiIndex n d, c α * ∏ i : Fin n, hermL (α.1 i) (α₀.1 i)) = c α₀ := by
      rw [Finset.sum_eq_single α₀]
      · have h1 : ∏ i : Fin n, hermL (α₀.1 i) (α₀.1 i) = 1 :=
          Finset.prod_eq_one fun i _ => hermL_self (α₀.1 i)
        rw [h1, mul_one]
      · intro α _ hne_α
        have hlt : ∃ i : Fin n, α.1 i < α₀.1 i := by
          by_contra hall
          push Not at hall
          have heq : ∀ i : Fin n, α₀.1 i = α.1 i := by
            have hsum_eq : ∑ i : Fin n, α₀.1 i = ∑ i : Fin n, α.1 i := by
              rw [multiIndex_sum α₀, multiIndex_sum α]
            intro i
            by_contra hne_i
            have hlt_i : α₀.1 i < α.1 i := lt_of_le_of_ne (hall i) hne_i
            have hstrict : ∑ j : Fin n, α₀.1 j < ∑ j : Fin n, α.1 j :=
              Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt_i⟩
            omega
          apply hne_α
          apply Subtype.ext
          funext i
          exact (heq i).symm
        rcases hlt with ⟨i, hi⟩
        have h0 : ∏ j : Fin n, hermL (α.1 j) (α₀.1 j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (hermL_eq_zero_of_lt _ _ hi)
        rw [h0, mul_zero]
      · intro h; exact (h (Finset.mem_univ α₀)).elim
    rw [hcollapse]
    have hpf : 0 < ∏ i : Fin n, ((α₀.1 i).factorial : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact mul_pos hpf (sq_pos_of_ne_zero hα₀)
  have hnonneg : ∀ κ ∈ box,
      0 ≤ (∏ i : Fin n, ((κ i).factorial : ℝ)) *
        (∑ α : MultiIndex n d, c α * ∏ i : Fin n, hermL (α.1 i) (κ i)) ^ 2 := by
    intro κ _
    have hpf : 0 ≤ ∏ i : Fin n, ((κ i).factorial : ℝ) :=
      Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
    exact mul_nonneg hpf (sq_nonneg _)
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hmem)

private lemma hankelMatrix_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) :
    (hankelMatrix A d).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, hankelMatrix]
  congr 1
  funext i
  exact add_comm (β.1 i) (α.1 i)

private lemma isUnit_det_hankelMatrix_one (n d : ℕ) :
    IsUnit (hankelMatrix (1 : Matrix (Fin n) (Fin n) ℝ) d).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := hankelMatrix_one_posDef c hc_ne
  rw [hc_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma hankelMatrix_one_inv_posDef {n d : ℕ} (c : MultiIndex n d → ℝ) (hc : c ≠ 0) :
    0 < c ⬝ᵥ (hankelMatrix (1 : Matrix (Fin n) (Fin n) ℝ) d)⁻¹.mulVec c := by
  set B := hankelMatrix (1 : Matrix (Fin n) (Fin n) ℝ) d
  have hU : IsUnit B.det := isUnit_det_hankelMatrix_one n d
  set v := B⁻¹.mulVec c
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hc
    have h1 : B.mulVec v = c := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hU, Matrix.one_mulVec]
    rw [hv0, Matrix.mulVec_zero] at h1
    exact h1.symm
  have hsym : B.IsSymm := hankelMatrix_isSymm 1 d
  have hEq : c ⬝ᵥ v = v ⬝ᵥ B.mulVec v := by
    have hBv : B.mulVec v = c := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hU, Matrix.one_mulVec]
    rw [hBv, dotProduct_comm]
  rw [hEq]
  exact hankelMatrix_one_posDef v hv_ne

/-! ### Section 4: Complex Veronese representation, polarization, and congruence -/

private noncomputable def quadFormC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X i * MvPolynomial.X j

private noncomputable def hankelMatrixC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) :
    Matrix (MultiIndex n d) (MultiIndex n d) ℂ :=
  fun α β =>
    (∏ i : Fin n, ((α.1 i + β.1 i).factorial : ℂ)) *
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i => α.1 i + β.1 i))
        ((quadFormC M) ^ d)

private lemma quadForm_map_ofReal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial.map Complex.ofRealHom (quadForm M) = quadFormC (M.map Complex.ofReal) := by
  unfold quadForm quadFormC
  simp [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

private lemma hankelMatrix_map_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) :
    (hankelMatrix A d).map Complex.ofReal = hankelMatrixC (A⁻¹.map Complex.ofReal) d := by
  ext α β
  simp only [Matrix.map_apply, hankelMatrix, hankelMatrixC, hankelCoeff_eq]
  rw [Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  have h := MvPolynomial.coeff_map Complex.ofRealHom
    (p := (quadForm A⁻¹) ^ d) (Finsupp.equivFunOnFinite.symm (fun i => α.1 i + β.1 i))
  rw [map_pow, quadForm_map_ofReal] at h
  exact h.symm

private def veronese {n d : ℕ} (z : Fin n → ℂ) : MultiIndex n d → ℂ :=
  fun α => ∏ i : Fin n, z i ^ α.1 i

private noncomputable def rho {n d : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (MultiIndex n d) (MultiIndex n d) ℂ :=
  fun α β =>
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm β.1)
      (∏ i : Fin n, (∑ j : Fin n, MvPolynomial.C (T i j) * MvPolynomial.X j) ^ α.1 i)

private lemma isHomogeneous_linear_prod {n d : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (α : MultiIndex n d) :
    (∏ i : Fin n, (∑ j : Fin n, MvPolynomial.C (T i j) * MvPolynomial.X j) ^ α.1 i).IsHomogeneous d := by
  have h : (∏ i : Fin n, (∑ j : Fin n, MvPolynomial.C (T i j) * MvPolynomial.X j) ^ α.1 i).IsHomogeneous
      (∑ i : Fin n, α.1 i) := by
    refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ => ?_
    have h1 : (∑ j : Fin n, MvPolynomial.C (T i j) * MvPolynomial.X j).IsHomogeneous 1 := by
      refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ => ?_
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (T i j)).mul (MvPolynomial.isHomogeneous_X ℂ j)
    simpa using h1.pow (α.1 i)
  rwa [multiIndex_sum α] at h

private lemma mulVec_veronese_rho {n d : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    (rho (d := d) T).mulVec (veronese (d := d) z) = veronese (d := d) (T.mulVec z) := by
  funext α
  set P : MvPolynomial (Fin n) ℂ :=
    ∏ i : Fin n, (∑ j : Fin n, MvPolynomial.C (T i j) * MvPolynomial.X j) ^ α.1 i
  have hhom : P.IsHomogeneous d := isHomogeneous_linear_prod T α
  have heval1 : MvPolynomial.eval z P = veronese (d := d) (T.mulVec z) α := by
    simp only [P, veronese, Matrix.mulVec, dotProduct, map_prod, map_pow, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [← heval1, MvPolynomial.eval_eq']
  simp only [Matrix.mulVec, dotProduct, rho, veronese]
  have hsub : P.support ⊆ (Finset.univ : Finset (MultiIndex n d)).image
      (fun β : MultiIndex n d => Finsupp.equivFunOnFinite.symm β.1) := by
    intro μ hμ
    have hdeg : ∑ i : Fin n, μ i = d := by
      have h0 : MvPolynomial.coeff μ P ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
      have htot := hhom h0
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using htot
    rw [Finset.mem_image]
    refine ⟨⟨fun i => μ i, mem_multiIndexFinset_iff.mpr hdeg⟩, Finset.mem_univ _, ?_⟩
    ext i; simp
  symm
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun β _ => by simp [P]
    · intro β₁ _ β₂ _ heq
      apply Subtype.ext
      exact Finsupp.equivFunOnFinite.symm.injective heq
  · intro μ _ hμ
    simp only [MvPolynomial.mem_support_iff, not_not] at hμ
    simp [hμ]

private lemma eq_of_mulVec_veronese {n d : ℕ}
    {M₁ M₂ : Matrix (MultiIndex n d) (MultiIndex n d) ℂ}
    (h : ∀ z : Fin n → ℂ, M₁.mulVec (veronese z) = M₂.mulVec (veronese z)) :
    M₁ = M₂ := by
  ext α β
  let P₁ : MvPolynomial (Fin n) ℂ :=
    ∑ γ : MultiIndex n d, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ.1) (M₁ α γ)
  let P₂ : MvPolynomial (Fin n) ℂ :=
    ∑ γ : MultiIndex n d, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ.1) (M₂ α γ)
  have hpeq : P₁ = P₂ := by
    apply MvPolynomial.funext
    intro z
    have hz := congrFun (h z) α
    have hev : ∀ (M : Matrix (MultiIndex n d) (MultiIndex n d) ℂ),
        MvPolynomial.eval z
          (∑ γ : MultiIndex n d, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ.1) (M α γ)) =
        M.mulVec (veronese z) α := by
      intro M
      simp only [map_sum, MvPolynomial.eval_monomial, Matrix.mulVec, dotProduct, veronese]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp
    exact (hev M₁).trans (hz.trans (hev M₂).symm)
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm β.1)) hpeq
  have hget : ∀ (M : Matrix (MultiIndex n d) (MultiIndex n d) ℂ),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm β.1)
        (∑ γ : MultiIndex n d, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ.1) (M α γ)) =
      M α β := by
    intro M
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single β]
    · simp [MvPolynomial.coeff_monomial]
    · intro γ _ hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      exact hne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq))
    · intro hb; exact (hb (Finset.mem_univ β)).elim
  rw [hget M₁, hget M₂] at hcoeff
  exact hcoeff

private lemma eq_of_bilin_veronese {n d : ℕ}
    {M₁ M₂ : Matrix (MultiIndex n d) (MultiIndex n d) ℂ}
    (h : ∀ u w : Fin n → ℂ,
      veronese u ⬝ᵥ M₁.mulVec (veronese w) = veronese u ⬝ᵥ M₂.mulVec (veronese w)) :
    M₁ = M₂ := by
  apply eq_of_mulVec_veronese
  intro w
  funext α
  have hvec : ∀ u : Fin n → ℂ,
      (M₁.mulVec (veronese w)) ⬝ᵥ veronese u = (M₂.mulVec (veronese w)) ⬝ᵥ veronese u := by
    intro u
    rw [dotProduct_comm, h u w, dotProduct_comm]
  let P₁ : MvPolynomial (Fin n) ℂ :=
    ∑ γ : MultiIndex n d,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ.1) (M₁.mulVec (veronese w) γ)
  let P₂ : MvPolynomial (Fin n) ℂ :=
    ∑ γ : MultiIndex n d,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ.1) (M₂.mulVec (veronese w) γ)
  have hpeq : P₁ = P₂ := by
    apply MvPolynomial.funext
    intro u
    have hev : ∀ (v : MultiIndex n d → ℂ),
        MvPolynomial.eval u
          (∑ γ : MultiIndex n d, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ.1) (v γ)) =
        v ⬝ᵥ veronese u := by
      intro v
      simp only [map_sum, MvPolynomial.eval_monomial, dotProduct, veronese]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp
    exact (hev _).trans ((hvec u).trans (hev _).symm)
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α.1)) hpeq
  have hget : ∀ (v : MultiIndex n d → ℂ),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α.1)
        (∑ γ : MultiIndex n d, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ.1) (v γ)) =
      v α := by
    intro v
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
    · simp [MvPolynomial.coeff_monomial]
    · intro γ _ hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      exact hne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq))
    · intro ha; exact (ha (Finset.mem_univ α)).elim
  rw [hget _, hget _] at hcoeff
  exact hcoeff

private lemma rho_mul {n d : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) ℂ) :
    rho (d := d) (T₁ * T₂) = rho T₁ * rho T₂ := by
  apply eq_of_mulVec_veronese
  intro z
  rw [mulVec_veronese_rho, ← Matrix.mulVec_mulVec, ← mulVec_veronese_rho,
    ← mulVec_veronese_rho, Matrix.mulVec_mulVec]

private lemma rho_one {n d : ℕ} :
    rho (d := d) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  apply eq_of_mulVec_veronese
  intro z
  rw [mulVec_veronese_rho, Matrix.one_mulVec, Matrix.one_mulVec]

private noncomputable def factDiag (n d : ℕ) : Matrix (MultiIndex n d) (MultiIndex n d) ℂ :=
  Matrix.diagonal (fun α => ∏ i : Fin n, ((α.1 i).factorial : ℂ))

private noncomputable def invFactDiag (n d : ℕ) : Matrix (MultiIndex n d) (MultiIndex n d) ℂ :=
  Matrix.diagonal (fun α => (∏ i : Fin n, ((α.1 i).factorial : ℂ))⁻¹)

private lemma factDiag_mul_invFactDiag (n d : ℕ) :
    factDiag n d * invFactDiag n d = 1 := by
  ext α β
  simp only [factDiag, invFactDiag, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases h : α = β
  · subst h
    simp [mul_inv_cancel₀ (prod_factorial_ne_zero_complex α.1)]
  · simp [h]

private lemma invFactDiag_mul_factDiag (n d : ℕ) :
    invFactDiag n d * factDiag n d = 1 := by
  ext α β
  simp only [factDiag, invFactDiag, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases h : α = β
  · subst h
    simp [inv_mul_cancel₀ (prod_factorial_ne_zero_complex α.1)]
  · simp [h]

private lemma invFactDiag_transpose (n d : ℕ) : (invFactDiag n d)ᵀ = invFactDiag n d := by
  simp [invFactDiag]

private lemma veroneseScaled_dot_veronese {n d : ℕ} (u x : Fin n → ℂ) :
    ((invFactDiag n d).mulVec (veronese u)) ⬝ᵥ veronese x =
      ((d.factorial : ℂ)⁻¹) * (u ⬝ᵥ x) ^ d := by
  have h := sum_pow_div_factorial (R := ℂ) (fun i : Fin n => u i * x i) d
  change (((d.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (∑ i : Fin n, u i * x i) ^ d =
    ∑ α : MultiIndex n d,
      (((∏ i : Fin n, ((α.1 i).factorial : ℝ))⁻¹ : ℝ) : ℂ) *
        ∏ i : Fin n, (u i * x i) ^ α.1 i at h
  have h1 : (((d.factorial : ℝ)⁻¹ : ℝ) : ℂ) = ((d.factorial : ℂ)⁻¹) := by simp
  rw [h1] at h
  simp only [dotProduct]
  rw [h]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [invFactDiag, Matrix.mulVec_diagonal, veronese]
  rw [Complex.ofReal_inv, Complex.ofReal_prod]
  have hp1 : ∏ i : Fin n, (((α.1 i).factorial : ℝ) : ℂ) =
      ∏ i : Fin n, ((α.1 i).factorial : ℂ) := by
    refine Finset.prod_congr rfl fun i _ => by simp
  have hp2 : ∏ i : Fin n, (u i * x i) ^ α.1 i =
      (∏ i : Fin n, u i ^ α.1 i) * (∏ i : Fin n, x i ^ α.1 i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => mul_pow _ _ _
  rw [hp1, hp2]
  ring

private lemma rho_transpose_conj {n d : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) :
    (invFactDiag n d * rho (d := d) S * factDiag n d)ᵀ = rho (d := d) Sᵀ := by
  have hbilin :
      invFactDiag n d * (invFactDiag n d * rho (d := d) S * factDiag n d)ᵀ =
      invFactDiag n d * rho (d := d) Sᵀ := by
    apply eq_of_bilin_veronese
    intro u x
    have hL :
        veronese u ⬝ᵥ (invFactDiag n d * (invFactDiag n d * rho (d := d) S * factDiag n d)ᵀ).mulVec
          (veronese x) =
        ((invFactDiag n d).mulVec (veronese (S.mulVec u))) ⬝ᵥ veronese x := by
      have h1 :
          ((invFactDiag n d * rho (d := d) S * factDiag n d) * invFactDiag n d).mulVec (veronese u) =
          (invFactDiag n d).mulVec (veronese (S.mulVec u)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, factDiag_mul_invFactDiag, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, mulVec_veronese_rho]
      rw [← h1]
      have htr : ((invFactDiag n d * rho (d := d) S * factDiag n d) * invFactDiag n d)ᵀ =
          invFactDiag n d * (invFactDiag n d * rho (d := d) S * factDiag n d)ᵀ := by
        rw [Matrix.transpose_mul, invFactDiag_transpose]
      rw [← htr, dotProduct_transpose_mulVec]
    have hR :
        veronese u ⬝ᵥ (invFactDiag n d * rho (d := d) Sᵀ).mulVec (veronese x) =
        ((invFactDiag n d).mulVec (veronese u)) ⬝ᵥ veronese (Sᵀ.mulVec x) := by
      rw [← Matrix.mulVec_mulVec, mulVec_veronese_rho]
      conv_lhs => rw [← invFactDiag_transpose n d]
      exact dotProduct_transpose_mulVec _ _ _
    rw [hL, hR, veroneseScaled_dot_veronese, veroneseScaled_dot_veronese]
    congr 2
    exact mulVec_dotProduct S u x
  have hmul := congrArg (fun M => factDiag n d * M) hbilin
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, factDiag_mul_invFactDiag, Matrix.one_mul,
    Matrix.one_mul] at hmul
  exact hmul

private lemma isHomogeneous_quadFormC_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) :
    ((quadFormC M) ^ d).IsHomogeneous (2 * d) := by
  have h2 : (quadFormC M).IsHomogeneous 2 := by
    unfold quadFormC
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ => ?_
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ => ?_
    have h1 := ((MvPolynomial.isHomogeneous_C (Fin n) (M i j)).mul
      (MvPolynomial.isHomogeneous_X ℂ i)).mul (MvPolynomial.isHomogeneous_X ℂ j)
    simpa using h1
  simpa [mul_comm] using h2.pow d

private lemma coeff_prod_linear_pow {n d : ℕ} (u w : Fin n → ℂ) (μ : Fin n →₀ ℕ)
    (hμ : ∑ i : Fin n, μ i = 2 * d) :
    Polynomial.coeff
      (∏ i : Fin n, (Polynomial.X * Polynomial.C (u i) + Polynomial.C (w i)) ^ μ i) d =
    ∑ α : MultiIndex n d, ∑ β : MultiIndex n d,
      if (fun i => α.1 i + β.1 i) = (fun i => μ i) then
        (∏ i : Fin n, ((α.1 i + β.1 i).factorial : ℂ)) *
          ((∏ i : Fin n, ((α.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, u i ^ α.1 i) *
          ((∏ i : Fin n, ((β.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, w i ^ β.1 i)
      else 0 := by
  have hbin : ∀ i : Fin n,
      (Polynomial.X * Polynomial.C (u i) + Polynomial.C (w i)) ^ μ i =
      ∑ k ∈ Finset.range (μ i + 1),
        Polynomial.C ((((μ i).choose k : ℕ) : ℂ) * u i ^ k * w i ^ (μ i - k)) *
          Polynomial.X ^ k := by
    intro i
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ← map_pow, map_mul, map_mul, Polynomial.C_eq_natCast]
    ring
  simp_rw [hbin]
  rw [Finset.prod_univ_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ f : Fin n → ℕ,
      Polynomial.coeff
        (∏ i : Fin n,
          Polynomial.C ((((μ i).choose (f i) : ℕ) : ℂ) * u i ^ f i * w i ^ (μ i - f i)) *
            Polynomial.X ^ f i) d =
      if ∑ i : Fin n, f i = d then
        ∏ i : Fin n, ((((μ i).choose (f i) : ℕ) : ℂ) * u i ^ f i * w i ^ (μ i - f i))
      else 0 := by
    intro f
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : d = ∑ i : Fin n, f i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hrhs :
      (∑ α : MultiIndex n d, ∑ β : MultiIndex n d,
        if (fun i => α.1 i + β.1 i) = (fun i => μ i) then
          (∏ i : Fin n, ((α.1 i + β.1 i).factorial : ℂ)) *
            ((∏ i : Fin n, ((α.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, u i ^ α.1 i) *
            ((∏ i : Fin n, ((β.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, w i ^ β.1 i)
        else 0) =
      ∑ α ∈ (Finset.univ : Finset (MultiIndex n d)).filter (fun α => ∀ i : Fin n, α.1 i ≤ μ i),
        (∏ i : Fin n, ((μ i).factorial : ℂ)) *
          ((∏ i : Fin n, ((α.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, u i ^ α.1 i) *
          ((∏ i : Fin n, (((μ i - α.1 i)).factorial : ℂ))⁻¹ * ∏ i : Fin n, w i ^ (μ i - α.1 i)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hle : ∀ i : Fin n, α.1 i ≤ μ i
    · rw [if_pos hle]
      have hβsum : ∑ i : Fin n, (μ i - α.1 i) = d := by
        have hadd : ∑ i : Fin n, (μ i - α.1 i) + ∑ i : Fin n, α.1 i = ∑ i : Fin n, μ i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
        rw [multiIndex_sum α, hμ] at hadd
        omega
      let β₀ : MultiIndex n d := ⟨fun i => μ i - α.1 i, mem_multiIndexFinset_iff.mpr hβsum⟩
      rw [Finset.sum_eq_single β₀]
      · have heq : (fun i => α.1 i + β₀.1 i) = (fun i => μ i) :=
          funext fun i => Nat.add_sub_of_le (hle i)
        rw [if_pos heq]
        congr 2
        refine Finset.prod_congr rfl fun i _ => by rw [Nat.add_sub_of_le (hle i)]
      · intro β _ hne
        rw [if_neg]
        intro heq
        apply hne
        apply Subtype.ext
        funext i
        have hi := congrFun heq i
        dsimp only [β₀]
        omega
      · intro hb; exact (hb (Finset.mem_univ β₀)).elim
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [if_neg]
      intro heq
      apply hle
      intro i
      have hi := congrFun heq i
      omega
  rw [hrhs]
  refine Finset.sum_bij
    (fun f hf =>
      (⟨f, mem_multiIndexFinset_iff.mpr (Finset.mem_filter.mp hf).2⟩ : MultiIndex n d))
    ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_univ,
      true_and] at hf ⊢
    intro i
    have := hf.1 i
    omega
  · intro f₁ _ f₂ _ heq
    exact congrArg Subtype.val heq
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    refine ⟨α.1, ?_, rfl⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun i => by have := hα i; omega, multiIndex_sum α⟩
  · intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hf
    have hchoose : ∀ i : Fin n,
        (((μ i).choose (f i) : ℕ) : ℂ) =
        ((μ i).factorial : ℂ) * (((f i).factorial : ℂ)⁻¹) * ((((μ i - f i).factorial : ℂ)⁻¹)) := by
      intro i
      have hle : f i ≤ μ i := by have := hf.1 i; omega
      have hnat := Nat.choose_mul_factorial_mul_factorial hle
      have hcast : (((μ i).choose (f i) : ℕ) : ℂ) * ((f i).factorial : ℂ) *
          (((μ i - f i).factorial : ℂ)) = ((μ i).factorial : ℂ) := by
        exact_mod_cast hnat
      have hf1 : ((f i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (((μ i - f i).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hf1, hf2]
      linear_combination hcast
    calc
      ∏ i : Fin n, ((((μ i).choose (f i) : ℕ) : ℂ) * u i ^ f i * w i ^ (μ i - f i))
          = ∏ i : Fin n, (((μ i).factorial : ℂ) *
              ((((f i).factorial : ℂ)⁻¹) * u i ^ f i) *
              ((((μ i - f i).factorial : ℂ)⁻¹) * w i ^ (μ i - f i))) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hchoose i]; ring
      _ = (∏ i : Fin n, ((μ i).factorial : ℂ)) *
            ((∏ i : Fin n, ((f i).factorial : ℂ))⁻¹ * ∏ i : Fin n, u i ^ f i) *
            ((∏ i : Fin n, (((μ i - f i)).factorial : ℂ))⁻¹ * ∏ i : Fin n, w i ^ (μ i - f i)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_inv_distrib]

private lemma coeff_eval_quadFormC_pow {n d : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (u w : Fin n → ℂ) :
    Polynomial.coeff
      (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (u i) + Polynomial.C (w i))
        ((quadFormC M) ^ d)) d =
    ((invFactDiag n d).mulVec (veronese u)) ⬝ᵥ
      ((hankelMatrixC M d).mulVec ((invFactDiag n d).mulVec (veronese w))) := by
  set P : MvPolynomial (Fin n) ℂ := (quadFormC M) ^ d
  have hhom : P.IsHomogeneous (2 * d) := isHomogeneous_quadFormC_pow M d
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hstep :
      ∑ μ ∈ P.support,
        Polynomial.coeff
          (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (u i) + Polynomial.C (w i))
            (MvPolynomial.monomial μ (MvPolynomial.coeff μ P))) d =
      ∑ μ ∈ P.support,
        MvPolynomial.coeff μ P *
          ∑ α : MultiIndex n d, ∑ β : MultiIndex n d,
            if (fun i => α.1 i + β.1 i) = (fun i => μ i) then
              (∏ i : Fin n, ((α.1 i + β.1 i).factorial : ℂ)) *
                ((∏ i : Fin n, ((α.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, u i ^ α.1 i) *
                ((∏ i : Fin n, ((β.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, w i ^ β.1 i)
            else 0 := by
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [MvPolynomial.aeval_monomial]
    change Polynomial.coeff
      (Polynomial.C (MvPolynomial.coeff μ P) *
        μ.prod (fun i k => (Polynomial.X * Polynomial.C (u i) + Polynomial.C (w i)) ^ k)) d = _
    rw [Polynomial.coeff_C_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    have hdeg : ∑ i : Fin n, μ i = 2 * d := by
      have h0 : MvPolynomial.coeff μ P ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hhom h0
    rw [coeff_prod_linear_pow u w μ hdeg]
  rw [hstep]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ α : MultiIndex n d, ∑ μ ∈ P.support, ∑ β : MultiIndex n d,
        MvPolynomial.coeff μ P *
          (if (fun i => α.1 i + β.1 i) = (fun i => μ i) then
            (∏ i : Fin n, ((α.1 i + β.1 i).factorial : ℂ)) *
              ((∏ i : Fin n, ((α.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, u i ^ α.1 i) *
              ((∏ i : Fin n, ((β.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, w i ^ β.1 i)
          else 0) =
      ((invFactDiag n d).mulVec (veronese u)) ⬝ᵥ
        ((hankelMatrixC M d).mulVec ((invFactDiag n d).mulVec (veronese w))) := by
    have hmuld : ∀ v : MultiIndex n d → ℂ,
        (invFactDiag n d).mulVec v =
          fun α => (∏ i : Fin n, ((α.1 i).factorial : ℂ))⁻¹ * v α :=
      fun v => funext fun α => by simp [invFactDiag, Matrix.mulVec_diagonal]
    rw [hmuld, hmuld]
    simp only [dotProduct, Matrix.mulVec, hankelMatrixC, veronese]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    set γ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => α.1 i + β.1 i)
    by_cases hγ : γ ∈ P.support
    · rw [Finset.sum_eq_single γ]
      · have heq : (fun i => α.1 i + β.1 i) = (fun i => γ i) := by ext i; simp [γ]
        rw [if_pos heq]
        ring
      · intro μ _ hne
        rw [if_neg]
        · ring
        · intro heq
          apply hne
          ext i
          exact (congrFun heq i).symm
      · intro h; exact (h hγ).elim
    · have h0 : MvPolynomial.coeff γ P = 0 := by
        simpa [MvPolynomial.mem_support_iff] using hγ
      have hsum0 :
          ∑ μ ∈ P.support,
            MvPolynomial.coeff μ P *
              (if (fun i => α.1 i + β.1 i) = (fun i => μ i) then
                (∏ i : Fin n, ((α.1 i + β.1 i).factorial : ℂ)) *
                  ((∏ i : Fin n, ((α.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, u i ^ α.1 i) *
                  ((∏ i : Fin n, ((β.1 i).factorial : ℂ))⁻¹ * ∏ i : Fin n, w i ^ β.1 i)
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun μ hμ => ?_
        rw [if_neg]
        · ring
        · intro heq
          apply hγ
          have hμeq : μ = γ := by ext i; exact (congrFun heq i).symm
          rwa [← hμeq]
      rw [hsum0, h0]
      ring
  exact hswap

private lemma aeval_quadFormC_transpose_mul_self {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → Polynomial ℂ) :
    MvPolynomial.aeval v (quadFormC (Sᵀ * S)) =
      MvPolynomial.aeval (fun k => ∑ i : Fin n, Polynomial.C (S k i) * v i)
        (quadFormC (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  unfold quadFormC
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Polynomial.algebraMap_eq]
  have hrhs :
      ∑ k : Fin n, ∑ l : Fin n,
        Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) k l) *
          (∑ i : Fin n, Polynomial.C (S k i) * v i) *
          (∑ j : Fin n, Polynomial.C (S l j) * v j) =
      ∑ k : Fin n,
        (∑ i : Fin n, Polynomial.C (S k i) * v i) *
          (∑ j : Fin n, Polynomial.C (S k j) * v j) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      simp [Matrix.one_apply_ne (Ne.symm hlk)]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hrhs]
  have hlhs :
      ∑ i : Fin n, ∑ j : Fin n,
        Polynomial.C ((Sᵀ * S) i j) * v i * v j =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        Polynomial.C (S k i) * v i * (Polynomial.C (S k j) * v j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, Finset.sum_mul, map_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlhs]
  have h1 :
      ∑ k : Fin n,
        (∑ i : Fin n, Polynomial.C (S k i) * v i) *
          (∑ j : Fin n, Polynomial.C (S k j) * v j) =
      ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        Polynomial.C (S k i) * v i * (Polynomial.C (S k j) * v j) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [h1]
  have hinner :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        Polynomial.C (S k i) * v i * (Polynomial.C (S k j) * v j) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
        Polynomial.C (S k i) * v i * (Polynomial.C (S k j) * v j) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hinner, Finset.sum_comm]

private lemma hankelMatrixC_transpose_mul_self {n d : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) :
    hankelMatrixC (Sᵀ * S) d =
      rho (d := d) Sᵀ * hankelMatrixC (1 : Matrix (Fin n) (Fin n) ℂ) d * (rho (d := d) Sᵀ)ᵀ := by
  have hbilin :
      invFactDiag n d * hankelMatrixC (Sᵀ * S) d * invFactDiag n d =
      invFactDiag n d * (rho (d := d) Sᵀ * hankelMatrixC 1 d * (rho (d := d) Sᵀ)ᵀ) *
        invFactDiag n d := by
    apply eq_of_bilin_veronese
    intro u w
    have hL :
        veronese u ⬝ᵥ
          (invFactDiag n d * hankelMatrixC (Sᵀ * S) d * invFactDiag n d).mulVec (veronese w) =
        ((invFactDiag n d).mulVec (veronese u)) ⬝ᵥ
          ((hankelMatrixC (Sᵀ * S) d).mulVec ((invFactDiag n d).mulVec (veronese w))) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, invFactDiag_transpose]
    rw [hL, ← coeff_eval_quadFormC_pow]
    have haeval :
        MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (u i) + Polynomial.C (w i))
          ((quadFormC (Sᵀ * S)) ^ d) =
        MvPolynomial.aeval
          (fun k => Polynomial.X * Polynomial.C ((S.mulVec u) k) + Polynomial.C ((S.mulVec w) k))
          ((quadFormC (1 : Matrix (Fin n) (Fin n) ℂ)) ^ d) := by
      rw [map_pow, map_pow, aeval_quadFormC_transpose_mul_self]
      congr 1
      refine congrArg (fun f => MvPolynomial.aeval f (quadFormC (1 : Matrix (Fin n) (Fin n) ℂ))) ?_
      funext k
      simp only [Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum, map_mul, mul_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [haeval, coeff_eval_quadFormC_pow]
    set M := invFactDiag n d * rho (d := d) S * factDiag n d
    have hMt : Mᵀ = rho (d := d) Sᵀ := rho_transpose_conj S
    have hMu : ∀ v : Fin n → ℂ,
        (invFactDiag n d).mulVec (veronese (S.mulVec v)) =
        M.mulVec ((invFactDiag n d).mulVec (veronese v)) := by
      intro v
      rw [Matrix.mulVec_mulVec]
      have h1 : M * invFactDiag n d = invFactDiag n d * rho (d := d) S := by
        simp only [M, Matrix.mul_assoc, factDiag_mul_invFactDiag, Matrix.mul_one]
      rw [h1, ← Matrix.mulVec_mulVec, mulVec_veronese_rho]
    rw [hMu u, hMu w]
    have hM : M = (rho (d := d) Sᵀ)ᵀ := by rw [← hMt, Matrix.transpose_transpose]
    rw [hM, mulVec_dotProduct, Matrix.transpose_transpose]
    rw [mulVec_dotProduct, invFactDiag_transpose]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h1 := congrArg (fun X => factDiag n d * X * factDiag n d) hbilin
  simp only [Matrix.mul_assoc, invFactDiag_mul_factDiag, Matrix.mul_one] at h1
  rw [← Matrix.mul_assoc (factDiag n d), ← Matrix.mul_assoc (factDiag n d),
    factDiag_mul_invFactDiag, Matrix.one_mul, Matrix.one_mul] at h1
  rw [← Matrix.mul_assoc] at h1
  exact h1

/-! ### Section 5: Householder reflection and the identity matrix case `A = 1` -/

private lemma exists_orthogonal_map_e0 {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Qᵀ * Q = 1 ∧
      Q.mulVec (Real.sqrt (x ⬝ᵥ x) • Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = x := by
  let e0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have he0_dot : e0 ⬝ᵥ e0 = 1 := by
    simp [e0, dotProduct, Pi.single_apply]
  by_cases hx : x = 0
  · subst hx
    refine ⟨1, by simp, by simp⟩
  · have hxdot : 0 < x ⬝ᵥ x := by
      have hne : ∃ i : Fin n, x i ≠ 0 := Function.ne_iff.mp hx
      rcases hne with ⟨i, hi⟩
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
    set r := Real.sqrt (x ⬝ᵥ x)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hxdot
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (le_of_lt hxdot)
    let u : Fin n → ℝ := fun i => x i / r
    have hu_dot : u ⬝ᵥ u = 1 := by
      have h1 : u ⬝ᵥ u = (x ⬝ᵥ x) / r ^ 2 := by
        simp only [u, dotProduct, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hr_sq, div_self (ne_of_gt hxdot)]
    by_cases hue : u = e0
    · refine ⟨1, by simp, ?_⟩
      funext i
      have hi := congrFun hue i
      rw [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      change r * e0 i = x i
      rw [← hi]
      dsimp only [u]
      field_simp [hr_ne]
    · let w : Fin n → ℝ := fun i => u i - e0 i
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hue
        funext i
        have hi := congrFun hw0 i
        dsimp only [w] at hi
        simp only [Pi.zero_apply] at hi
        linarith
      have hw_dot : 0 < w ⬝ᵥ w := by
        have hne : ∃ i : Fin n, w i ≠ 0 := Function.ne_iff.mp hw_ne
        rcases hne with ⟨i, hi⟩
        exact lt_of_lt_of_le (mul_self_pos.mpr hi)
          (Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i))
      have hw_dot_ne : w ⬝ᵥ w ≠ 0 := ne_of_gt hw_dot
      let Q : Matrix (Fin n) (Fin n) ℝ :=
        1 - Matrix.of (fun i j => (2 / (w ⬝ᵥ w)) * w i * w j)
      have hQt : Qᵀ = Q := by
        ext i j
        simp only [Q, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases h : i = j
        · subst h; ring
        · simp [h, Ne.symm h]; ring
      have hQQ : Qᵀ * Q = 1 := by
        rw [hQt]
        ext i j
        simp only [Q, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
        have hsum1 :
            ∑ k : Fin n,
              ((if i = k then (1 : ℝ) else 0) - 2 / (w ⬝ᵥ w) * w i * w k) *
              ((if k = j then (1 : ℝ) else 0) - 2 / (w ⬝ᵥ w) * w k * w j) =
            (if i = j then (1 : ℝ) else 0) -
              2 / (w ⬝ᵥ w) * w i * w j -
              2 / (w ⬝ᵥ w) * w i * w j +
              (2 / (w ⬝ᵥ w)) ^ 2 * w i * w j * (w ⬝ᵥ w) := by
          have hexp : ∀ k : Fin n,
              ((if i = k then (1 : ℝ) else 0) - 2 / (w ⬝ᵥ w) * w i * w k) *
              ((if k = j then (1 : ℝ) else 0) - 2 / (w ⬝ᵥ w) * w k * w j) =
              ((if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) -
              ((if i = k then (1 : ℝ) else 0) * (2 / (w ⬝ᵥ w) * w k * w j)) -
              ((2 / (w ⬝ᵥ w) * w i * w k) * (if k = j then (1 : ℝ) else 0)) +
              ((2 / (w ⬝ᵥ w)) ^ 2 * w i * w j * (w k * w k)) := fun k => by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hs1 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
              if i = j then (1 : ℝ) else 0 := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Ne.symm hki]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          have hs2 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (2 / (w ⬝ᵥ w) * w k * w j) =
              2 / (w ⬝ᵥ w) * w i * w j := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Ne.symm hki]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          have hs3 : ∑ k : Fin n, (2 / (w ⬝ᵥ w) * w i * w k) * (if k = j then (1 : ℝ) else 0) =
              2 / (w ⬝ᵥ w) * w i * w j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj]
            · intro hj; exact (hj (Finset.mem_univ j)).elim
          have hs4 : ∑ k : Fin n, (2 / (w ⬝ᵥ w)) ^ 2 * w i * w j * (w k * w k) =
              (2 / (w ⬝ᵥ w)) ^ 2 * w i * w j * (w ⬝ᵥ w) := by
            rw [← Finset.mul_sum]; rfl
          rw [hs1, hs2, hs3, hs4]
        rw [hsum1]
        field_simp [hw_dot_ne]
        ring
      have hQe0 : Q.mulVec e0 = u := by
        have hww : w ⬝ᵥ w = 2 * (1 - u ⬝ᵥ e0) := by
          have h1 : w ⬝ᵥ w = u ⬝ᵥ u - 2 * (u ⬝ᵥ e0) + e0 ⬝ᵥ e0 := by
            simp only [w, dotProduct]
            have h2 : ∑ i : Fin n, (u i - e0 i) * (u i - e0 i) =
                ∑ i : Fin n, (u i * u i - 2 * (u i * e0 i) + e0 i * e0 i) :=
              Finset.sum_congr rfl fun i _ => by ring
            rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [h1, hu_dot, he0_dot]; ring
        have hwe0 : w ⬝ᵥ e0 = -(1 - u ⬝ᵥ e0) := by
          have h1 : w ⬝ᵥ e0 = u ⬝ᵥ e0 - e0 ⬝ᵥ e0 := by
            simp only [w, dotProduct]
            have h2 : ∑ i : Fin n, (u i - e0 i) * e0 i =
                ∑ i : Fin n, (u i * e0 i - e0 i * e0 i) :=
              Finset.sum_congr rfl fun i _ => by ring
            rw [h2, Finset.sum_sub_distrib]
          rw [h1, he0_dot]; ring
        rw [show Q.mulVec e0 = e0 - (Matrix.of (fun i j => (2 / (w ⬝ᵥ w)) * w i * w j)).mulVec e0 by
          simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec]]
        funext i
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
        have hs : ∑ j : Fin n, (2 / (w ⬝ᵥ w)) * w i * w j * e0 j =
            (2 / (w ⬝ᵥ w)) * w i * (w ⬝ᵥ e0) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [show (∑ j : Fin n, 2 / (∑ k : Fin n, w k * w k) * w i * w j * e0 j) =
            ∑ j : Fin n, (2 / (w ⬝ᵥ w)) * w i * w j * e0 j from rfl, hs, hwe0, hww]
        have hne1 : 1 - u ⬝ᵥ e0 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hww
          exact hw_dot_ne hww
        field_simp [hne1]
        dsimp only [w]
        ring
      refine ⟨Q, hQQ, ?_⟩
      rw [Matrix.mulVec_smul, hQe0]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, u]
      field_simp [hr_ne]

private lemma inv_map_ofReal {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hU : IsUnit M.det) :
    (M⁻¹).map Complex.ofReal = (M.map Complex.ofReal)⁻¹ := by
  have hmul : (M.map Complex.ofReal) * (M⁻¹).map Complex.ofReal = 1 := by
    rw [← mat_map_mul_ofReal, Matrix.mul_nonsing_inv M hU, mat_map_one_ofReal]
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma hankelMatrix_one_identity_complex {n d : ℕ} (hn : 0 < n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z : Fin n → ℂ,
      veronese z ⬝ᵥ ((hankelMatrix (1 : Matrix (Fin n) (Fin n) ℝ) d)⁻¹.map Complex.ofReal).mulVec
        (veronese z) =
      (c : ℂ) * (z ⬝ᵥ z) ^ d := by
  set B₁ := hankelMatrix (1 : Matrix (Fin n) (Fin n) ℝ) d
  have hU₁ : IsUnit B₁.det := isUnit_det_hankelMatrix_one n d
  set B₁C : Matrix (MultiIndex n d) (MultiIndex n d) ℂ := B₁.map Complex.ofReal
  have hB₁C_eq : B₁C = hankelMatrixC (1 : Matrix (Fin n) (Fin n) ℂ) d := by
    simpa [B₁C, B₁, mat_inv_one, mat_map_one_ofReal] using
      hankelMatrix_map_ofReal (1 : Matrix (Fin n) (Fin n) ℝ) d
  have hU₁C : IsUnit B₁C.det := by
    rw [mat_det_map_ofReal]
    exact hU₁.map Complex.ofRealHom
  have hinv_orth : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 →
      ∀ x : Fin n → ℝ,
        veronese (fun i => ((Q.mulVec x) i : ℂ)) ⬝ᵥ
          B₁C⁻¹.mulVec (veronese (fun i => ((Q.mulVec x) i : ℂ))) =
        veronese (fun i => (x i : ℂ)) ⬝ᵥ B₁C⁻¹.mulVec (veronese (fun i => (x i : ℂ))) := by
    intro Q hQ x
    set QC : Matrix (Fin n) (Fin n) ℂ := Q.map Complex.ofReal
    have hQCt : QCᵀ * QC = 1 := by
      have h1 : QCᵀ * QC = (Qᵀ * Q).map Complex.ofReal := by
        rw [mat_map_mul_ofReal, Matrix.transpose_map]
      rw [h1, hQ, mat_map_one_ofReal]
    have hQC_mul : QC * QCᵀ = 1 := by
      have hUQC : IsUnit QC.det := by
        rw [isUnit_iff_ne_zero]
        exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hQCt, Matrix.det_one])
      have hinv : QC⁻¹ = QCᵀ := Matrix.inv_eq_left_inv hQCt
      rw [← hinv]
      exact Matrix.mul_nonsing_inv QC hUQC
    have hcong := hankelMatrixC_transpose_mul_self (d := d) QC
    rw [hQCt, ← hB₁C_eq] at hcong
    have hrho_inv_l : rho (d := d) QC * rho (d := d) QCᵀ = 1 := by
      rw [← rho_mul, hQC_mul, rho_one]
    have hrho_inv_r : rho (d := d) QCᵀ * rho (d := d) QC = 1 := by
      rw [← rho_mul, hQCt, rho_one]
    have hB₁C_inv : (rho (d := d) QC)ᵀ * B₁C⁻¹ * rho (d := d) QC = B₁C⁻¹ := by
      have hmul : B₁C * ((rho (d := d) QC)ᵀ * B₁C⁻¹ * rho (d := d) QC) = 1 := by
        calc
          B₁C * ((rho (d := d) QC)ᵀ * B₁C⁻¹ * rho (d := d) QC)
              = (rho (d := d) QCᵀ * B₁C * (rho (d := d) QCᵀ)ᵀ) *
                  ((rho (d := d) QC)ᵀ * B₁C⁻¹ * rho (d := d) QC) := by
                rw [← hcong]
          _ = rho (d := d) QCᵀ * B₁C * ((rho (d := d) QCᵀ)ᵀ * (rho (d := d) QC)ᵀ) * B₁C⁻¹ *
                  rho (d := d) QC := by
                simp only [Matrix.mul_assoc]
          _ = rho (d := d) QCᵀ * B₁C * (rho (d := d) QC * rho (d := d) QCᵀ)ᵀ * B₁C⁻¹ *
                rho (d := d) QC := by
                rw [← Matrix.transpose_mul]
          _ = rho (d := d) QCᵀ * (B₁C * B₁C⁻¹) * rho (d := d) QC := by
                rw [hrho_inv_l, Matrix.transpose_one, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = 1 := by
                rw [Matrix.mul_nonsing_inv B₁C hU₁C, Matrix.mul_one, hrho_inv_r]
      exact (Matrix.inv_eq_right_inv hmul).symm
    have hQx : (fun i => ((Q.mulVec x) i : ℂ)) = QC.mulVec (fun i => (x i : ℂ)) := by
      funext i
      simp [QC, Matrix.mulVec, dotProduct]
    rw [hQx, ← mulVec_veronese_rho, mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hB₁C_inv]
  let e0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  let v0 : MultiIndex n d → ℝ := fun α => ∏ i : Fin n, e0 i ^ α.1 i
  set c : ℝ := v0 ⬝ᵥ B₁⁻¹.mulVec v0
  have hv0_ne : v0 ≠ 0 := by
    let α₀ : MultiIndex n d := ⟨Pi.single ⟨0, hn⟩ d, mem_multiIndexFinset_iff.mpr (by simp)⟩
    intro h0
    have hval : v0 α₀ = 0 := congrFun h0 α₀
    have h1 : v0 α₀ = 1 := by
      dsimp only [v0]
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp [e0, α₀]
      · simp [e0, α₀, Pi.single_eq_of_ne hi]
    rw [h1] at hval
    exact one_ne_zero hval
  have hc_pos : 0 < c := hankelMatrix_one_inv_posDef v0 hv0_ne
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hreal : ∀ x : Fin n → ℝ,
      (fun α : MultiIndex n d => ∏ i : Fin n, x i ^ α.1 i) ⬝ᵥ
        B₁⁻¹.mulVec (fun α : MultiIndex n d => ∏ i : Fin n, x i ^ α.1 i) =
      c * (x ⬝ᵥ x) ^ d := by
    intro x
    obtain ⟨Q, hQ, hQx⟩ := exists_orthogonal_map_e0 hn x
    have hC := hinv_orth Q hQ (Real.sqrt (x ⬝ᵥ x) • e0)
    rw [hQx] at hC
    have hscale :
        veronese (d := d) (fun i => ((Real.sqrt (x ⬝ᵥ x) • e0) i : ℂ)) =
        ((Real.sqrt (x ⬝ᵥ x) : ℂ) ^ d) • veronese (d := d) (fun i => (e0 i : ℂ)) := by
      funext α
      simp only [veronese, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, multiIndex_sum α]
    rw [hscale, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hC
    have hsq : ((Real.sqrt (x ⬝ᵥ x) : ℂ) ^ d) * ((Real.sqrt (x ⬝ᵥ x) : ℂ) ^ d) =
        ((x ⬝ᵥ x : ℝ) : ℂ) ^ d := by
      rw [← mul_pow, ← sq, ← Complex.ofReal_pow]
      have hnn : 0 ≤ x ⬝ᵥ x :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
      rw [Real.sq_sqrt hnn]
    have hval_c :
        veronese (fun i => (e0 i : ℂ)) ⬝ᵥ B₁C⁻¹.mulVec (veronese (fun i => (e0 i : ℂ))) =
        (c : ℂ) := by
      rw [← inv_map_ofReal B₁ hU₁]
      simp only [c, v0, veronese, dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
    have hval_x :
        veronese (fun i => (x i : ℂ)) ⬝ᵥ B₁C⁻¹.mulVec (veronese (fun i => (x i : ℂ))) =
        (((fun α : MultiIndex n d => ∏ i : Fin n, x i ^ α.1 i) ⬝ᵥ
          B₁⁻¹.mulVec (fun α : MultiIndex n d => ∏ i : Fin n, x i ^ α.1 i) : ℝ) : ℂ) := by
      rw [← inv_map_ofReal B₁ hU₁]
      simp only [veronese, dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
    rw [hval_x, hval_c] at hC
    have hC' :
        (((fun α : MultiIndex n d => ∏ i : Fin n, x i ^ α.1 i) ⬝ᵥ
          B₁⁻¹.mulVec (fun α : MultiIndex n d => ∏ i : Fin n, x i ^ α.1 i) : ℝ) : ℂ) =
        ((c * (x ⬝ᵥ x) ^ d : ℝ) : ℂ) := by
      rw [hC]
      push_cast
      linear_combination (c : ℂ) * hsq
    exact Complex.ofReal_injective hC'
  let P_lhs : MvPolynomial (Fin n) ℝ :=
    ∑ α : MultiIndex n d, ∑ β : MultiIndex n d,
      MvPolynomial.C (B₁⁻¹ α β) * ∏ i : Fin n, MvPolynomial.X i ^ (α.1 i + β.1 i)
  let P_rhs : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C c * (quadForm (1 : Matrix (Fin n) (Fin n) ℝ)) ^ d
  have hpoly : P_lhs = P_rhs := by
    apply MvPolynomial.funext
    intro x
    have hL : MvPolynomial.eval x P_lhs =
        (fun α : MultiIndex n d => ∏ i : Fin n, x i ^ α.1 i) ⬝ᵥ
          B₁⁻¹.mulVec (fun α : MultiIndex n d => ∏ i : Fin n, x i ^ α.1 i) := by
      simp only [P_lhs, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      have hpow : ∏ i : Fin n, x i ^ (α.1 i + β.1 i) =
          (∏ i : Fin n, x i ^ α.1 i) * (∏ i : Fin n, x i ^ β.1 i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => pow_add _ _ _
      rw [hpow]; ring
    have hR : MvPolynomial.eval x P_rhs = c * (x ⬝ᵥ x) ^ d := by
      simp only [P_rhs, quadForm_one, map_mul, map_pow, map_sum, MvPolynomial.eval_C,
        MvPolynomial.eval_X, dotProduct, sq]
    rw [hL, hR, hreal x]
  refine ⟨c, hc_ne, ?_⟩
  intro z
  have hmap := congrArg (fun P => MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom P)) hpoly
  have hL : MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom P_lhs) =
      veronese z ⬝ᵥ (B₁⁻¹.map Complex.ofReal).mulVec (veronese z) := by
    simp only [P_lhs, map_sum, map_mul, map_prod, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct, Matrix.mulVec, Matrix.map_apply,
      veronese, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hpow : ∏ i : Fin n, z i ^ (α.1 i + β.1 i) =
        (∏ i : Fin n, z i ^ α.1 i) * (∏ i : Fin n, z i ^ β.1 i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => pow_add _ _ _
    rw [hpow]; simp [Complex.ofRealHom_eq_coe]; ring
  have hR : MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom P_rhs) =
      (c : ℂ) * (z ⬝ᵥ z) ^ d := by
    simp only [P_rhs, quadForm_one, map_mul, map_pow, map_sum, MvPolynomial.map_C,
      MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct, sq,
      Complex.ofRealHom_eq_coe]
  rw [hL, hR] at hmap
  exact hmap

/-! ### Section 6: Spectral factorization over `ℂ` and general symmetric `A` -/

private lemma exists_complex_factorization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hSymm : A.IsSymm) (hUnit : IsUnit A.det) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, IsUnit R.det ∧ Rᵀ * R = A.map Complex.ofReal := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm.eq
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUU : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using h
  have heig_ne : ∀ i : Fin n, hH.eigenvalues i ≠ 0 := by
    have hdet : A.det = U.det * (∏ i : Fin n, hH.eigenvalues i) * Uᵀ.det := by
      conv_lhs => rw [hspec]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hdet_ne : A.det ≠ 0 := hUnit.ne_zero
    rw [hdet] at hdet_ne
    have hprod_ne : (∏ i : Fin n, hH.eigenvalues i) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hdet_ne
      exact hdet_ne rfl
    exact fun i => (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  let μ : Fin n → ℂ := fun i =>
    if 0 ≤ hH.eigenvalues i then (Real.sqrt (hH.eigenvalues i) : ℂ)
    else Complex.I * (Real.sqrt (-hH.eigenvalues i) : ℂ)
  have hμ_sq : ∀ i : Fin n, μ i * μ i = (hH.eigenvalues i : ℂ) := by
    intro i
    dsimp only [μ]
    split_ifs with hle
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt hle]
    · have hneg : 0 ≤ -hH.eigenvalues i := by linarith
      calc
        Complex.I * (Real.sqrt (-hH.eigenvalues i) : ℂ) *
            (Complex.I * (Real.sqrt (-hH.eigenvalues i) : ℂ))
            = (Complex.I * Complex.I) *
                ((Real.sqrt (-hH.eigenvalues i) * Real.sqrt (-hH.eigenvalues i) : ℝ) : ℂ) := by
              push_cast; ring
        _ = (-1) * ((-hH.eigenvalues i : ℝ) : ℂ) := by
              rw [Complex.I_mul_I, Real.mul_self_sqrt hneg]
        _ = (hH.eigenvalues i : ℂ) := by
              push_cast; ring
  have hμ_ne : ∀ i : Fin n, μ i ≠ 0 := by
    intro i h0
    have h := hμ_sq i
    rw [h0, mul_zero] at h
    exact heig_ne i (Complex.ofReal_eq_zero.mp h.symm)
  let R : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal μ * Uᵀ.map Complex.ofReal
  have hR_det : IsUnit R.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_diagonal]
    have h1 : (∏ i : Fin n, μ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hμ_ne i
    have h2 : (Uᵀ.map Complex.ofReal).det ≠ 0 := by
      have hUdet : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
      have hUtne : Uᵀ.det ≠ 0 := right_ne_zero_of_mul_eq_one hUdet
      rw [mat_det_map_ofReal]
      exact Complex.ofReal_ne_zero.mpr hUtne
    exact mul_ne_zero h1 h2
  have hRtR : Rᵀ * R = A.map Complex.ofReal := by
    have h1 : Rᵀ * R =
        U.map Complex.ofReal * (Matrix.diagonal μ * Matrix.diagonal μ) * Uᵀ.map Complex.ofReal := by
      simp only [R, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_map,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    have h2 : Matrix.diagonal μ * Matrix.diagonal μ =
        (Matrix.diagonal hH.eigenvalues).map Complex.ofReal := by
      ext i j
      simp only [Matrix.diagonal_mul_diagonal, Matrix.map_apply]
      by_cases h : i = j
      · subst h; simp [hμ_sq i]
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [h1, h2, ← mat_map_mul_ofReal, ← mat_map_mul_ofReal, ← hspec]
  exact ⟨R, hR_det, hRtR⟩

private lemma main_proof : type_of% @OMA.S_mo_389678.main := by
  intro n d A hSymm hUnit
  by_cases hn : n = 0
  · subst hn
    cases d with
    | zero =>
      have hB : hankelMatrix A 0 = 1 := by
        ext α β
        have hα : α = ⟨fun i => Fin.elim0 i, mem_multiIndexFinset_iff.mpr (by simp)⟩ := by
          apply Subtype.ext; funext i; exact Fin.elim0 i
        have hβ : β = ⟨fun i => Fin.elim0 i, mem_multiIndexFinset_iff.mpr (by simp)⟩ := by
          apply Subtype.ext; funext i; exact Fin.elim0 i
        have hzero : Finsupp.equivFunOnFinite.symm (fun i : Fin 0 => α.1 i + β.1 i) = 0 := by
          ext i; exact Fin.elim0 i
        have hαβ : α = β := hα.trans hβ.symm
        subst hαβ
        simp [hankelMatrix, hankelCoeff_eq, hzero, MvPolynomial.coeff_one]
      rw [hB, Matrix.det_one, mat_inv_one]
      refine ⟨isUnit_one, 1, one_ne_zero, ?_⟩
      have huniq : ∀ α : MultiIndex 0 0,
          α = ⟨fun i => Fin.elim0 i, mem_multiIndexFinset_iff.mpr (by simp)⟩ := by
        intro α; apply Subtype.ext; funext i; exact Fin.elim0 i
      have huniv : (Finset.univ : Finset (MultiIndex 0 0)) =
          {⟨fun i => Fin.elim0 i, mem_multiIndexFinset_iff.mpr (by simp)⟩} := by
        ext α; simp [huniq α]
      rw [huniv]
      simp
    | succ d' =>
      have hempty : IsEmpty (MultiIndex 0 (d' + 1)) := by
        refine ⟨fun α => ?_⟩
        have h := multiIndex_sum α
        simp at h
      have hdet : (hankelMatrix A (d' + 1)).det = 1 := Matrix.det_isEmpty
      rw [hdet]
      refine ⟨isUnit_one, 1, one_ne_zero, ?_⟩
      have hq : quadForm A = 0 := by simp [quadForm]
      rw [hq, zero_pow (Nat.succ_ne_zero d'), mul_zero]
      simp [Finset.univ_eq_empty]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨R, hR_unit, hRtR⟩ := exists_complex_factorization A hSymm hUnit
    set S : Matrix (Fin n) (Fin n) ℂ := (R⁻¹)ᵀ
    have hSt : Sᵀ = R⁻¹ := Matrix.transpose_transpose R⁻¹
    have hStS : Sᵀ * S = A⁻¹.map Complex.ofReal := by
      have hAC : A⁻¹.map Complex.ofReal = (A.map Complex.ofReal)⁻¹ := inv_map_ofReal A hUnit
      rw [hAC, ← hRtR, hSt]
      have hmul : (Rᵀ * R) * (R⁻¹ * (R⁻¹)ᵀ) = 1 := by
        calc
          (Rᵀ * R) * (R⁻¹ * (R⁻¹)ᵀ)
              = Rᵀ * (R * R⁻¹) * (R⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
          _ = Rᵀ * (R⁻¹)ᵀ := by rw [Matrix.mul_nonsing_inv R hR_unit, Matrix.mul_one]
          _ = (R⁻¹ * R)ᵀ := by rw [← Matrix.transpose_mul]
          _ = 1 := by rw [Matrix.nonsing_inv_mul R hR_unit, Matrix.transpose_one]
      exact (Matrix.inv_eq_right_inv hmul).symm
    have hcong := hankelMatrixC_transpose_mul_self (d := d) S
    rw [hStS, hSt, ← hankelMatrix_map_ofReal A d] at hcong
    set B₁ := hankelMatrix (1 : Matrix (Fin n) (Fin n) ℝ) d
    have hU₁ : IsUnit B₁.det := isUnit_det_hankelMatrix_one n d
    have hB₁C : hankelMatrixC (1 : Matrix (Fin n) (Fin n) ℂ) d = B₁.map Complex.ofReal := by
      simpa [B₁, mat_inv_one, mat_map_one_ofReal] using
        (hankelMatrix_map_ofReal (1 : Matrix (Fin n) (Fin n) ℝ) d).symm
    rw [hB₁C] at hcong
    have hrho_l : rho (d := d) R * rho (d := d) R⁻¹ = 1 := by
      rw [← rho_mul, Matrix.mul_nonsing_inv R hR_unit, rho_one]
    have hrho_r : rho (d := d) R⁻¹ * rho (d := d) R = 1 := by
      rw [← rho_mul, Matrix.nonsing_inv_mul R hR_unit, rho_one]
    have hrho_inv_det : IsUnit (rho (d := d) R⁻¹).det := by
      rw [isUnit_iff_ne_zero]
      have h1 : (rho (d := d) R⁻¹).det * (rho (d := d) R).det = 1 := by
        rw [← Matrix.det_mul, hrho_r, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one h1
    have hU₁C : IsUnit (B₁.map Complex.ofReal).det := by
      rw [mat_det_map_ofReal]
      exact hU₁.map Complex.ofRealHom
    have hBA_C_unit : IsUnit ((hankelMatrix A d).map Complex.ofReal).det := by
      rw [hcong, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact (hrho_inv_det.mul hU₁C).mul hrho_inv_det
    have hBA_unit : IsUnit (hankelMatrix A d).det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have h0c : ((hankelMatrix A d).map Complex.ofReal).det = 0 := by
        rw [mat_det_map_ofReal, h0, Complex.ofReal_zero]
      exact hBA_C_unit.ne_zero h0c
    refine ⟨hBA_unit, ?_⟩
    have hBA_inv_C :
        ((hankelMatrix A d)⁻¹).map Complex.ofReal =
        (rho (d := d) R)ᵀ * (B₁⁻¹.map Complex.ofReal) * rho (d := d) R := by
      rw [inv_map_ofReal (hankelMatrix A d) hBA_unit]
      have hmul :
          ((hankelMatrix A d).map Complex.ofReal) *
            ((rho (d := d) R)ᵀ * (B₁⁻¹.map Complex.ofReal) * rho (d := d) R) = 1 := by
        rw [hcong, inv_map_ofReal B₁ hU₁]
        calc
          rho (d := d) R⁻¹ * B₁.map Complex.ofReal * (rho (d := d) R⁻¹)ᵀ *
              ((rho (d := d) R)ᵀ * (B₁.map Complex.ofReal)⁻¹ * rho (d := d) R)
              = rho (d := d) R⁻¹ * B₁.map Complex.ofReal *
                  ((rho (d := d) R⁻¹)ᵀ * (rho (d := d) R)ᵀ) *
                  (B₁.map Complex.ofReal)⁻¹ * rho (d := d) R := by
                simp only [Matrix.mul_assoc]
          _ = rho (d := d) R⁻¹ * B₁.map Complex.ofReal *
                (rho (d := d) R * rho (d := d) R⁻¹)ᵀ *
                (B₁.map Complex.ofReal)⁻¹ * rho (d := d) R := by
                rw [← Matrix.transpose_mul]
          _ = rho (d := d) R⁻¹ * (B₁.map Complex.ofReal * (B₁.map Complex.ofReal)⁻¹) *
                rho (d := d) R := by
                rw [hrho_l, Matrix.transpose_one, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = 1 := by
                rw [Matrix.mul_nonsing_inv _ hU₁C, Matrix.mul_one, hrho_r]
      exact Matrix.inv_eq_right_inv hmul
    obtain ⟨c, hc_ne, hc_id⟩ := hankelMatrix_one_identity_complex (n := n) (d := d) hn_pos
    refine ⟨c, hc_ne, ?_⟩
    apply MvPolynomial.funext
    intro x
    have hreal_eval :
        MvPolynomial.eval x
          (∑ α : MultiIndex n d, ∑ β : MultiIndex n d,
            MvPolynomial.C ((hankelMatrix A d)⁻¹ α β) *
              ∏ i : Fin n, MvPolynomial.X i ^ (α.1 i + β.1 i)) =
        MvPolynomial.eval x (MvPolynomial.C c * (quadForm A) ^ d) := by
      apply Complex.ofReal_injective
      set xC : Fin n → ℂ := fun i => (x i : ℂ)
      have hL :
          ((MvPolynomial.eval x
            (∑ α : MultiIndex n d, ∑ β : MultiIndex n d,
              MvPolynomial.C ((hankelMatrix A d)⁻¹ α β) *
                ∏ i : Fin n, MvPolynomial.X i ^ (α.1 i + β.1 i)) : ℝ) : ℂ) =
          veronese xC ⬝ᵥ (((hankelMatrix A d)⁻¹).map Complex.ofReal).mulVec (veronese xC) := by
        simp only [map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow,
          dotProduct, Matrix.mulVec, Matrix.map_apply, veronese, xC, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        have hpow : ∏ i : Fin n, (x i : ℂ) ^ (α.1 i + β.1 i) =
            (∏ i : Fin n, (x i : ℂ) ^ α.1 i) * (∏ i : Fin n, (x i : ℂ) ^ β.1 i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => pow_add _ _ _
        rw [hpow]; ring
      have hR :
          ((MvPolynomial.eval x (MvPolynomial.C c * (quadForm A) ^ d) : ℝ) : ℂ) =
          (c : ℂ) * ((R.mulVec xC) ⬝ᵥ (R.mulVec xC)) ^ d := by
        have hdot : (R.mulVec xC) ⬝ᵥ (R.mulVec xC) = xC ⬝ᵥ (A.map Complex.ofReal).mulVec xC := by
          rw [mulVec_dotProduct, Matrix.mulVec_mulVec, hRtR]
        rw [hdot]
        simp only [quadForm, map_mul, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, dotProduct, Matrix.mulVec,
          Matrix.map_apply, xC]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hL, hR, hBA_inv_C]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_transpose_mulVec, mulVec_veronese_rho]
      exact hc_id (R.mulVec xC)
    exact hreal_eval

end OMA.MO389678

theorem OMA.solution : type_of% @OMA.S_mo_389678.main :=
  OMA.MO389678.main_proof
