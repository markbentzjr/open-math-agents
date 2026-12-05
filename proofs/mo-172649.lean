import OMAStatements.S_mo_172649
import Mathlib

open AdicCompletion

private lemma int_completion_six_not_domain :
    ¬ IsDomain (AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ) := by
  classical
  let I : Ideal ℤ := Ideal.span {6}
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hcp (n : ℕ) : IsCoprime ((2 : ℤ) ^ n) ((3 : ℤ) ^ n) := hcop.pow
  have reps (n : ℕ) : ∃ a : ℤ, (2 : ℤ) ^ n ∣ a ∧ (3 : ℤ) ^ n ∣ a - 1 := by
    obtain ⟨u, v, huv⟩ := hcp n
    refine ⟨u * 2 ^ n, ⟨u, mul_comm _ _⟩, ⟨-v, ?_⟩⟩
    linear_combination huv
  choose a ha using reps
  have memPow (n : ℕ) (b : ℤ) : b ∈ I ^ n ↔ (6 : ℤ) ^ n ∣ b := by
    change b ∈ (Ideal.span {(6 : ℤ)}) ^ n ↔ _
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have combined (n : ℕ) (b : ℤ) (h2 : (2 : ℤ) ^ n ∣ b)
      (h3 : (3 : ℤ) ^ n ∣ b) : (6 : ℤ) ^ n ∣ b := by
    have heq : (6 : ℤ) ^ n = (2 : ℤ) ^ n * (3 : ℤ) ^ n := by
      rw [← mul_pow]
      norm_num
    rw [heq]
    exact (hcp n).mul_dvd h2 h3
  have hseq (n : ℕ) : a n ≡ a (n + 1) [SMOD (I ^ n • ⊤ : Submodule ℤ ℤ)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, memPow]
    apply combined
    · exact dvd_sub (ha n).1 ((pow_dvd_pow _ (Nat.le_succ n)).trans (ha (n + 1)).1)
    · have h := dvd_sub (ha n).2 ((pow_dvd_pow _ (Nat.le_succ n)).trans (ha (n + 1)).2)
      have heq : (a n - 1) - (a (n + 1) - 1) = a n - a (n + 1) := by ring
      rwa [heq] at h
  let seq := AdicCauchySequence.mk I ℤ a hseq
  let x : AdicCompletion I ℤ := mkₐ I seq
  have hx (n : ℕ) : evalₐ I n x = Ideal.Quotient.mk (I ^ n) (a n) := by
    simp [x, seq]
  have hx0 : x ≠ 0 := by
    intro h
    have hm : a 1 ∈ I ^ 1 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← hx, h, _root_.map_zero]
    have h6 := (memPow 1 _).mp hm
    have h3 : (3 : ℤ) ∣ a 1 := (by decide : (3 : ℤ) ∣ 6).trans (by simpa using h6)
    have forb := dvd_sub h3 (by simpa using (ha 1).2 : (3 : ℤ) ∣ a 1 - 1)
    norm_num at forb
  have hx1 : x ≠ 1 := by
    intro h
    have hm : a 1 - 1 ∈ I ^ 1 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, ← hx, h, map_one, map_one, sub_self]
    have h6 := (memPow 1 _).mp hm
    have h2 : (2 : ℤ) ∣ a 1 - 1 := (by decide : (2 : ℤ) ∣ 6).trans (by simpa using h6)
    have forb := dvd_sub (by simpa using (ha 1).1 : (2 : ℤ) ∣ a 1) h2
    norm_num at forb
  have hzero : x * (1 - x) = 0 := by
    apply ext_evalₐ
    intro n
    rw [map_mul, map_sub, map_one, _root_.map_zero, hx, ← map_one (Ideal.Quotient.mk _),
      ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, memPow]
    exact combined n _ ((ha n).1.trans (dvd_mul_right _ _))
      ((by simpa [neg_sub] using dvd_neg.mpr (ha n).2 : (3 : ℤ) ^ n ∣ 1 - a n).trans
        (dvd_mul_left _ _))
  intro h
  exact (mul_ne_zero hx0 (sub_ne_zero.mpr hx1.symm)) hzero

theorem OMA.solution : type_of% @OMA.S_mo_172649.main := by
  refine ⟨⟨inferInstance, int_completion_six_not_domain⟩, ?_⟩
  intro K _
  let e := MvPowerSeries.toAdicCompletionAlgEquiv Unit K
  exact ⟨e.symm.injective.isDomain e.symm.toRingHom, IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective⟩
