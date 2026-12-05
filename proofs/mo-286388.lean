import OMAStatements.S_mo_286388
import Mathlib

open OMA.S_mo_286388

namespace OMA.P_mo_286388

def cone (n : ℕ) : Set (Mat n) :=
  {A | A.PosSemidef ∨ ∃ t : ℝ, 0 ≤ t ∧ A = t • (-1 : Mat n)}

lemma zero_scalar_of_singular {n : ℕ} {A : Mat n} (hA : A.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (hs : (A - t • (-1 : Mat n)).det = 0) : t = 0 := by
  by_contra ht₀
  have hp : (t • (1 : Mat n)).PosDef := Matrix.PosDef.one.smul (lt_of_le_of_ne ht (fun h => ht₀ h.symm))
  have hpos : (A - t • (-1 : Mat n)).PosDef := by
    simpa [sub_eq_add_neg, smul_neg] using Matrix.PosDef.posSemidef_add hA hp
  exact hpos.det_pos.ne' hs

lemma nonconvex (n : ℕ) (hn : 2 ≤ n) : ¬ Convex ℝ (cone n) := by
  intro hc
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [i₀, i₁] at hval
    omega
  let P : Mat n := Matrix.diagonal fun i => if i = i₀ then 0 else 1
  let M : Mat n := (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • (-1 : Mat n)
  have hP : P ∈ cone n := Or.inl (Matrix.PosSemidef.diagonal fun i => by
    dsimp
    split <;> norm_num)
  have hQ : (-1 : Mat n) ∈ cone n := Or.inr ⟨1, by norm_num, by simp⟩
  have hM : M ∈ cone n :=
    hc hP hQ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hdiag₀ : M i₀ i₀ = -(1 / 2 : ℝ) := by
    norm_num [M, P, Matrix.add_apply, Matrix.smul_apply]
  have hdiag₁ : M i₁ i₁ = 0 := by
    norm_num [M, P, Matrix.add_apply, Matrix.smul_apply, hne]
  rcases hM with hpos | ⟨t, _, ht⟩
  · have h := hpos.diag_nonneg (i := i₀)
    rw [hdiag₀] at h
    norm_num at h
  · have h₀ := congrArg (fun A : Mat n => A i₀ i₀) ht
    have h₁ := congrArg (fun A : Mat n => A i₁ i₁) ht
    simp [hdiag₀, hdiag₁, Matrix.smul_apply] at h₀ h₁
    linarith

lemma segment_closed {n : ℕ} {A B : Mat n} (hA : A ∈ cone n) (hB : B ∈ cone n)
    (hd : (B - A).det = 0) : openSegment ℝ A B ⊆ cone n := by
  rw [openSegment_subset_iff]
  intro a b ha hb _
  rcases hA with hA | ⟨s, hs, rfl⟩ <;> rcases hB with hB | ⟨t, ht, rfl⟩
  · exact Or.inl ((hA.smul ha.le).add (hB.smul hb.le))
  · have hrev : (A - t • (-1 : Mat n)).det = 0 := by
      rw [show A - t • (-1 : Mat n) = -(t • (-1 : Mat n) - A) by abel, Matrix.det_neg, hd,
        mul_zero]
    have ht₀ := zero_scalar_of_singular hA ht hrev
    exact Or.inl (by simpa [ht₀] using hA.smul ha.le)
  · have hs₀ := zero_scalar_of_singular hB hs hd
    exact Or.inl (by simpa [hs₀] using hB.smul hb.le)
  · exact Or.inr ⟨a * s + b * t, by positivity, by rw [add_smul, smul_smul, smul_smul]⟩

end OMA.P_mo_286388

open OMA.P_mo_286388

theorem OMA.solution : type_of% @OMA.S_mo_286388.main := by
  intro n hn
  refine ⟨cone n, ?_, Or.inl Matrix.PosSemidef.zero, ?_, nonconvex n hn, ?_⟩
  · intro A hA
    rcases hA with hA | ⟨t, _, rfl⟩
    · exact Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    · exact Matrix.isSymm_one.neg.smul t
  · intro A hA t ht
    rcases hA with hA | ⟨s, hs, rfl⟩
    · exact Or.inl (hA.smul ht)
    · exact Or.inr ⟨t * s, mul_nonneg ht hs, smul_smul _ _ _⟩
  · intro A hA B hB hd
    exact segment_closed hA hB hd
