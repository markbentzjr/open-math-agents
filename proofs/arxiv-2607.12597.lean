import OMAStatements.S_arxiv_2607_12597
import Mathlib

/-!
With the pinned spine labels `0, 2ℓ, 1, 2ℓ - 1, …`, spine edge `i` has difference `2ℓ - i`,
which covers `ℓ + 1, …, 2ℓ`. Label tooth `w_i` with `ℓ - i/2` for even `i` and `ℓ + (i+1)/2` for
odd `i`. Then tooth `i` has difference `ℓ - i`, which covers `1, …, ℓ`. The tooth labels fill the
gap between the small and the large spine labels, so all labels are distinct.
-/

namespace OMA.P2607_12597

open OMA.S_arxiv_2607_12597

/-- The label of tooth `w_i`. -/
def tooth (ℓ i : ℕ) : ℕ := if i % 2 = 0 then ℓ - i / 2 else ℓ + (i + 1) / 2

/-- The labeling. -/
def lab (ℓ : ℕ) : Vert ℓ → ℕ
  | Sum.inl i => spineLabel (2 * ℓ + 1) i
  | Sum.inr i => tooth ℓ i

lemma natAbs_sub_eq {a b c : ℕ} (h : a = b + c ∨ b = a + c) : Int.natAbs ((a : ℤ) - b) = c := by
  rcases h with rfl | rfl
  · push_cast
    simp
  · push_cast
    simp

lemma diff_spine (ℓ : ℕ) (i : Fin ℓ) : diff (lab ℓ) (Sum.inl i) = 2 * ℓ - i := by
  have hi := i.isLt
  simp only [diff, ends, lab, Fin.val_castSucc, Fin.val_succ]
  apply natAbs_sub_eq
  unfold spineLabel
  split_ifs <;> omega

lemma diff_tooth (ℓ : ℕ) (i : Fin ℓ) : diff (lab ℓ) (Sum.inr i) = ℓ - i := by
  have hi := i.isLt
  simp only [diff, ends, lab, Fin.val_castSucc]
  apply natAbs_sub_eq
  unfold spineLabel tooth
  split_ifs <;> omega

theorem graceful (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : IsGraceful (lab ℓ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · have hi := i.isLt
      simp only [lab, spineLabel]
      split_ifs <;> omega
    · have hi := i.isLt
      simp only [lab, tooth]
      split_ifs <;> omega
  · rintro (i | i) (j | j) h
    · have hi := i.isLt
      have hj := j.isLt
      simp only [lab, spineLabel] at h
      congr 1
      ext
      split_ifs at h <;> omega
    · have hi := i.isLt
      have hj := j.isLt
      simp only [lab, spineLabel, tooth] at h
      split_ifs at h <;> omega
    · have hi := i.isLt
      have hj := j.isLt
      simp only [lab, spineLabel, tooth] at h
      split_ifs at h <;> omega
    · have hi := i.isLt
      have hj := j.isLt
      simp only [lab, tooth] at h
      congr 1
      ext
      split_ifs at h <;> omega
  · rintro (i | i) (j | j) h
    · rw [diff_spine, diff_spine] at h
      have hi := i.isLt
      have hj := j.isLt
      congr 1
      ext
      omega
    · rw [diff_spine, diff_tooth] at h
      have hi := i.isLt
      have hj := j.isLt
      omega
    · rw [diff_tooth, diff_spine] at h
      have hi := i.isLt
      have hj := j.isLt
      omega
    · rw [diff_tooth, diff_tooth] at h
      have hi := i.isLt
      have hj := j.isLt
      congr 1
      ext
      omega
  · rintro (i | i)
    · rw [diff_spine]
      have hi := i.isLt
      omega
    · rw [diff_tooth]
      have hi := i.isLt
      omega

end OMA.P2607_12597

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_12597.main :=
  fun ℓ hℓ => ⟨OMA.P2607_12597.lab ℓ, OMA.P2607_12597.graceful ℓ hℓ, fun _ => rfl⟩
