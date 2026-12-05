import OMAReductions.R_oeis_a058914_R1

/-!
This formalizes the classical lower bound using the rational sign change proposed
by @marcusbuffett in PR #21131. It does not assume uniqueness of the solution
of the functional equations.
-/

open Set

theorem OMA.solution : OMA.R_oeis_a058914_R1.H1 := by
  intro f hf L S
  have zero := L 0 (by norm_num)
  have one := S 0 (by norm_num)
  have half := S (1/2) (by norm_num)
  have third := L (1/2) (by norm_num)
  have two_thirds := S (1/3) (by norm_num)
  have two_fifths := L (2/3) (by norm_num)
  have two_sevenths := L (2/5) (by norm_num)
  have five_sevenths := S (2/7) (by norm_num)
  have five_twelfths := L (5/7) (by norm_num)
  have quarter := L (1/3) (by norm_num)
  have three_quarters := S (1/4) (by norm_num)
  have three_sevenths := L (3/4) (by norm_num)
  norm_num at zero one half third two_thirds two_fifths two_sevenths five_sevenths
  norm_num at five_twelfths quarter three_quarters three_sevenths
  obtain ⟨x, ⟨hx, hx'⟩, he⟩ := intermediate_value_Icc (by norm_num : (5/12:ℝ) ≤ 3/7)
    ((hf.mono (Icc_subset_Icc (by norm_num) (by norm_num))).sub continuousOn_id)
    (show (0:ℝ) ∈ Icc (f (5/12) - 5/12) (f (3/7) - 3/7) by constructor <;> linarith)
  change f x - x = 0 at he
  have href := S x ⟨by linarith, by linarith⟩
  have size : ({0,x,1/2,1-x,1} : Finset ℝ).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' constructor
    all_goals linarith
  have sub : (({0,x,1/2,1-x,1} : Finset ℝ) : Set ℝ) ⊆ {y ∈ Icc (0 : ℝ) 1 | f y = y} := by
    intro y hy
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  have := Set.encard_mono sub
  rw [Set.encard_coe_eq_coe_finsetCard, size] at this
  exact_mod_cast this
