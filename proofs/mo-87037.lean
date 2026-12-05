import OMAStatements.S_mo_87037
import Mathlib

open OMA.S_mo_87037

theorem mo87037_ext (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∀ (n i₀ : ℕ) (a : ℕ → ZMod p),
      (Finset.univ \ (Finset.range i₀).biUnion (fun j => A.image (fun y => y + a j))).card ≤ n →
      (∀ i < i₀, ∃ x ∈ A, ∀ j < i, x + a i ∉ A.image (fun y => y + a j)) →
      ∃ (k : ℕ) (b : ℕ → ZMod p),
        (∀ i < k, ∃ x ∈ A, ∀ j < i, x + b i ∉ A.image (fun y => y + b j)) ∧
        (Finset.range k).biUnion (fun j => A.image (fun y => y + b j)) = Finset.univ := by
  intro n
  induction n with
  | zero =>
    intro i₀ a hc hg
    refine ⟨i₀, a, hg, ?_⟩
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hc
    exact Finset.univ_subset_iff.mp hc
  | succ n ih =>
    intro i₀ a hc hg
    set U := (Finset.range i₀).biUnion (fun j => A.image (fun y => y + a j)) with hUdef
    by_cases hU : U = Finset.univ
    · exact ⟨i₀, a, hg, hU⟩
    obtain ⟨t, ht⟩ : ∃ t, t ∉ U := by
      by_contra hcon
      push Not at hcon
      exact hU (Finset.eq_univ_iff_forall.mpr hcon)
    obtain ⟨x0, hx0⟩ := hA
    let b : ℕ → ZMod p := fun j => if j = i₀ then t - x0 else a j
    have hb : ∀ j < i₀, b j = a j := fun j hj => if_neg (by omega)
    have hbi : b i₀ = t - x0 := if_pos rfl
    have hUb : (Finset.range i₀).biUnion (fun j => A.image (fun y => y + b j)) = U := by
      apply Finset.biUnion_congr rfl
      intro j hj
      rw [hb j (Finset.mem_range.mp hj)]
    have hU' : (Finset.range (i₀ + 1)).biUnion (fun j => A.image (fun y => y + b j)) =
        U ∪ A.image (fun y => y + (t - x0)) := by
      rw [Finset.range_add_one, Finset.biUnion_insert, hUb, hbi, Finset.union_comm]
    apply ih (i₀ + 1) b
    · rw [hU']
      have hlt : (Finset.univ \ (U ∪ A.image (fun y => y + (t - x0)))) ⊂ Finset.univ \ U := by
        rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left)]
        refine ⟨t, by simp [ht], ?_⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_and,
          not_not]
        intro _
        exact Finset.mem_image.mpr ⟨x0, hx0, by ring⟩
      have := Finset.card_lt_card hlt
      omega
    · intro i hi
      by_cases hii : i < i₀
      · obtain ⟨x, hx, hxj⟩ := hg i hii
        refine ⟨x, hx, fun j hj => ?_⟩
        rw [hb i hii, hb j (by omega)]
        exact hxj j hj
      · have hi0 : i = i₀ := by omega
        subst hi0
        refine ⟨x0, hx0, fun j hj => ?_⟩
        rw [hbi, hb j hj, show x0 + (t - x0) = t by ring]
        intro hmem
        apply ht
        rw [hUdef, Finset.mem_biUnion]
        exact ⟨j, Finset.mem_range.mpr hj, hmem⟩

theorem OMA.solution : type_of% @OMA.S_mo_87037.main := by
  intro p _ A hA
  obtain ⟨k, b, hg, hU⟩ := mo87037_ext p A hA p 0 (fun _ => 0)
    (by simp [ZMod.card]) (fun i hi => absurd hi (Nat.not_lt_zero _))
  refine ⟨k, b, ?_, hg⟩
  have h1 : p = ((Finset.range k).biUnion (fun j => A.image (fun y => y + b j))).card := by
    rw [hU, Finset.card_univ, ZMod.card]
  have h2 : ((Finset.range k).biUnion (fun j => A.image (fun y => y + b j))).card ≤ k * A.card := by
   calc ((Finset.range k).biUnion (fun j => A.image (fun y => y + b j))).card
      ≤ ∑ j ∈ Finset.range k, (A.image (fun y => y + b j)).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range k, A.card := Finset.sum_le_sum (fun j _ => Finset.card_image_le)
    _ = k * A.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega
