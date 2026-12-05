import OMAReductions.R_Erdos101_erdos_101_R11
import Mathlib

-- Step Erdos101.erdos_101.R11.H1: hypothesis H1 of reduction Erdos101.erdos_101.R11
-- Credit: @futurum-dev
-- Uses complex_quad_unique_of_two_pts from the reduction file.

/-! Take eta = delta / 2 and N = 0. For a subset X of Z let Q(X) be the quadruples of Q inside X, and choose X
maximizing |Q(X)| - (delta / 2) |Z| |X|. Comparing with Z gives |Q(X)| >= (delta / 2) |Z|^2. Removing a point z of X
loses only the quadruples through z, so maximality gives deg(z) >= (delta / 2) |Z|. Two points lie in at most one
collinear quadruple of a five-free set, so deg(z) <= |X|, hence |X| >= (delta / 2) |Z|. -/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11.H1 := by
  intro δ hδ
  refine ⟨δ / 2, by positivity, 0, ?_⟩
  intro U C _ h5 hC hdense
  let Cf : Finset ℂ → Finset (Finset ℂ) := fun X => C.filter (fun F => F ⊆ X)
  let f : Finset ℂ → ℝ := fun X =>
    ((Cf X).card : ℝ) - δ / 2 * (U.card : ℝ) * (X.card : ℝ)
  obtain ⟨Us, hUs, hmax⟩ := Finset.exists_max_image U.powerset f
    ⟨U, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  rw [Finset.mem_powerset] at hUs
  have hCU : Cf U = C := Finset.filter_true_of_mem (fun F hF => (hC F hF).1)
  have h1 : ((Cf U).card : ℝ) - δ / 2 * (U.card : ℝ) * (U.card : ℝ)
      ≤ ((Cf Us).card : ℝ) - δ / 2 * (U.card : ℝ) * (Us.card : ℝ) :=
    hmax U (Finset.mem_powerset.mpr (Finset.Subset.refl _))
  rw [hCU] at h1
  have hUsU : (Us.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hUs
  have hUn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  have hUsn : (0 : ℝ) ≤ (Us.card : ℝ) := Nat.cast_nonneg _
  have hCs : δ / 2 * (U.card : ℝ) ^ 2 ≤ ((Cf Us).card : ℝ) := by
    nlinarith [mul_nonneg (mul_nonneg hδ.le hUn) hUsn]
  have hdeg : ∀ u ∈ Us, δ / 2 * (U.card : ℝ)
      ≤ (((Cf Us).filter (fun F => u ∈ F)).card : ℝ) := by
    intro u hu
    have h2 : ((Cf (Us.erase u)).card : ℝ) - δ / 2 * (U.card : ℝ) * ((Us.erase u).card : ℝ)
        ≤ ((Cf Us).card : ℝ) - δ / 2 * (U.card : ℝ) * (Us.card : ℝ) :=
      hmax _ (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hUs))
    have hsub : (Cf Us).filter (fun F => ¬ u ∈ F) ⊆ Cf (Us.erase u) := by
      intro F hF
      obtain ⟨hFC, hFu⟩ := Finset.mem_filter.mp hF
      obtain ⟨hFC', hFsub⟩ := Finset.mem_filter.mp hFC
      exact Finset.mem_filter.mpr ⟨hFC', Finset.subset_erase.mpr ⟨hFsub, hFu⟩⟩
    have hsplit : ((Cf Us).filter (fun F => u ∈ F)).card
        + ((Cf Us).filter (fun F => ¬ u ∈ F)).card = (Cf Us).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun x _ h1 h2 => h2 h1))]
      congr 1
      ext n
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hc1 := Finset.card_le_card hsub
    have he : ((Us.erase u).card : ℝ) = (Us.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩)]
      simp
    rw [he] at h2
    have hc1' : (((Cf Us).filter (fun F => ¬ u ∈ F)).card : ℝ)
        ≤ ((Cf (Us.erase u)).card : ℝ) := by exact_mod_cast hc1
    have hsplit' : (((Cf Us).filter (fun F => u ∈ F)).card : ℝ)
        + (((Cf Us).filter (fun F => ¬ u ∈ F)).card : ℝ) = ((Cf Us).card : ℝ) := by
      exact_mod_cast hsplit
    nlinarith
  have hdegle : ∀ u ∈ Us, ((Cf Us).filter (fun F => u ∈ F)).card ≤ Us.card := by
    intro u hu
    refine Finset.card_le_card_of_forall_subsingleton
      (fun F v => v ∈ F ∧ v ≠ u) ?_ ?_
    · intro F hF
      obtain ⟨hFC, hFu⟩ := Finset.mem_filter.mp hF
      obtain ⟨hFC', hFsub⟩ := Finset.mem_filter.mp hFC
      have h4 := (hC F hFC').2.1
      obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) u
      exact ⟨v, hFsub hv, hv, hvu⟩
    · intro v hv F1 hF1 F2 hF2
      obtain ⟨hF1s, hv1, hvu⟩ := hF1
      obtain ⟨hF2s, hv2, _⟩ := hF2
      have a1 := Finset.mem_filter.mp hF1s
      have a2 := Finset.mem_filter.mp hF2s
      have c1 := hC F1 (Finset.mem_filter.mp a1.1).1
      have c2 := hC F2 (Finset.mem_filter.mp a2.1).1
      exact OMA.R_Erdos101_erdos_101_R11.complex_quad_unique_of_two_pts h5
        c1.1 c1.2.1 c1.2.2 c2.1 c2.2.1 c2.2.2 (Ne.symm hvu) a1.2 hv1 a2.2 hv2
  by_cases hne : Us.Nonempty
  · obtain ⟨u0, hu0⟩ := hne
    have hlow : δ / 2 * (U.card : ℝ) ≤ (Us.card : ℝ) :=
      (hdeg u0 hu0).trans (by exact_mod_cast hdegle u0 hu0)
    refine ⟨Us, Cf Us, hUs, Finset.filter_subset _ _, hlow, ?_, ?_, ?_⟩
    · have hsq : (Us.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 := by nlinarith
      nlinarith
    · intro F hF
      obtain ⟨hFC, hFsub⟩ := Finset.mem_filter.mp hF
      exact ⟨hFsub, (hC F hFC).2⟩
    · intro u hu
      exact le_trans (by nlinarith) (hdeg u hu)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hC0 : Cf Us = ∅ := by
      rw [hne]
      refine Finset.filter_eq_empty_iff.mpr (fun F hF hsub => ?_)
      have h4 := (hC F hF).2.1
      rw [Finset.subset_empty.mp hsub] at h4
      simp at h4
    have hz : ((Cf Us).card : ℝ) = 0 := by
      rw [hC0]
      simp
    have hsq0 : (U.card : ℝ) ^ 2 ≤ 0 := by
      by_contra hh
      have hh' : 0 < (U.card : ℝ) ^ 2 := not_le.mp hh
      nlinarith [mul_pos (half_pos hδ) hh']
    have hU0 : (U.card : ℝ) = 0 :=
      (pow_eq_zero_iff (two_ne_zero)).mp (le_antisymm hsq0 (sq_nonneg _))
    refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, ?_, ?_, ?_, ?_⟩
    · rw [hU0]
      simp
    · simp
    · intro n hn
      exact absurd hn (Finset.notMem_empty n)
    · intro u hu
      exact absurd hu (Finset.notMem_empty u)
