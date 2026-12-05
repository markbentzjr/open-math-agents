import OMAReductions.R_Erdos101_erdos_101_R13
import Mathlib

-- Step Erdos101.erdos_101.R13.H1: hypothesis H1 of reduction Erdos101.erdos_101.R13
-- Credit: @futurum-dev
-- Uses polar_unique_of_two_pts of the reduction file.

/-! Take eta = delta / 2 and N = 1. Choose Q' inside Q maximizing |Q'| - (delta / 2) |P| |V(Q')|, V(Q') the points of
P incident (unit dot product) to some point of Q': then |Q'| >= (delta / 2) |P|^2 and every point of P' = V(Q') is
incident to at least (delta / 2) |P| points of Q' (removing them cannot increase the functional). Every q in Q' keeps
its four incident points in P'. Two points of Q incident to the same two points of P coincide, so the points of Q'
incident to p in P' have pairwise distinct further incident points in P' and |P'| >= deg(p) >= (delta / 2) |P|. -/

namespace OMA101Polar

open EuclideanGeometry
open scoped Classical

lemma coreP (T : Finset ℝ²) (G : Finset ℝ²) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ A' ⊆ G, (G.card : ℝ) ≤ (A'.card : ℝ) + θ * (T.card : ℝ) ∧
      ∀ p ∈ T, (∃ F ∈ A', p 0 * F 0 + p 1 * F 1 = 1) → θ ≤ ((A'.filter (fun F => p 0 * F 0 + p 1 * F 1 = 1)).card : ℝ) := by
  let V : Finset ℝ² → Finset ℝ² :=
    fun L' => T.filter (fun p => ∃ F ∈ L', p 0 * F 0 + p 1 * F 1 = 1)
  let f : Finset ℝ² → ℝ :=
    fun L' => (L'.card : ℝ) - θ * ((V L').card : ℝ)
  obtain ⟨Ls, hLs, hmax⟩ := Finset.exists_max_image G.powerset f
    ⟨G, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  rw [Finset.mem_powerset] at hLs
  refine ⟨Ls, hLs, ?_, ?_⟩
  · have h1 : (G.card : ℝ) - θ * ((V G).card : ℝ)
        ≤ (Ls.card : ℝ) - θ * ((V Ls).card : ℝ) :=
      hmax G (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    have hV' : ((V G).card : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have a : θ * ((V G).card : ℝ) ≤ θ * (T.card : ℝ) := mul_le_mul_of_nonneg_left hV' hθ
    have b : (0 : ℝ) ≤ θ * ((V Ls).card : ℝ) := mul_nonneg hθ (Nat.cast_nonneg _)
    linarith
  · intro p hpT hex
    have hpV : p ∈ V Ls := Finset.mem_filter.mpr ⟨hpT, hex⟩
    have h2 : ((Ls.filter (fun F => ¬ (p 0 * F 0 + p 1 * F 1 = 1))).card : ℝ)
        - θ * ((V (Ls.filter (fun F => ¬ (p 0 * F 0 + p 1 * F 1 = 1)))).card : ℝ)
        ≤ (Ls.card : ℝ) - θ * ((V Ls).card : ℝ) :=
      hmax _ (Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hLs))
    have hVsub : V (Ls.filter (fun F => ¬ (p 0 * F 0 + p 1 * F 1 = 1))) ⊆ (V Ls).erase p := by
      intro q hq
      obtain ⟨hqT, F, hF, hqF⟩ := Finset.mem_filter.mp hq
      obtain ⟨hLs', hpF⟩ := Finset.mem_filter.mp hF
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqT, F, hLs', hqF⟩⟩
      rintro rfl
      exact hpF hqF
    have hVc : (V (Ls.filter (fun F => ¬ (p 0 * F 0 + p 1 * F 1 = 1)))).card + 1 ≤ (V Ls).card := by
      have h3 := Finset.card_le_card hVsub
      rw [Finset.card_erase_of_mem hpV] at h3
      have h4 : 0 < (V Ls).card := Finset.card_pos.mpr ⟨p, hpV⟩
      omega
    have hsplit : (Ls.filter (fun F => p 0 * F 0 + p 1 * F 1 = 1)).card + (Ls.filter (fun F => ¬ (p 0 * F 0 + p 1 * F 1 = 1))).card
        = Ls.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun x _ h1 h2 => h2 h1))]
      congr 1
      ext F
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hVc' : ((V (Ls.filter (fun F => ¬ (p 0 * F 0 + p 1 * F 1 = 1)))).card : ℝ) + 1 ≤ ((V Ls).card : ℝ) := by
      exact_mod_cast hVc
    have hsplit' : ((Ls.filter (fun F => p 0 * F 0 + p 1 * F 1 = 1)).card : ℝ)
        + ((Ls.filter (fun F => ¬ (p 0 * F 0 + p 1 * F 1 = 1))).card : ℝ) = (Ls.card : ℝ) := by
      exact_mod_cast hsplit
    have hT : θ * (((V (Ls.filter (fun F => ¬ (p 0 * F 0 + p 1 * F 1 = 1)))).card : ℝ) + 1)
        ≤ θ * ((V Ls).card : ℝ) := mul_le_mul_of_nonneg_left hVc' hθ
    linarith

end OMA101Polar

open EuclideanGeometry OMA101Polar in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13.H1 := by
  intro δ hδ
  refine ⟨δ / 2, by positivity, 1, ?_⟩
  intro P Q hN h4le hQ4 hdense
  have hPpos : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hN
  obtain ⟨Q', hQ'Q, hsize, hdeg⟩ := coreP P Q (δ / 2 * (P.card : ℝ)) (by positivity)
  have hQ'size : δ / 2 * (P.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by nlinarith
  have hP'le : ((P.filter (fun p => ∃ F ∈ Q', p 0 * F 0 + p 1 * F 1 = 1)).card : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ P)
  have hP'0 : (0 : ℝ) ≤ ((P.filter (fun p => ∃ F ∈ Q', p 0 * F 0 + p 1 * F 1 = 1)).card : ℝ) :=
    Nat.cast_nonneg _
  have hdeg' : ∀ p ∈ P.filter (fun p => ∃ F ∈ Q', p 0 * F 0 + p 1 * F 1 = 1),
      δ / 2 * (P.card : ℝ) ≤ ((Q'.filter (fun F => p 0 * F 0 + p 1 * F 1 = 1)).card : ℝ) := by
    intro p hp
    obtain ⟨hpP, hex⟩ := Finset.mem_filter.mp hp
    exact hdeg p hpP hex
  have hfeq : ∀ q ∈ Q', (P.filter (fun p => ∃ F ∈ Q', p 0 * F 0 + p 1 * F 1 = 1)).filter
      (fun p => p 0 * q 0 + p 1 * q 1 = 1) = P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) := by
    intro q hq
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpP, -⟩, hpq⟩
      exact ⟨hpP, hpq⟩
    · rintro ⟨hpP, hpq⟩
      exact ⟨⟨hpP, q, hq, hpq⟩, hpq⟩
  refine ⟨P.filter (fun p => ∃ F ∈ Q', p 0 * F 0 + p 1 * F 1 = 1), Q', Finset.filter_subset _ _,
    hQ'Q, ?_, ?_, ?_, ?_⟩
  · have hQ'pos : 0 < Q'.card := by
      have : (0 : ℝ) < (Q'.card : ℝ) := by
        have : (0 : ℝ) < δ / 2 * (P.card : ℝ) ^ 2 := by positivity
        linarith
      exact_mod_cast this
    obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hQ'pos
    have h4 := hQ4 q0 (hQ'Q hq0)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp
      (by omega : 0 < (P.filter (fun p => p 0 * q0 0 + p 1 * q0 1 = 1)).card)
    obtain ⟨hpP, hpq0⟩ := Finset.mem_filter.mp hp
    have hpP' : p ∈ P.filter (fun p => ∃ F ∈ Q', p 0 * F 0 + p 1 * F 1 = 1) :=
      Finset.mem_filter.mpr ⟨hpP, q0, hq0, hpq0⟩
    have keyq : ∀ q : ℝ², ∃ p' : ℝ², q ∈ Q'.filter (fun F => p 0 * F 0 + p 1 * F 1 = 1) →
        (p' ∈ P ∧ p' 0 * q 0 + p' 1 * q 1 = 1 ∧ p' ≠ p) := by
      intro q
      by_cases hq : q ∈ Q'.filter (fun F => p 0 * F 0 + p 1 * F 1 = 1)
      · have h4' := hQ4 q (hQ'Q (Finset.mem_filter.mp hq).1)
        obtain ⟨p', hp', hne⟩ := Finset.exists_mem_ne
          (by omega : 1 < (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card) p
        exact ⟨p', fun _ => ⟨(Finset.mem_filter.mp hp').1, (Finset.mem_filter.mp hp').2, hne⟩⟩
      · exact ⟨p, fun h => absurd h hq⟩
    choose f hf using keyq
    have hle : (Q'.filter (fun F => p 0 * F 0 + p 1 * F 1 = 1)).card ≤
        (P.filter (fun p => ∃ F ∈ Q', p 0 * F 0 + p 1 * F 1 = 1)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro q hq
        have g := hf q hq
        exact Finset.mem_filter.mpr ⟨g.1, q, (Finset.mem_filter.mp hq).1, g.2.1⟩
      · intro q1 h1 q2 h2 h12
        have g1 := hf q1 h1
        have g2 := hf q2 h2
        have m1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
        have m2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
        rw [← h12] at g2
        exact OMA.R_Erdos101_erdos_101_R13.polar_unique_of_two_pts (Ne.symm g1.2.2)
          m1.2 g1.2.1 m2.2 g2.2.1
    have hle' : ((Q'.filter (fun F => p 0 * F 0 + p 1 * F 1 = 1)).card : ℝ) ≤
        ((P.filter (fun p => ∃ F ∈ Q', p 0 * F 0 + p 1 * F 1 = 1)).card : ℝ) := by
      exact_mod_cast hle
    exact (hdeg' p hpP').trans hle'
  · have : ((P.filter (fun p => ∃ F ∈ Q', p 0 * F 0 + p 1 * F 1 = 1)).card : ℝ) ^ 2 ≤
        (P.card : ℝ) ^ 2 := pow_le_pow_left₀ hP'0 hP'le 2
    nlinarith
  · intro q hq
    rw [hfeq q hq]
    exact hQ4 q (hQ'Q hq)
  · intro p hp
    have := hdeg' p hp
    nlinarith
