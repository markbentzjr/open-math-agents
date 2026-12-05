import FormalConjectures.ErdosProblems.«150»

namespace OMA

open Finset SimpleGraph Filter Real
open scoped Classical

noncomputable abbrev φ : ℝ := (1 + √5) / 2

section
variable {n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def nbr (A : Finset (Fin n)) :=
  univ.filter fun v => v ∉ A ∧ ∃ u ∈ A, G.Adj u v

noncomputable def Ext (A F : Finset (Fin n)) :=
  univ.filter fun B =>
    (∀ K ⊂ B, K.Nonempty → ∃ u ∈ nbr G K, u ∈ B) ∧ 2 * #B + #(nbr G B) ≤ n ∧ A ⊆ B ∧ Disjoint B F

lemma card_ext_le (μ : ℕ) (A F : Finset (Fin n)) (hA : A.Nonempty) (hF : F ⊆ nbr G A)
    (hμ : n + 2 ≤ 2 * #A + #F + μ) : (#(Ext G A F) : ℝ) ≤ φ ^ μ := by
  match μ with
  | 0 | 1 =>
    suffices Ext G A F = ∅ by rw [this, card_empty, Nat.cast_zero]; positivity
    refine eq_empty_of_forall_notMem fun B hB => ?_
    obtain ⟨_, hsz, hAB, hBF⟩ := (mem_filter.mp hB).2
    have hFB : F ⊆ nbr G B := fun x hx => by
      obtain ⟨_, u, hu, h⟩ := (mem_filter.mp (hF hx)).2
      simpa [nbr] using ⟨disjoint_right.mp hBF hx, u, hAB hu, h⟩
    have := card_le_card hFB; have := card_le_card hAB; omega
  | k + 2 =>
    have h2 : φ ^ 2 = φ + 1 := by dsimp [φ]; nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    by_cases hv : ∃ v ∈ nbr G A, v ∉ F
    · obtain ⟨v, hvN, hvF⟩ := hv
      have hvA : v ∉ A := (mem_filter.mp hvN).2.1
      have hFA : F ⊆ nbr G (insert v A) := fun x hx => by
        obtain ⟨h1, u, hu, h⟩ := (mem_filter.mp (hF hx)).2
        simpa [nbr] using ⟨⟨by rintro rfl; exact hvF hx, h1⟩, .inr ⟨u, hu, h⟩⟩
      calc _ ≤ (#(Ext G (insert v A) F) : ℝ) + #(Ext G A (insert v F)) := by
            exact_mod_cast (card_le_card fun B hB => by
              simp [Ext, insert_subset_iff, disjoint_insert_right] at hB ⊢; tauto).trans (card_union_le _ _)
        _ ≤ φ ^ k + φ ^ (k + 1) := add_le_add
            (card_ext_le k _ _ (by simp) hFA (by simp [hvA]; omega))
            (card_ext_le (k + 1) _ _ hA (insert_subset hvN hF) (by simp [hvF]; omega))
        _ = _ := by linear_combination -φ ^ k * h2
    · have h1 : 1 ≤ φ := by nlinarith [show (0 : ℝ) ≤ φ by positivity]
      refine (Nat.cast_le.mpr <| (card_le_card (t := {A}) fun B hB => mem_singleton.mpr <|
        by_contra fun hne => by
          obtain ⟨hC, _, hAB, hBF⟩ := (mem_filter.mp hB).2
          obtain ⟨u, huN, huB⟩ := hC A (hAB.ssubset_of_ne (Ne.symm hne)) hA
          exact disjoint_left.mp hBF huB (by_contra fun h => hv ⟨u, huN, h⟩)).trans_eq
            (card_singleton A)).trans (by simpa using one_le_pow₀ h1)

lemma reach_exit {W : Type*} {H : SimpleGraph W} (P : W → Prop) {a b : W}
    (h : H.Reachable a b) (ha : P a) (hb : ¬ P b) : ∃ u v, P u ∧ ¬ P v ∧ H.Adj u v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact absurd ha hb
  | @cons x y _ hxy _ ih => exact if hy : P y then ih hy hb else ⟨x, y, ha, hy, hxy⟩

lemma cuts_le :
    ({T : Set (Fin n) | Erdos150.IsMinimalCut G T}.ncard : ℝ) ≤ n * φ ^ n := by
  let S := univ.biUnion fun a : Fin n => Ext G {a} ∅
  have hsub : {T | Erdos150.IsMinimalCut G T} ⊆ (fun A => (nbr G A : Set (Fin n))) '' S := fun T hT => by
    set H := G.induce Tᶜ
    obtain ⟨x, y, hxy⟩ : ∃ x y, ¬ H.Reachable x y := by simpa [Preconnected] using hT.1
    let P (z : ↥Tᶜ) v := ∃ h : v ∉ T, H.Reachable z ⟨v, h⟩
    let C z := univ.filter (P z)
    wlog hle : #(C x) ≤ #(C y) generalizing x y
    · exact this y x (fun h => hxy h.symm) (by omega)
    have hC {z v} : v ∈ C z ↔ P z v := by simp [C]
    have hxC : x.1 ∈ C x := hC.mpr ⟨x.2, .refl _⟩
    have hstep {u v} (hu : u ∈ C x) (hv : v ∉ T) (h : G.Adj u v) : v ∈ C x :=
      let ⟨_, hxu⟩ := hC.mp hu; hC.mpr ⟨hv, hxu.trans (Adj.reachable (G := H) h)⟩
    have hN : (nbr G (C x) : Set (Fin n)) = T := by
      ext v; simp [nbr]; constructor
      · rintro ⟨hvC, u, huC, huv⟩; by_contra hvT; exact hvC (hstep huC hvT huv)
      · intro hvT
        refine ⟨fun hvC => (hC.mp hvC).1 hvT, ?_⟩
        obtain ⟨u, w, huC, hwC, huw⟩ := reach_exit (·.1 ∈ C x)
          (hT.2 (T \ {v}) ⟨Set.sdiff_subset, fun h => (h hvT).2 rfl⟩ ⟨x.1, (x.2 ·.1)⟩ ⟨y.1, (y.2 ·.1)⟩)
          hxC (fun h => hxy (hC.mp h).2)
        have hwv : w.1 = v := by_contra fun hne => hwC (hstep huC (fun h => w.2 ⟨h, hne⟩) huw)
        exact ⟨u.1, huC, by simpa [hwv] using huw⟩
    refine ⟨C x, ?_, hN⟩
    simp [S, Ext]
    refine ⟨?_, ?_, x.1, hxC⟩
    · intro K hKC ⟨k, hkK⟩
      obtain ⟨w, hwC, hwK⟩ := exists_of_ssubset hKC
      obtain ⟨u, v, huK, hvK, huv⟩ := reach_exit (·.1 ∈ K)
        ((hC.mp (hKC.1 hkK)).2.symm.trans (hC.mp hwC).2) hkK hwK
      exact ⟨v.1, by simpa [nbr] using ⟨hvK, u.1, huK, huv⟩, hstep (hKC.1 huK) v.2 huv⟩
    · have := card_le_univ (C x ∪ C y ∪ nbr G (C x))
      rw [card_union_of_disjoint (disjoint_left.mpr fun v hv h => by
          rcases mem_union.mp hv with hv | hv <;> exact (hC.mp hv).1 (hN ▸ mem_coe.mpr h)),
        card_union_of_disjoint (disjoint_left.mpr fun v hx hy => hxy ((hC.mp hx).2.trans (hC.mp hy).2.symm)),
        Fintype.card_fin] at this; omega
  calc _ ≤ (#S : ℝ) := by exact_mod_cast ((Set.ncard_le_ncard hsub).trans Set.ncard_image_le).trans_eq (Set.ncard_coe_finset S)
    _ ≤ ∑ a, (#(Ext G {a} ∅) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ : Fin n, φ ^ n := sum_le_sum fun a _ => card_ext_le G n {a} ∅ (by simp) (by simp) (by simp; omega)
    _ = _ := by simp

end
end OMA

open OMA Filter Real in
theorem OMA.solution : type_of% @Erdos150.erdos_150.variants.upper_bound := by
  intro α hα
  refine le_of_tendsto_of_tendsto hα
    (by simpa using (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).mul_const φ)
    (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hle : Erdos150.maxMinimalCuts n ≤ ⌊(n : ℝ) * φ ^ n⌋₊ :=
    csSup_le ⟨_, ⟨⊥, rfl⟩⟩ fun _ ⟨G, hG⟩ => hG ▸ Nat.le_floor (cuts_le G)
  calc _ ≤ ((n : ℝ) * φ ^ n) ^ (1 / (n : ℝ)) :=
        rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))) (by positivity)
    _ = _ := by
        rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul (by positivity), one_div,
          mul_inv_cancel₀ (by positivity), rpow_one]
