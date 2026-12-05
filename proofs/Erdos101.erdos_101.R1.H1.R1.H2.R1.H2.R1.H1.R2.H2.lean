import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-!
# Scratch proofs for Erdos101.R1.H1.R1.H2.R1.H2.{R2, R3} H1 and H2
-/

namespace ScratchR1H1R1H2R1H2

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem r2_h1 :
    ∀ m₁ m₂ : ℕ, ∀ W : Finset (ℝ² × ℝ²), m₁ + m₂ ≤ W.card →
      (∃ W' ⊆ W, W'.card = m₁ ∧ ∀ v ∈ W', (v.1 1 : ℝ) = v.2 1) ∨
      (∃ W' ⊆ W, W'.card = m₂ ∧ ∀ v ∈ W', (v.1 1 : ℝ) ≠ v.2 1) := by
  intro m₁ m₂ W hm
  have hpart := Finset.card_filter_add_card_filter_not (s := W) (p := fun v => (v.1 1 : ℝ) = v.2 1)
  by_cases h1 : m₁ ≤ (W.filter (fun v => (v.1 1 : ℝ) = v.2 1)).card
  · left
    obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq h1
    exact ⟨W', hW'sub.trans (Finset.filter_subset _ W), hW'card,
      fun v hv => (Finset.mem_filter.mp (hW'sub hv)).2⟩
  · right
    have h2 : m₂ ≤ (W.filter (fun v => ¬ (v.1 1 : ℝ) = v.2 1)).card := by omega
    obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq h2
    exact ⟨W', hW'sub.trans (Finset.filter_subset _ W), hW'card,
      fun v hv => (Finset.mem_filter.mp (hW'sub hv)).2⟩

private lemma totalDegree_mul_eq {A B : MvPolynomial (Fin 2) ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).totalDegree = A.totalDegree + B.totalDegree := by
  classical
  let e : MvPolynomial (Fin 2) ℝ ≃+* MvPolynomial (Fin 2) ℝ := RingEquiv.refl _
  exact MvPolynomial.totalDegree_mul_of_isDomain hA hB

private lemma factor_cover_aux :
    ∀ n : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree = n →
      ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ n ∧
        (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ n ∧ g ∣ F) ∧
        ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hF hdeg
    by_cases h0 : F.totalDegree = 0
    · refine ⟨∅, by simp, by simp, fun p hp => ?_⟩
      exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, eval_C] at hp
      rw [hC, hp, map_zero] at hF
      exact hF rfl
    · by_cases hirr : Irreducible F
      · refine ⟨{F}, by simp; omega, ?_, ?_⟩
        · intro g hg
          rw [Finset.mem_singleton.mp hg]
          exact ⟨hirr, le_of_eq hdeg, dvd_rfl⟩
        · intro p hp
          exact ⟨F, Finset.mem_singleton_self F, hp⟩
      · have hnu : ¬ IsUnit F := fun hu => by
          obtain ⟨u, hu⟩ := hu
          have : F.totalDegree = 0 := by
            have hinv : F * (u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) = 1 := by rw [← hu]; exact u.mul_inv
            have hu0 : ((u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) : MvPolynomial (Fin 2) ℝ) ≠ 0 := Units.ne_zero _
            have hsum := totalDegree_mul_eq hF hu0
            rw [hinv, MvPolynomial.totalDegree_one] at hsum
            omega
          exact h0 this
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨A, B, hFAB, hAnu, hBnu⟩ := hirr hnu
        have hA0 : A ≠ 0 := fun h => hF (by rw [hFAB, h, zero_mul])
        have hB0 : B ≠ 0 := fun h => hF (by rw [hFAB, h, mul_zero])
        have hApos : 0 < A.totalDegree := by
          by_contra hA0d
          have hAd : A.totalDegree = 0 := by omega
          have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hAd
          have hc0 : coeff 0 A ≠ 0 := fun h => hA0 (by rw [hAC, h, map_zero])
          exact hAnu (by rw [hAC]; exact (isUnit_iff_ne_zero.mpr hc0).map C)
        have hBpos : 0 < B.totalDegree := by
          by_contra hB0d
          have hBd : B.totalDegree = 0 := by omega
          have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hBd
          have hc0 : coeff 0 B ≠ 0 := fun h => hB0 (by rw [hBC, h, map_zero])
          exact hBnu (by rw [hBC]; exact (isUnit_iff_ne_zero.mpr hc0).map C)
        have hsum : A.totalDegree + B.totalDegree = n := by
          rw [← hdeg, hFAB]
          exact (totalDegree_mul_eq hA0 hB0).symm
        obtain ⟨CA, hCAcard, hCA, hCAcov⟩ := ih A.totalDegree (by omega) A hA0 rfl
        obtain ⟨CB, hCBcard, hCB, hCBcov⟩ := ih B.totalDegree (by omega) B hB0 rfl
        refine ⟨CA ∪ CB, (Finset.card_union_le CA CB).trans (by omega), ?_, ?_⟩
        · intro g hg
          rcases Finset.mem_union.mp hg with hgA | hgB
          · obtain ⟨gi, gd, gdv⟩ := hCA g hgA
            exact ⟨gi, by omega, dvd_trans gdv ⟨B, hFAB⟩⟩
          · obtain ⟨gi, gd, gdv⟩ := hCB g hgB
            exact ⟨gi, by omega, dvd_trans gdv ⟨A, by rw [hFAB, mul_comm]⟩⟩
        · intro p hp
          rw [hFAB, map_mul, mul_eq_zero] at hp
          rcases hp with hpA | hpB
          · obtain ⟨g, hg, hgp⟩ := hCAcov p hpA
            exact ⟨g, Finset.mem_union_left CB hg, hgp⟩
          · obtain ⟨g, hg, hgp⟩ := hCBcov p hpB
            exact ⟨g, Finset.mem_union_right CA hg, hgp⟩

theorem r2_h2 :
    ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d ∧
        (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ d ∧ g ∣ F) ∧
        ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0 := by
  intro d F hF hdeg
  obtain ⟨C, hcard, hC, hcov⟩ := factor_cover_aux F.totalDegree F hF rfl
  exact ⟨C, hcard.trans hdeg, fun g hg => ⟨(hC g hg).1, (hC g hg).2.1.trans hdeg, (hC g hg).2.2⟩, hcov⟩

theorem r3_h1 :
    ∀ F : MvPolynomial (Fin 2) ℝ, ∀ p q v1 v2 w : ℝ²,
      eval (fun i => p i) F ≠ 0 → eval (fun i => q i) F ≠ 0 → p ≠ q →
      eval (fun i => v1 i) F = 0 → eval (fun i => v2 i) F = 0 → eval (fun i => w i) F = 0 →
      w ≠ v1 → w ≠ v2 → w ∉ line[ℝ, p, q] →
      w ∈ line[ℝ, p, v1] → w ∈ line[ℝ, q, v2] →
      v1 ≠ v2 ∧ v1 ∉ line[ℝ, p, q] ∧ v2 ∉ line[ℝ, p, q] := by
  intro F p q v1 v2 w hpF hqF hpq hv1F hv2F hwF hwv1 hwv2 hwnot hwp hwq
  have hpv1 : p ≠ v1 := fun h => hpF (h ▸ hv1F)
  have hqv2 : q ≠ v2 := fun h => hqF (h ▸ hv2F)
  have hv1not : v1 ∉ line[ℝ, p, q] := by
    intro hv1
    have hEq : line[ℝ, p, v1] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p q) hv1 hpv1
    exact hwnot (hEq ▸ hwp)
  have hv2not : v2 ∉ line[ℝ, p, q] := by
    intro hv2
    have hEq : line[ℝ, q, v2] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ p q) hv2 hqv2
    exact hwnot (hEq ▸ hwq)
  have hv12 : v1 ≠ v2 := by
    intro heq
    subst heq
    have h1 : line[ℝ, w, v1] = line[ℝ, p, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hwp (right_mem_affineSpan_pair ℝ p v1) hwv1
    have h2 : line[ℝ, w, v1] = line[ℝ, q, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hwq (right_mem_affineSpan_pair ℝ q v1) hwv1
    have hL : line[ℝ, p, v1] = line[ℝ, q, v1] := h1.symm.trans h2
    have hqL : q ∈ line[ℝ, p, v1] := hL ▸ left_mem_affineSpan_pair ℝ q v1
    have hpqL : line[ℝ, p, q] = line[ℝ, p, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p v1) hqL hpq
    exact hwnot (hpqL.symm ▸ hwp)
  exact ⟨hv12, hv1not, hv2not⟩

theorem r3_h2 :
    ∀ m : ℕ, ∀ W : Finset (ℝ² × ℝ²), 4 * m ≤ W.card →
      (∀ v ∈ W, v.1 ≠ v.2) →
      ∃ W' ⊆ W, W'.card = m ∧ Disjoint (W'.image Prod.fst) (W'.image Prod.snd) := by
  intro m W hm hne
  let V := W.image Prod.fst ∪ W.image Prod.snd
  let good : (V → Fin 2) → Finset (ℝ² × ℝ²) := fun c =>
    W.filter (fun v => ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, c ⟨v.1, h1⟩ = 0 ∧ c ⟨v.2, h2⟩ = 1)
  have hsingle : ∀ v ∈ W,
      4 * (Finset.univ.filter (fun c : V → Fin 2 =>
        ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, c ⟨v.1, h1⟩ = 0 ∧ c ⟨v.2, h2⟩ = 1)).card =
      Fintype.card (V → Fin 2) := by
    intro v hv
    have hv1 : v.1 ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hv)
    have hv2 : v.2 ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hv)
    let a : V := ⟨v.1, hv1⟩
    let b : V := ⟨v.2, hv2⟩
    have hab : a ≠ b := fun h => hne v hv (congrArg Subtype.val h)
    let S0 := Finset.univ.filter (fun c : V → Fin 2 =>
      ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, c ⟨v.1, h1⟩ = 0 ∧ c ⟨v.2, h2⟩ = 1)
    let g : (Fin 2 × Fin 2) × S0 → (V → Fin 2) := fun ⟨⟨k1, k2⟩, ⟨c, _⟩⟩ x =>
      if x = a then k1 else if x = b then k2 else c x
    have hbij : Function.Bijective g := by
      constructor
      · rintro ⟨⟨k1, k2⟩, ⟨c1, hc1⟩⟩ ⟨⟨j1, j2⟩, ⟨c2, hc2⟩⟩ hEq
        have hk1 : k1 = j1 := by
          have := congrFun hEq a
          simpa [g] using this
        have hk2 : k2 = j2 := by
          have := congrFun hEq b
          simpa [g, hab.symm] using this
        have hc : c1 = c2 := by
          funext x
          by_cases hxa : x = a
          · subst hxa
            obtain ⟨_, _, ha1, _⟩ := (Finset.mem_filter.mp hc1).2
            obtain ⟨_, _, ha2, _⟩ := (Finset.mem_filter.mp hc2).2
            exact ha1.trans ha2.symm
          · by_cases hxb : x = b
            · subst hxb
              obtain ⟨_, _, _, hb1⟩ := (Finset.mem_filter.mp hc1).2
              obtain ⟨_, _, _, hb2⟩ := (Finset.mem_filter.mp hc2).2
              exact hb1.trans hb2.symm
            · have := congrFun hEq x
              simpa [g, hxa, hxb] using this
        subst hk1; subst hk2; subst hc; rfl
      · intro c
        let c0 : V → Fin 2 := fun x => if x = a then 0 else if x = b then 1 else c x
        have hc0 : c0 ∈ S0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hv2, ?_, ?_⟩
          · simp [c0, a]
          · simp [c0, b, hab.symm]
        refine ⟨⟨⟨c a, c b⟩, ⟨c0, hc0⟩⟩, ?_⟩
        funext x
        by_cases hxa : x = a
        · simp [g, hxa]
        · by_cases hxb : x = b
          · simp [g, hxb, hab.symm]
          · simp [g, c0, hxa, hxb]
    have hcard := Fintype.card_of_bijective hbij
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
    have h4 : 2 * 2 * S0.card = 4 * S0.card := by ring
    rw [h4] at hcard
    exact hcard
  have hsum : 4 * ∑ c : V → Fin 2, (good c).card = W.card * Fintype.card (V → Fin 2) := by
    have hswap : ∑ c : V → Fin 2, (good c).card =
        ∑ v ∈ W, (Finset.univ.filter (fun c : V → Fin 2 =>
          ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, c ⟨v.1, h1⟩ = 0 ∧ c ⟨v.2, h2⟩ = 1)).card := by
      simp_rw [good, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    calc ∑ v ∈ W, 4 * (Finset.univ.filter (fun c : V → Fin 2 =>
            ∃ h1 : v.1 ∈ V, ∃ h2 : v.2 ∈ V, c ⟨v.1, h1⟩ = 0 ∧ c ⟨v.2, h2⟩ = 1)).card
        = ∑ _v ∈ W, Fintype.card (V → Fin 2) := Finset.sum_congr rfl hsingle
      _ = W.card * Fintype.card (V → Fin 2) := by simp
  have hex : ∃ c : V → Fin 2, W.card ≤ 4 * (good c).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ c : V → Fin 2, 4 * (good c).card < ∑ _c : V → Fin 2, W.card := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hall c
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum, mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨c, hc⟩ := hex
  have hm_good : m ≤ (good c).card := by omega
  obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hm_good
  refine ⟨W', hW'sub.trans (Finset.filter_subset _ W), hW'card, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨v1, hv1W', rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨v2, hv2W', hv2eq⟩ := Finset.mem_image.mp hx2
  obtain ⟨_, h1a, _, hc1, _⟩ := Finset.mem_filter.mp (hW'sub hv1W')
  obtain ⟨_, _, h2b, _, hc2⟩ := Finset.mem_filter.mp (hW'sub hv2W')
  have hsub : (⟨v1.1, h1a⟩ : V) = ⟨v2.2, h2b⟩ := Subtype.ext hv2eq.symm
  rw [hsub] at hc1
  rw [hc1] at hc2
  exact absurd hc2 (by decide)

end ScratchR1H1R1H2R1H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := ScratchR1H1R1H2R1H2.r2_h2
