import FormalConjectures.ErdosProblems.«669»

/-! Two-element subsets determine lines, and points on a parabola give distinct lines. -/

open Erdos669
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.k_two := by
  classical
  intro n
  let P (U : Finset ℝ²) : AffineSubspace ℝ ℝ² := affineSpan ℝ (U : Set ℝ²)
  have a (S : Finset ℝ²) : linesWithAtLeastPointsFor 2 (S : Set ℝ²) ⊆
      P '' (S.powersetCard 2 : Set (Finset ℝ²)) := by
    rintro _ ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
    exact ⟨{p, q}, Finset.mem_powersetCard.2 ⟨Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq),
      Finset.card_pair_eq_two_iff.2 hpq⟩, by simp [P]⟩
  have hup : maxLinesAtLeast 2 n ≤ n.choose 2 := by
    refine csSup_le' ?_
    rintro _ ⟨S, rfl, rfl⟩
    calc _ ≤ (P '' (S.powersetCard 2 : Set (Finset ℝ²))).ncard :=
          Set.ncard_le_ncard (a S) ((S.powersetCard 2).finite_toSet.image _)
      _ ≤ _ := Set.ncard_image_le (S.powersetCard 2).finite_toSet
      _ = _ := by rw [Set.ncard_coe_finset, Finset.card_powersetCard]
  let pt (x : ℝ) : ℝ² := WithLp.toLp 2 ![x, x ^ 2]
  have hpt : Function.Injective pt := fun x y h => by simpa [pt] using congrArg (· 0) h
  let S : Finset ℝ² := (Finset.range n).map ⟨fun j : ℕ => pt j, fun _ _ h => by exact_mod_cast hpt h⟩
  have hSn : S.card = n := by simp [S]
  have hSr {p} (hp : p ∈ S) : p ∈ Set.range pt := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hp; exact ⟨j, rfl⟩
  have hpi {U : Finset ℝ²} (hU : U ∈ S.powersetCard 2) : (P U : Set ℝ²) ∩ S = U := by
    obtain ⟨hUS, hc⟩ := Finset.mem_powersetCard.1 hU
    obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.1 hc
    obtain ⟨x, rfl⟩ := hSr (hUS (by simp : p ∈ _)); obtain ⟨y, rfl⟩ := hSr (hUS (by simp : q ∈ _))
    refine Set.Subset.antisymm ?_ fun _ hz => ⟨subset_affineSpan ℝ _ hz, hUS hz⟩
    rintro z ⟨hz, hzS⟩
    obtain ⟨w, rfl⟩ := hSr hzS
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 (by simpa [P] using hz : pt w ∈ line[ℝ, pt x, pt y])
    have h0 := congrArg (· 0) ht
    have h1 := congrArg (· 1) ht
    simp [AffineMap.lineMap_apply_module, pt, PiLp.add_apply, PiLp.smul_apply] at h0 h1
    have h : (w - x) * (w - y) = 0 := by linear_combination (x + y) * h0 - h1
    rcases mul_eq_zero.1 h with hw | hw <;> simp [sub_eq_zero.1 hw]
  have hlo : n.choose 2 ≤ maxLinesExactly 2 n := by
    refine le_csSup (lineCountsExactly_bddAbove 2 n) ⟨S, hSn, ?_⟩
    have hinj : Set.InjOn P (S.powersetCard 2 : Set (Finset ℝ²)) := fun U hU V hV h =>
      Finset.coe_injective (by rw [← hpi hU, ← hpi hV, h])
    have heq : EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²) =
        P '' (S.powersetCard 2 : Set (Finset ℝ²)) := Set.Subset.antisymm
      ((linesWithPointsFor_subset_linesWithAtLeastPointsFor 2 _).trans (a S))
      (by rintro _ ⟨U, hU, rfl⟩
          obtain ⟨hUS, hc⟩ := Finset.mem_powersetCard.1 hU
          refine ⟨?_, by rw [hpi hU, Set.ncard_coe_finset, hc]⟩
          obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hc
          exact ⟨p, hUS (by simp), q, hUS (by simp), hpq, by simp [P]⟩)
    rw [heq, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_powersetCard, hSn]
  have := erdos_669.variants.exactly_le_atLeast 2 n
  omega
