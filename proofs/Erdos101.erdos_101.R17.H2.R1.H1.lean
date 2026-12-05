import OMAReductions.R_Erdos101_erdos_101_R17_H2_R1
import Mathlib
namespace OMAProof85082H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma mem_line_iff {u v w : ℝ²} (h : u ≠ v) : w ∈ line[ℝ, u, v] ↔ ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lineMap_coord, lineMap_coord]; ring
  · intro hD
    have hne : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
      by_contra hc; push Not at hc; exact h (r2_ext hc.1 hc.2)
    rcases hne with h0 | h1
    · have hne' : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      have hr : (w 0 - u 0) / (v 0 - u 0) * (v 0 - u 0) = w 0 - u 0 := div_mul_cancel₀ _ hne'
      refine ⟨(w 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]; linarith
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 1 - u 1) * hr - hD
    · have hne' : v 1 - u 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hr : (w 1 - u 1) / (v 1 - u 1) * (v 1 - u 1) = w 1 - u 1 := div_mul_cancel₀ _ hne'
      refine ⟨(w 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 0 - u 0) * hr + hD
      · rw [lineMap_coord]; linarith

lemma line_collinear (u v : ℝ²) : Collinear ℝ (line[ℝ, u, v] : Set ℝ²) := by
  rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ u v)]
  refine ⟨v -ᵥ u, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

lemma cap5 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (P : ℝ² → Prop) [DecidablePred P]
    (hP : ∀ u v w, u ∈ S → v ∈ S → w ∈ S → P u → P v → P w → u ≠ v → ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0) :
    (S.filter P).card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hG, hG5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter P).card by omega)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  have hGS : ∀ x ∈ G, x ∈ S ∧ P x := fun x hx => Finset.mem_filter.mp (hG hx)
  apply hS (G : Set ℝ²) (fun x hx => (hGS x hx).1) G.finite_toSet (by rw [Set.ncard_coe_finset, hG5])
  apply (line_collinear u v).subset
  intro w hw
  exact (mem_line_iff huv).mpr (hP u v w (hGS u hu).1 (hGS v hv).1 (hGS w hw).1 (hGS u hu).2
    (hGS v hv).2 (hGS w hw).2 huv)

lemma zero_D (α β γ : ℝ) (hab : α ≠ 0 ∨ β ≠ 0) (u v w : ℝ²) (hu : α * u 0 + β * u 1 + γ = 0)
    (hv : α * v 0 + β * v 1 + γ = 0) (hw : α * w 0 + β * w 1 + γ = 0) : ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  have e1 : α * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (w 1 - u 1) * (hv - hu) - (v 1 - u 1) * (hw - hu)
  have e2 : β * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (v 0 - u 0) * (hw - hu) - (w 0 - u 0) * (hv - hu)
  rcases hab with h | h
  · exact (mul_eq_zero.mp e1).resolve_left h
  · exact (mul_eq_zero.mp e2).resolve_left h

lemma line_D {u v x y z : ℝ²} (huv : u ≠ v) (hx : x ∈ line[ℝ, u, v]) (hy : y ∈ line[ℝ, u, v])
    (hz : z ∈ line[ℝ, u, v]) (hxy : x ≠ y) : ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
  have e : line[ℝ, x, y] = line[ℝ, u, v] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
  rw [← e] at hz
  exact (mem_line_iff hxy).mp hz

lemma line_cap4 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) {u v : ℝ²} (huv : u ≠ v) :
    (S.filter (fun x => x ∈ line[ℝ, u, v])).card ≤ 4 :=
  cap5 hS _ (fun x y z _ _ _ hx hy hz hxy => line_D huv hx hy hz hxy)

lemma ncard_eq_filter (L : AffineSubspace ℝ ℝ²) (X : Finset ℝ²) :
    ((L : Set ℝ²) ∩ (X : Set ℝ²)).ncard = (X.filter (fun p => p ∈ L)).card := by
  have e : ((L : Set ℝ²) ∩ (X : Set ℝ²)) = ((X.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [e, Set.ncard_coe_finset]

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩
lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq

lemma l4_fin (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply Set.Finite.subset (Finset.finite_toSet ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])))
  intro L hL
  obtain ⟨p, hp, q, hq, -, he⟩ := l4_det hL
  rw [Finset.coe_image]
  exact ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp, hq⟩), he⟩


lemma heavy_pairs :
  ∀ α β : ℝ, 0 < α → 0 < β → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ (S H : Finset ℝ²), N ≤ S.card → H ⊆ S → β * (S.card : ℝ) ≤ (H.card : ℝ) →
      ∀ adj : ℝ² → Finset ℝ²,
        (∀ b ∈ H, adj b ⊆ S ∧ α * (S.card : ℝ) ≤ ((adj b).card : ℝ)) →
        ρ * (S.card : ℝ) ^ 2 ≤
          (((H ×ˢ H).filter (fun p : ℝ² × ℝ² =>
            p.1 ≠ p.2 ∧ ρ * (S.card : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ))).card : ℝ) := by
  intro α β hα hβ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = α ^ 2 * β ^ 2 / 3 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  refine ⟨ρ, hρpos, ⌈1 / ρ⌉₊ + 1, ?_⟩
  intro S H hN hHS hH adj hadj
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.card := ⟨_, rfl⟩
  rw [← hn] at hN hH hadj ⊢
  have hnR : ((⌈1 / ρ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
  push_cast at hnR
  have hceil : 1 / ρ ≤ (⌈1 / ρ⌉₊ : ℝ) := Nat.le_ceil _
  have hnpos : (0 : ℝ) < n := by linarith [show (0 : ℝ) ≤ ⌈1 / ρ⌉₊ from Nat.cast_nonneg _, show 0 < 1 / ρ by positivity]
  have hρn : 1 ≤ ρ * n := by
    have : 1 / ρ ≤ n := by linarith
    rwa [div_le_iff₀ hρpos, mul_comm] at this
  -- degrees
  let d : ℝ² → ℕ := fun x => (H.filter (fun b => x ∈ adj b)).card
  have hadjS : ∀ b ∈ H, S.filter (fun x => x ∈ adj b) = adj b := by
    intro b hb
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(hadj b hb).1 h, h⟩⟩
  have hid1 : ∑ b ∈ H, (adj b).card = ∑ x ∈ S, d x := by
    calc ∑ b ∈ H, (adj b).card
        = ∑ b ∈ H, ∑ x ∈ S, (if x ∈ adj b then 1 else 0) := by
          apply Finset.sum_congr rfl; intro b hb
          rw [← Finset.card_filter, hadjS b hb]
      _ = ∑ x ∈ S, ∑ b ∈ H, (if x ∈ adj b then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ S, d x := by
          apply Finset.sum_congr rfl; intro x _
          rw [← Finset.card_filter]
  have hid2 : ∑ p ∈ H ×ˢ H, (adj p.1 ∩ adj p.2).card = ∑ x ∈ S, d x ^ 2 := by
    calc ∑ p ∈ H ×ˢ H, (adj p.1 ∩ adj p.2).card
        = ∑ p ∈ H ×ˢ H, ∑ x ∈ S, ((if x ∈ adj p.1 then 1 else 0) * (if x ∈ adj p.2 then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro p hp
          obtain ⟨hp1, -⟩ := Finset.mem_product.mp hp
          simp_rw [ite_zero_mul_ite_zero, mul_one]
          rw [← Finset.card_filter]
          congr 1
          ext x; simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun h => ⟨(hadj p.1 hp1).1 h.1, h⟩, fun h => h.2⟩
      _ = ∑ x ∈ S, ∑ p ∈ H ×ˢ H, ((if x ∈ adj p.1 then 1 else 0) * (if x ∈ adj p.2 then 1 else 0)) :=
          Finset.sum_comm
      _ = ∑ x ∈ S, d x ^ 2 := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_product, sq]
          simp only [d, Finset.card_filter, Finset.sum_mul_sum]
  -- real-valued bounds
  set Dsum : ℝ := ((∑ x ∈ S, d x : ℕ) : ℝ) with hDsum
  set Q : ℝ := ((∑ x ∈ S, d x ^ 2 : ℕ) : ℝ) with hQ
  have hHn : (H.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast Finset.card_le_card hHS
  have hD : α * β * (n : ℝ) ^ 2 ≤ Dsum := by
    rw [hDsum, ← hid1]
    push_cast
    have h1 : ∑ b ∈ H, (α * (n : ℝ)) ≤ ∑ b ∈ H, ((adj b).card : ℝ) :=
      Finset.sum_le_sum (fun b hb => (hadj b hb).2)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ α * (n : ℝ))
    nlinarith
  have hCS : Dsum ^ 2 ≤ n * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := d)
    rw [hDsum, hQ, hn]
    exact_mod_cast this
  have hQ1 : 3 * ρ * (n : ℝ) ^ 3 ≤ Q := by
    have h0 : 0 ≤ α * β * (n : ℝ) ^ 2 := by positivity
    have h1 : (α * β * (n : ℝ) ^ 2) ^ 2 ≤ Dsum ^ 2 := pow_le_pow_left₀ h0 hD 2
    have h2 : (n : ℝ) * (3 * ρ * (n : ℝ) ^ 3) ≤ n * Q := by
      rw [hρ]; nlinarith
    exact le_of_mul_le_mul_left h2 hnpos
  -- split the pair sum
  let good : ℝ² × ℝ² → Prop := fun p => p.1 ≠ p.2 ∧ ρ * (n : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ)
  let F : ℝ² × ℝ² → ℝ := fun p => ((adj p.1 ∩ adj p.2).card : ℝ)
  have hFle : ∀ p ∈ H ×ˢ H, F p ≤ n := by
    intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_product.mp hp
    have : (adj p.1 ∩ adj p.2).card ≤ n := by
      rw [hn]; exact Finset.card_le_card (Finset.inter_subset_left.trans (hadj p.1 hp1).1)
    show ((adj p.1 ∩ adj p.2).card : ℝ) ≤ n
    exact_mod_cast this
  have hQF : Q = ∑ p ∈ H ×ˢ H, F p := by
    rw [hQ, ← hid2]; push_cast; rfl
  have hsplit := Finset.sum_filter_add_sum_filter_not (H ×ˢ H) good F
  have hgood : ∑ p ∈ (H ×ˢ H).filter good, F p ≤ ((H ×ˢ H).filter good).card * n := by
    have := Finset.sum_le_card_nsmul ((H ×ˢ H).filter good) F n
      (fun p hp => hFle p (Finset.mem_filter.mp hp).1)
    rwa [nsmul_eq_mul] at this
  have hbad : ∑ p ∈ (H ×ˢ H).filter (fun p => ¬ good p), F p ≤
      ∑ p ∈ H ×ˢ H, (ρ * n + (if p.1 = p.2 then (n : ℝ) else 0)) := by
    calc ∑ p ∈ (H ×ˢ H).filter (fun p => ¬ good p), F p
        ≤ ∑ p ∈ (H ×ˢ H).filter (fun p => ¬ good p), (ρ * n + (if p.1 = p.2 then (n : ℝ) else 0)) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpH, hpg⟩ := Finset.mem_filter.mp hp
          by_cases he : p.1 = p.2
          · rw [if_pos he]; have := hFle p hpH; nlinarith
          · rw [if_neg he]
            have : ¬ (ρ * (n : ℝ) ≤ F p) := fun h => hpg ⟨he, h⟩
            linarith
      _ ≤ ∑ p ∈ H ×ˢ H, (ρ * n + (if p.1 = p.2 then (n : ℝ) else 0)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          have : 0 ≤ (if p.1 = p.2 then (n : ℝ) else 0) := by split_ifs <;> linarith
          positivity
  have hdiag : ∑ p ∈ H ×ˢ H, (ρ * n + (if p.1 = p.2 then (n : ℝ) else 0)) =
      (H.card : ℝ) ^ 2 * (ρ * n) + H.card * n := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
      Finset.sum_product]
    simp only [Finset.sum_ite_eq]
    rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  set G : ℝ := (((H ×ˢ H).filter good).card : ℝ) with hG
  have hQ2 : Q ≤ G * n + ρ * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 := by
    have hh2 : (H.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hHn 2
    have e1 : (H.card : ℝ) ^ 2 * (ρ * n) ≤ (n : ℝ) ^ 2 * (ρ * n) :=
      mul_le_mul_of_nonneg_right hh2 (by positivity)
    have e2 : (H.card : ℝ) * n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_right hHn hnpos.le
    rw [hQF, ← hsplit]
    nlinarith
  have hfin : (n : ℝ) * (ρ * (n : ℝ) ^ 2) ≤ n * G := by
    have : (n : ℝ) ^ 2 ≤ ρ * (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  exact le_of_mul_le_mul_left hfin hnpos


theorem main : OMA.R_Erdos101_erdos_101_R17_H2_R1.H1 := by
  intro η hη
  obtain ⟨ρ', hρ', N', hN'⟩ := heavy_pairs (3 * η) η (by positivity) hη
  refine ⟨ρ' / 2, by positivity, max N' (⌈8 / ρ'⌉₊ + 1), ?_⟩
  intro S Hs hN hnc hHS hH hdeg
  have hN1 : N' ≤ S.card := le_trans (le_max_left _ _) hN
  have hN2 : ⌈8 / ρ'⌉₊ + 1 ≤ S.card := le_trans (le_max_right _ _) hN
  let adj : ℝ² → Finset ℝ² := fun b => S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hadj : ∀ b ∈ Hs, adj b ⊆ S ∧ 3 * η * (S.card : ℝ) ≤ ((adj b).card : ℝ) := by
    intro b hb
    refine ⟨Finset.filter_subset _ _, ?_⟩
    let Lb := (l4_fin S).toFinset.filter (fun L => b ∈ L)
    have hLb : ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L} : Set (AffineSubspace ℝ ℝ²)) = ↑Lb := by
      ext L; simp [Lb, Set.Finite.mem_toFinset]
    have hdb := hdeg b hb
    rw [hLb, Set.ncard_coe_finset] at hdb
    have hpiece : ∀ L ∈ Lb, ((S.filter (fun x => x ∈ L)).erase b).card = 3 := by
      intro L hL
      obtain ⟨hL4, hbL⟩ := Finset.mem_filter.mp hL
      rw [Set.Finite.mem_toFinset] at hL4
      have h4 := l4_four hL4
      have hbS : b ∈ S := hHS hb
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hbS, hbL⟩), h4]
    have hdisj : (Lb : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => (S.filter (fun x => x ∈ L)).erase b) := by
      intro L hL L' hL' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨hxb, hx1⟩ := Finset.mem_erase.mp hx
      obtain ⟨-, hx1'⟩ := Finset.mem_erase.mp hx'
      obtain ⟨hL4, hbL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
      obtain ⟨hL4', hbL'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL')
      rw [Set.Finite.mem_toFinset] at hL4 hL4'
      apply hne
      rw [← line_eq_of_two hL4 hbL (Finset.mem_filter.mp hx1).2 (Ne.symm hxb),
        ← line_eq_of_two hL4' hbL' (Finset.mem_filter.mp hx1').2 (Ne.symm hxb)]
    have hsub : Lb.biUnion (fun L => (S.filter (fun x => x ∈ L)).erase b) ⊆ adj b := by
      intro x hx
      obtain ⟨L, hL, hxL⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hxb, hx1⟩ := Finset.mem_erase.mp hxL
      obtain ⟨hxS, hxL'⟩ := Finset.mem_filter.mp hx1
      obtain ⟨hL4, hbL⟩ := Finset.mem_filter.mp hL
      rw [Set.Finite.mem_toFinset] at hL4
      refine Finset.mem_filter.mpr ⟨hxS, hxb, ?_⟩
      rw [line_eq_of_two hL4 hbL hxL' (Ne.symm hxb)]; exact hL4
    have hcard : (Lb.biUnion (fun L => (S.filter (fun x => x ∈ L)).erase b)).card = 3 * Lb.card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hpiece, Finset.sum_const, smul_eq_mul, mul_comm]
    have := Finset.card_le_card hsub
    rw [hcard] at this
    have hR : (3 * Lb.card : ℝ) ≤ ((adj b).card : ℝ) := by exact_mod_cast this
    nlinarith
  have hpairs := hN' S Hs hN1 hHS hH adj hadj
  have hnR : ((⌈8 / ρ'⌉₊ + 1 : ℕ) : ℝ) ≤ S.card := by exact_mod_cast hN2
  push_cast at hnR
  have hceil : 8 / ρ' ≤ (⌈8 / ρ'⌉₊ : ℝ) := Nat.le_ceil _
  have hnpos : (0 : ℝ) < S.card := by
    linarith [show (0 : ℝ) ≤ ⌈8 / ρ'⌉₊ from Nat.cast_nonneg _, show 0 < 8 / ρ' by positivity]
  have h8 : 8 ≤ ρ' * S.card := by
    have : 8 / ρ' ≤ S.card := by linarith
    rwa [div_le_iff₀ hρ', mul_comm] at this
  have hpos : 0 < ((Hs ×ˢ Hs).filter (fun p : ℝ² × ℝ² =>
      p.1 ≠ p.2 ∧ ρ' * (S.card : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ))).card := by
    have : (0 : ℝ) < ((Hs ×ˢ Hs).filter (fun p : ℝ² × ℝ² =>
      p.1 ≠ p.2 ∧ ρ' * (S.card : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ))).card := by
      have : 0 < ρ' * (S.card : ℝ) ^ 2 := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp hpos
  obtain ⟨hmem, hne, hbig⟩ := Finset.mem_filter.mp huv
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
  simp only at hne hbig hu hv
  refine ⟨u, hu, v, hv, hne, (adj u ∩ adj v).filter (fun x => x ∉ line[ℝ, u, v]),
    (Finset.filter_subset _ _).trans (Finset.inter_subset_left.trans (Finset.filter_subset _ _)), ?_, ?_⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := adj u ∩ adj v) (fun x => x ∈ line[ℝ, u, v])
    have hon : ((adj u ∩ adj v).filter (fun x => x ∈ line[ℝ, u, v])).card ≤ 4 := by
      refine le_trans (Finset.card_le_card ?_) (line_cap4 hnc hne)
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hx1).1).1, hx2⟩
    have h1 : (((adj u ∩ adj v).filter (fun x => x ∈ line[ℝ, u, v])).card : ℝ) +
        (((adj u ∩ adj v).filter (fun x => ¬ x ∈ line[ℝ, u, v])).card : ℝ) = ((adj u ∩ adj v).card : ℝ) := by
      exact_mod_cast hsplit
    have h2 : (((adj u ∩ adj v).filter (fun x => x ∈ line[ℝ, u, v])).card : ℝ) ≤ 4 := by exact_mod_cast hon
    linarith
  · intro x hx
    obtain ⟨hx1, hxl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxu, hxv⟩ := Finset.mem_inter.mp hx1
    obtain ⟨-, hxu1, hxu2⟩ := Finset.mem_filter.mp hxu
    obtain ⟨-, hxv1, hxv2⟩ := Finset.mem_filter.mp hxv
    refine ⟨hxu1, hxv1, hxu2, hxv2, fun he => hxl ?_⟩
    have hv' : v ∈ line[ℝ, u, x] := by rw [he]; exact left_mem_affineSpan_pair ℝ _ _
    have e : line[ℝ, u, v] = line[ℝ, u, x] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hv' hne
    rw [e]; exact right_mem_affineSpan_pair ℝ _ _

end OMAProof85082H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R17_H2_R1.H1 := OMAProof85082H1.main
