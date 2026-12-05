import FormalConjectures.ErdosProblems.«652»

/-! Elekes's construction on an axis and concentric circles. -/

open scoped EuclideanGeometry
open Finset Filter Erdos652

theorem OMA.solution : type_of% @Erdos652.erdos_652.variants.elekes := by
  classical
  intro k
  refine ⟨5 * (k : ℝ) + 3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with n hkn h1
  let m := n.sqrt + 1
  let anc (h : ℕ) : ℝ² := WithLp.toLp 2 ![(h : ℝ), 0]
  let grd (p : Fin m × Fin m) : ℝ² := WithLp.toLp 2 ![-(p.1.1 : ℝ), √((m : ℝ) ^ 2 + p.2.1 - (p.1.1 : ℝ) ^ 2)]
  have hnn (p : Fin m × Fin m) : 0 ≤ (m : ℝ) ^ 2 + p.2.1 - (p.1.1 : ℝ) ^ 2 := by
    nlinarith [show (p.1.1 : ℝ) ≤ m by exact_mod_cast p.1.2.le, p.1.1.cast_nonneg (α := ℝ), p.2.1.cast_nonneg (α := ℝ)]
  have hai : Function.Injective anc := fun a b h => by simpa [anc] using h
  have hgi : Function.Injective grd := fun p q h => by
    simp [grd] at h
    obtain ⟨h1, h2⟩ := h
    rw [Real.sqrt_inj (hnn p) (hnn q), h1] at h2
    exact Prod.ext (Fin.ext h1) (Fin.ext (by simpa using h2))
  let A := (range k).image anc
  have ha : A.card = k := by simp [A, card_image_of_injective _ hai]
  have hb : (univ.image grd).card = m * m := by simp [card_image_of_injective _ hgi]
  obtain ⟨pts, hA, hpts, hcard⟩ := exists_subsuperset_card_eq (subset_union_left : A ⊆ A ∪ univ.image grd) (ha ▸ hkn)
    ((Nat.lt_succ_sqrt n).le.trans (hb ▸ card_le_card subset_union_right))
  refine ⟨pts, hcard, ha.ge.trans (card_le_card fun x hx => ?_)⟩
  obtain ⟨h, hh', rfl⟩ := mem_image.mp hx
  refine mem_filter.2 ⟨hA (mem_image_of_mem _ hh'), ?_⟩
  have hsub : ((pts.erase (anc h)).image (dist · (anc h))) ⊆ (A.image (dist · (anc h))) ∪
      (range ((2 * k + 1) * m)).image fun j : ℕ => √((m : ℝ) ^ 2 + (h : ℝ) ^ 2 + j) := by
    rintro _ hy; obtain ⟨y, hypts, rfl⟩ := mem_image.mp hy
    rcases mem_union.mp (hpts (mem_of_mem_erase hypts)) with ha' | hb'
    · exact mem_union_left _ (mem_image_of_mem _ ha')
    · obtain ⟨p, _, rfl⟩ := mem_image.mp hb'
      refine mem_union_right _ (mem_image.2 ⟨p.2.1 + 2 * h * p.1.1, mem_range.2 ?_, ?_⟩)
      · nlinarith [Nat.mul_le_mul (mem_range.mp hh') p.1.2, p.2.2]
      · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; congr 1
        simp only [Real.dist_eq, sq_abs]
        change _ = (-(p.1.1 : ℝ) - h) ^ 2 + (√_ - 0) ^ 2
        rw [sub_zero, Real.sq_sqrt (hnn p)]; push_cast; ring
  have hdd : distinctDistancesFrom pts (anc h) ≤ k + (2 * k + 1) * m := by
    unfold distinctDistancesFrom
    convert (card_le_card hsub).trans ((card_union_le ..).trans
      (add_le_add (card_image_le.trans ha.le) (card_image_le.trans (card_range _).le)))
    rfl
  have hddR : (distinctDistancesFrom pts (anc h) : ℝ) ≤ k + (2 * k + 1) * (n.sqrt + 1) := by exact_mod_cast hdd
  nlinarith [Real.nat_sqrt_le_real_sqrt (a := n), Real.one_le_sqrt.2 (by exact_mod_cast h1 : (1 : ℝ) ≤ n), k.cast_nonneg (α := ℝ)]
