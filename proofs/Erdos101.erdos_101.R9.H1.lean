import OMAReductions.R_Erdos101_erdos_101_R9
import Mathlib

-- Step Erdos101.erdos_101.R9.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9
-- Credit: @futurum-dev
-- four_lines_finite and four_points are copied from the merged reduction Erdos101.erdos_101.R5.

/-! V is the homogeneous lift p -> (p 0, p 1, 1) of S, and W consists of one normal vector nu(L) for every four-point
line L of S: the cross product of the lifts of two points spanning L, whose zero set (on lifts) is exactly L. Two
proportional normals have the same zero set, hence come from the same line; so the normals are pairwise
independent and there are as many of them as four-point lines. The lifts on the plane of nu(L) are the lifts of the
four points of S on L, and no central plane contains five lifts because no line contains five points of S. -/

namespace OMA101Homog

open EuclideanGeometry
open scoped Classical

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma lift_inj : Function.Injective (fun p : ℝ² => (![p 0, p 1, 1] : Fin 3 → ℝ)) := by
  intro p q heq
  ext i
  fin_cases i
  · simpa using congrFun heq 0
  · simpa using congrFun heq 1

end OMA101Homog

open EuclideanGeometry OMA101Homog in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9.H1 := by
  intro S hnc
  have hfin := four_lines_finite S
  have key : ∀ L : AffineSubspace ℝ ℝ², ∃ w : Fin 3 → ℝ, L ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (w ≠ 0 ∧ ∀ p : ℝ², p ∈ L ↔ w 0 * p 0 + w 1 * p 1 + w 2 = 0) := by
    intro L
    by_cases hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)
    · obtain ⟨⟨a, -, b, -, hne, rfl⟩, -⟩ := hL
      have h := OMA.R_Erdos101_erdos_101_R9.homog_collinear_iff_cross_dot hne
      exact ⟨![a 1 - b 1, b 0 - a 0, a 0 * b 1 - a 1 * b 0], fun _ => h⟩
    · exact ⟨0, fun h => absurd h hL⟩
  choose ν hν using key
  let lift : ℝ² → (Fin 3 → ℝ) := fun p => ![p 0, p 1, 1]
  have hlift : Function.Injective lift := lift_inj
  have hzero : ∀ L ∈ hfin.toFinset, ∀ p : ℝ²,
      p ∈ L ↔ ν L 0 * p 0 + ν L 1 * p 1 + ν L 2 = 0 :=
    fun L hL => (hν L (hfin.mem_toFinset.mp hL)).2
  have hνinj : ∀ L1 ∈ hfin.toFinset, ∀ L2 ∈ hfin.toFinset, ∀ t : ℝ, ν L1 = t • ν L2 → L1 = L2 := by
    intro L1 h1 L2 h2 t ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact (hν L1 (hfin.mem_toFinset.mp h1)).1 (by rw [ht, zero_smul])
    refine SetLike.ext fun p => ?_
    rw [hzero L1 h1, hzero L2 h2, ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h
      have h' : t * (ν L2 0 * p 0 + ν L2 1 * p 1 + ν L2 2) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h').resolve_left ht0
    · intro h
      linear_combination t * h
  refine ⟨S.image lift, hfin.toFinset.image ν, Finset.card_image_of_injective _ hlift,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hv
    intro h0
    have h2 := congrFun h0 2
    simp [lift] at h2
  · intro u hu v hv huv t ht
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hv
    have h2 := congrFun ht 2
    simp [lift] at h2
    have h2' : t = 1 := by linarith
    apply huv
    rw [ht, h2', one_smul]
  · intro w hw
    exact OMA.R_Erdos101_erdos_101_R9.homog_plane_five_free hnc w hw
  · intro w hw
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hw
    have hL' := hfin.mem_toFinset.mp hL
    refine ⟨(hν L hL').1, ?_⟩
    have himg : (S.image lift).filter (fun v => ν L 0 * v 0 + ν L 1 * v 1 + ν L 2 * v 2 = 0)
        = (S.filter (fun p => p ∈ L)).image lift := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨p, hpS, rfl⟩, hv0⟩
        exact ⟨p, ⟨hpS, (hzero L hL p).mpr (by simpa [lift] using hv0)⟩, rfl⟩
      · rintro ⟨p, ⟨hpS, hpL⟩, rfl⟩
        exact ⟨⟨p, hpS, rfl⟩, by simpa [lift] using (hzero L hL p).mp hpL⟩
    rw [himg, Finset.card_image_of_injective _ hlift]
    exact four_points hL'
  · intro w1 hw1 w2 hw2 hne t ht
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨L2, hL2, rfl⟩ := Finset.mem_image.mp hw2
    exact hne (by rw [hνinj L1 hL1 L2 hL2 t ht])
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (Finset.card_image_of_injOn (fun L1 h1 L2 h2 h12 =>
      hνinj L1 (Finset.mem_coe.mp h1) L2 (Finset.mem_coe.mp h2) 1 (by rw [one_smul]; exact h12))).ge
