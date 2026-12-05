import FormalConjectures.ErdosProblems.«189»

/-! The first formal solution used the rectangle colouring of Vjekoslav Kovač,
formalized by Alexeev and Kovač with Aristotle. This direct proof for squares
colours half-unit cells periodically in each coordinate. -/
namespace OMA

noncomputable def stripe (x : ℝ) : Fin 4 :=
  ⟨(⌊2*x⌋ % 4).toNat, by omega⟩

lemma stripe_close {x y : ℝ} (same : stripe x = stripe y)
    (unit : (x-y)^2 ≤ 1) : (x-y)^2 < 1/4 := by
  have residue := congrArg Fin.val same
  change (⌊2*x⌋ % 4).toNat = (⌊2*y⌋ % 4).toNat at residue
  have hx := Int.floor_le (2*x)
  have hx' := Int.lt_floor_add_one (2*x)
  have hy := Int.floor_le (2*y)
  have hy' := Int.lt_floor_add_one (2*y)
  obtain ⟨lo, hi⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp unit)
  have upper : (⌊2*x⌋ : ℤ) < ⌊2*y⌋ + 4 := by
    exact_mod_cast (show (⌊2*x⌋ : ℝ) < (⌊2*y⌋ : ℝ) + 4 by linarith)
  have lower : (⌊2*y⌋ : ℤ) < ⌊2*x⌋ + 4 := by
    exact_mod_cast (show (⌊2*y⌋ : ℝ) < (⌊2*x⌋ : ℝ) + 4 by linarith)
  have eq : ⌊2*x⌋ = ⌊2*y⌋ := by omega
  rw [eq] at hx hx'
  have left : 0 < 1/2 - (x-y) := by linarith
  have right : 0 < 1/2 + (x-y) := by linarith
  nlinarith [mul_pos left right]

end OMA

theorem OMA.solution : type_of% @Erdos189.erdos_189.variants.square := by
  classical
  intro h
  let encode := Fintype.equivFin (Fin 2 → Fin 4)
  obtain ⟨k, hk⟩ := h _ (by decide) (fun x => encode (fun i => stripe (x i)))
  obtain ⟨a,b,c,d,mono,_,area,shape⟩ := hk 1 zero_lt_one
  have ha := mono (show a ∈ ({a,b,c,d} : Set _) by simp)
  have hb := mono (show b ∈ ({a,b,c,d} : Set _) by simp)
  have colors := encode.injective (ha.trans hb.symm)
  have side := shape.2.2.2
  change dist a b * dist b c = 1 at area
  rw [← side, ← sq, EuclideanSpace.dist_sq_eq] at area
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at area
  have small (i : Fin 2) (hi : (a i-b i)^2 ≤ 1) :=
    stripe_close (congrFun colors i) hi
  linarith [small 0 (by nlinarith [sq_nonneg (a 1-b 1)]),
    small 1 (by nlinarith [sq_nonneg (a 0-b 0)])]
