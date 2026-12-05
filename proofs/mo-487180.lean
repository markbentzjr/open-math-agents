import OMAStatements.S_mo_487180

/-!
Take the four pairwise sums of two pairs of functions. The two pairs have
disjoint sets of disagreement, so every one of the four functions has a
distinct partner with the same value at every specified point.
-/

namespace OMA.MO487180

open OMA.S_mo_487180

private noncomputable def u (a : Bool) (x : ℝ) : ℤ :=
  if a then 2 * ⌊2 * x⌋ else ⌊x⌋ + ⌊3 * x⌋

private noncomputable def v (b : Bool) (x : ℝ) : ℤ :=
  if b then ⌊2 * x⌋ + ⌊3 * x⌋ else ⌊x⌋ + ⌊4 * x⌋

private noncomputable def candidate (ab : Bool × Bool) (x : ℝ) : ℤ :=
  u ab.1 x + v ab.2 x

private theorem shiftFloor (x : ℝ) (k : ℤ) :
    ⌊(k : ℝ) * x⌋ = ⌊(k : ℝ) * (x - ⌊x⌋)⌋ + k * ⌊x⌋ := by
  have he : (k : ℝ) * x =
      (k : ℝ) * (x - ⌊x⌋) + ((k * ⌊x⌋ : ℤ) : ℝ) := by
    push_cast
    ring
  rw [he, Int.floor_add_intCast]

private theorem ties (x : ℝ) : u false x = u true x ∨ v false x = v true x := by
  let t : ℝ := x - ⌊x⌋
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le x)
  have htz : t < 1 :=
    sub_lt_iff_lt_add.mpr (by simpa [add_comm] using Int.lt_floor_add_one x)
  have h2 : ⌊2 * x⌋ = ⌊2 * t⌋ + 2 * ⌊x⌋ := by
    exact_mod_cast shiftFloor x 2
  have h3 : ⌊3 * x⌋ = ⌊3 * t⌋ + 3 * ⌊x⌋ := by
    exact_mod_cast shiftFloor x 3
  have h4 : ⌊4 * x⌋ = ⌊4 * t⌋ + 4 * ⌊x⌋ := by
    exact_mod_cast shiftFloor x 4
  have floor_value (z : ℝ) (i : ℤ) (hlo : (i : ℝ) ≤ z)
      (hhi : z < (i : ℝ) + 1) : ⌊z⌋ = i := Int.floor_eq_iff.mpr ⟨hlo, hhi⟩
  have uTie (h : ⌊3 * t⌋ = 2 * ⌊2 * t⌋) : u false x = u true x := by
    simp only [u, Bool.false_eq_true, ↓reduceIte]
    rw [h3, h2, h]
    ring
  have vTie (h : ⌊4 * t⌋ = ⌊2 * t⌋ + ⌊3 * t⌋) : v false x = v true x := by
    simp only [v, Bool.false_eq_true, ↓reduceIte]
    rw [h4, h2, h3, h]
    ring
  by_cases hlow : t < 1 / 3
  · left
    apply uTie
    rw [show ⌊3 * t⌋ = 0 by exact floor_value _ _ (by norm_num; linarith) (by norm_num; linarith),
      show ⌊2 * t⌋ = 0 by exact floor_value _ _ (by norm_num; linarith) (by norm_num; linarith)] <;> norm_num
  by_cases hhigh : 2 / 3 ≤ t
  · left
    apply uTie
    rw [show ⌊3 * t⌋ = 2 by exact floor_value _ _ (by norm_num; linarith) (by norm_num; linarith),
      show ⌊2 * t⌋ = 1 by exact floor_value _ _ (by norm_num; linarith) (by norm_num; linarith)] <;> norm_num
  right
  apply vTie
  have hf3 : ⌊3 * t⌋ = 1 := floor_value _ _ (by norm_num; linarith) (by norm_num; linarith)
  rw [hf3]
  by_cases hhalf : t < 1 / 2
  · rw [show ⌊4 * t⌋ = 1 by exact floor_value _ _ (by norm_num; linarith) (by norm_num; linarith),
      show ⌊2 * t⌋ = 0 by exact floor_value _ _ (by norm_num; linarith) (by norm_num; linarith)] <;> norm_num
  · rw [show ⌊4 * t⌋ = 2 by exact floor_value _ _ (by norm_num; linarith) (by norm_num; linarith),
      show ⌊2 * t⌋ = 1 by exact floor_value _ _ (by norm_num; linarith) (by norm_num; linarith)] <;> norm_num

private theorem eachFloorSum (a b : Bool) : isFloorSum (candidate (a, b)) := by
  cases a <;> cases b
  · refine ⟨[1, 3, 1, 4], by decide, funext fun x => ?_⟩
    simp [candidate, u, v, floorSum, add_assoc]
  · refine ⟨[1, 3, 2, 3], by decide, funext fun x => ?_⟩
    simp [candidate, u, v, floorSum, add_assoc]
  · refine ⟨[2, 2, 1, 4], by decide, funext fun x => ?_⟩
    simp [candidate, u, v, floorSum, two_mul, add_assoc]
  · refine ⟨[2, 2, 2, 3], by decide, funext fun x => ?_⟩
    simp [candidate, u, v, floorSum, two_mul, add_assoc]

private theorem flipFirst (a b : Bool) : candidate (!a, b) ≠ candidate (a, b) := by
  intro h
  have he := congrFun h (1 / 3 : ℝ)
  cases a <;> cases b <;> norm_num [candidate, u, v] at he

private theorem flipSecond (a b : Bool) : candidate (a, !b) ≠ candidate (a, b) := by
  intro h
  have he := congrFun h (1 / 4 : ℝ)
  cases a <;> cases b <;> norm_num [candidate, u, v] at he

theorem disproof : ¬ (type_of% @OMA.S_mo_487180.main) := by
  classical
  intro h
  let S := (Finset.univ : Finset (Bool × Bool)).image candidate
  have memCandidate (ab : Bool × Bool) : candidate ab ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hn : S.Nonempty := ⟨candidate (false, false), memCandidate _⟩
  have hs : ∀ f ∈ S, isFloorSum f := by
    intro f hf
    obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hf
    exact eachFloorSum a b
  obtain ⟨x, _, f, hf, hstrict⟩ := h S hn hs
  obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hf
  rcases ties x with hu | hv
  · have he : candidate (!a, b) x = candidate (a, b) x := by
      cases a <;> simp [candidate, hu]
    exact (ne_of_lt (hstrict _ (memCandidate _) (flipFirst a b))) he.symm
  · have he : candidate (a, !b) x = candidate (a, b) x := by
      cases b <;> simp [candidate, hv]
    exact (ne_of_lt (hstrict _ (memCandidate _) (flipSecond a b))) he.symm

end OMA.MO487180

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487180.main) := OMA.MO487180.disproof
