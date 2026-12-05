import OMAStatements.S_mo_277570

open OMA.S_mo_277570

theorem OMA.solution : type_of% @OMA.S_mo_277570.main := by
  intro x y
  dsimp
  set r := x^2+y^2
  have hr : x*P x y + y*Q x y = r*(1-r)*(r-3) := by unfold P Q r; dsimp; ring
  have ha : x*Q x y - y*P x y = r*(2-r) := by unfold P Q r; dsimp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [hr, ha, h]
    norm_num
  · intro h
    rw [hr, ha, h]
    norm_num
  · intro h1 h3
    rw [hr, show r*(1-r)*(r-3) = r*(r-1)*(3-r) by ring]
    positivity
  · constructor
    · rintro ⟨hp,hq⟩
      rw [hp, hq] at hr ha
      have hr0 : r = 0 := by
        by_contra h
        have h2 : 2-r = 0 := (mul_eq_zero.mp (by linarith [ha])).resolve_left h
        have he : r = 2 := by linarith
        rw [he] at hr
        norm_num at hr
      have hx : x^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, show x^2+y^2 = 0 from hr0]
      have hy : y^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, show x^2+y^2 = 0 from hr0]
      constructor
      · by_contra h
        exact pow_ne_zero 2 h hx
      · by_contra h
        exact pow_ne_zero 2 h hy
    · rintro ⟨rfl,rfl⟩
      norm_num [P,Q]