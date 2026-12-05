import OMAStatements.S_mo_471801

open OMA.S_mo_471801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471801.main) := by
  intro hall
  obtain ⟨⟨a,b⟩,h,hout,_⟩ := hall 3 (by decide)
  let c := b^2 - a^2
  have hc : c = b^2 - a^2 := rfl
  have ha : c^2 - b^2 = a := congrArg Prod.fst h
  have hb' : (c^2 - b^2)^2 - c^2 = b := congrArg Prod.snd h
  rw [ha] at hb'
  have hs : a+b+c = 0 := by linear_combination -ha - hb' + hc
  have fa : a * (b-c-1) = 0 := by linear_combination (b-c)*hs + ha
  have fb : b * (c-a-1) = 0 := by linear_combination (c-a)*hs + hb'
  have fc : c * (a-b-1) = 0 := by linear_combination (a-b)*hs - hc
  apply hout
  rcases mul_eq_zero.mp fa with a0 | hbc
  · rcases mul_eq_zero.mp fb with b0 | hca
    · exact Or.inl (Prod.ext a0 b0)
    · right; left
      exact Prod.ext a0 (by linear_combination hs - hca - 2*a0)
  · rcases mul_eq_zero.mp fb with b0 | hca
    · right; right; right
      exact Prod.ext (by linear_combination hs + hbc - 2*b0) b0
    · rcases mul_eq_zero.mp fc with c0 | hab
      · right; right; left
        exact Prod.ext (by linear_combination c0 - hca) (by linear_combination hbc + c0)
      · have hn : (3 : ℂ) = 0 := by linear_combination -hbc - hca - hab
        norm_num at hn
