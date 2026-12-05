import OMAStatements.S_mo_453046

open OMA.S_mo_453046

private def curve (p : Perimeter) : Fin 3 → ℝ := ![p.1.1, p.1.2, p.1.1 * p.1.2]

theorem OMA.solution : type_of% @OMA.S_mo_453046.main := by
  let pp : Perimeter := ⟨(1,1),by norm_num⟩
  let pm : Perimeter := ⟨(1,-1),by norm_num⟩
  let mp : Perimeter := ⟨(-1,1),by norm_num⟩
  let mm : Perimeter := ⟨(-1,-1),by norm_num⟩
  refine ⟨curve, ?_, ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [curve] <;> fun_prop
  · intro p q h
    apply Subtype.ext
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  · refine ⟨⟨pp, by norm_num [pp,curve]⟩, ?_⟩
    rintro _ ⟨p,rfl⟩
    exact (le_max_left _ _).trans p.2.le
  · refine ⟨⟨pp, by norm_num [pp,curve]⟩, ?_⟩
    rintro _ ⟨p,rfl⟩
    exact (le_max_right _ _).trans p.2.le
  · intro n b hn
    by_contra h
    push Not at h
    have hs (p : Perimeter) : ((∑ i, n i * curve p i) - b)^2 < 1 :=
      (sq_lt_one_iff_abs_lt_one _).2 (h p)
    have h1 := hs pp
    have h2 := hs pm
    have h3 := hs mp
    have h4 := hs mm
    norm_num [curve, pp, pm, mp, mm, Fin.sum_univ_succ] at h1 h2 h3 h4 hn
    nlinarith only [hn, (sq_lt_one_iff_abs_lt_one _).2 h1, (sq_lt_one_iff_abs_lt_one _).2 h2,
      (sq_lt_one_iff_abs_lt_one _).2 h3, (sq_lt_one_iff_abs_lt_one _).2 h4, sq_nonneg b]
