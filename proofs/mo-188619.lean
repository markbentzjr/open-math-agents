import OMAStatements.S_mo_188619
import Mathlib

open OMA.S_mo_188619

private theorem recovers (t : ℚ) :
    let p := rationalStereographic (some t)
    p.2 / (1+p.1) = t := by
  change (2*t/(1+t^2))/(1+(1-t^2)/(1+t^2)) = t
  have hd : 0 < 1+t^2 := by positivity
  have he : 1+(1-t^2)/(1+t^2) = 2/(1+t^2) := by
    field_simp
    ring
  rw [he]
  field_simp

private theorem finite_fst_ne (t : ℚ) : (rationalStereographic (some t)).1 ≠ -1 := by
  change (1-t^2)/(1+t^2) ≠ -1
  have hd : 0 < 1+t^2 := by positivity
  intro h
  have he := (div_eq_iff hd.ne').mp h
  linarith

private theorem reconstructs (x y : ℚ) (h : x^2+y^2=1) (hx : x ≠ -1) :
    rationalStereographic (some (y/(1+x))) = (x,y) := by
  have hn : 1+x ≠ 0 := by intro e; exact hx (by linarith)
  have ha : 1+(y/(1+x))^2 = 2/(1+x) := by
    rw [div_pow]
    field_simp
    linear_combination h
  have hb : 1-(y/(1+x))^2 = (2*x)/(1+x) := by
    rw [div_pow]
    field_simp
    linear_combination -h
  apply Prod.ext
  · change (1-(y/(1+x))^2)/(1+(y/(1+x))^2) = x
    rw [ha, hb]
    field_simp
  · change (2*(y/(1+x)))/(1+(y/(1+x))^2) = y
    rw [ha]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_188619.main := by
  constructor
  · rintro ⟨x,y⟩
    constructor
    · intro h
      by_cases hx : x = -1
      · subst x
        have hy : y = 0 := by nlinarith
        subst y
        refine ⟨none, rfl, ?_⟩
        rintro (_ | t) ht
        · rfl
        · exact (finite_fst_ne t (congrArg Prod.fst ht)).elim
      · refine ⟨some (y/(1+x)), reconstructs x y h hx, ?_⟩
        rintro (_ | t) ht
        · exact (hx (congrArg Prod.fst ht).symm).elim
        · have hr := recovers t
          change (rationalStereographic (some t)).2 /
            (1+(rationalStereographic (some t)).1) = t at hr
          rw [ht] at hr
          exact congrArg some hr.symm
    · rintro ⟨t, ht, _⟩
      have hunit : (rationalStereographic t).1^2 + (rationalStereographic t).2^2 = 1 := by
        cases t with
        | none => norm_num [rationalStereographic]
        | some t =>
          have hd : 0 < 1+t^2 := by positivity
          simp only [rationalStereographic]
          field_simp
          ring
      simpa only [ht] using hunit
  · rintro (_ | t)
    · refine ⟨Complex.I_ne_zero, ?_⟩
      simp [gaussianRepresentative, rationalStereographic, complexPoint]
    · have hz : gaussianRepresentative (some t) ≠ 0 := by
        intro h
        have he := congrArg Complex.re h
        norm_num [gaussianRepresentative, Complex.mul_re] at he
      refine ⟨hz, (eq_div_iff (by simpa using hz)).mpr ?_⟩
      have hs : star (gaussianRepresentative (some t)) = 1 - (t : ℂ) * Complex.I := by
        simp [gaussianRepresentative, sub_eq_add_neg, mul_comm]
      rw [hs]
      apply Complex.ext <;>
        simp only [complexPoint, rationalStereographic, gaussianRepresentative,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.ratCast_re, Complex.ratCast_im, Complex.one_re,
          Complex.one_im, Complex.I_re, Complex.I_im] <;>
        push_cast <;> field_simp <;> ring