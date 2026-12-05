import OMAStatements.S_mo_164353
import Mathlib

/-!
MathOverflow 164353. If `p` approximates `f` within `ε`, then `p - ε` and `p + ε` are strict
bounds with gaps below `2 ε`; conversely the midpoint `(l + u) / 2` of a strict pair with gaps
below `2 ε` is within `ε` of `f`. For the second part, `f - l` and `u - f` are continuous and
positive on the compact interval, so they have positive minima, and half of the smaller minimum
is a shift that keeps both bounds strict.
-/

open OMA.S_mo_164353 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_164353.main := by
  intro f a b hab hf d
  constructor
  · intro ε hε
    constructor
    · rintro ⟨p, hp, hpx⟩
      refine ⟨p - C ε, p + C ε, by rw [natDegree_sub_C]; exact hp,
        by rw [natDegree_add_C]; exact hp, ?_, ?_⟩
      · intro x hx
        have h := abs_lt.mp (hpx x hx)
        simp only [eval_sub, eval_add, eval_C]
        constructor <;> linarith [h.1, h.2]
      · intro x hx
        have h := abs_lt.mp (hpx x hx)
        simp only [eval_sub, eval_add, eval_C]
        constructor <;> linarith [h.1, h.2]
    · rintro ⟨l, u, hl, hu, hs, hg⟩
      refine ⟨C (1 / 2 : ℝ) * (l + u), ?_, ?_⟩
      · exact (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le hl hu)
      · intro x hx
        have h1 := hs x hx
        have h2 := hg x hx
        simp only [eval_mul, eval_add, eval_C]
        rw [abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro l u hl hu hs
    have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
    have hc1 : ContinuousOn (fun x => f x - l.eval x) (Set.Icc a b) :=
      hf.sub l.continuous.continuousOn
    have hc2 : ContinuousOn (fun x => u.eval x - f x) (Set.Icc a b) :=
      u.continuous.continuousOn.sub hf
    obtain ⟨x1, hx1, hmin1⟩ := isCompact_Icc.exists_isMinOn hne hc1
    obtain ⟨x2, hx2, hmin2⟩ := isCompact_Icc.exists_isMinOn hne hc2
    have hm1 : 0 < f x1 - l.eval x1 := by linarith [(hs x1 hx1).1]
    have hm2 : 0 < u.eval x2 - f x2 := by linarith [(hs x2 hx2).2]
    have h3 := min_le_left (f x1 - l.eval x1) (u.eval x2 - f x2)
    have h4 := min_le_right (f x1 - l.eval x1) (u.eval x2 - f x2)
    have h5 : 0 < min (f x1 - l.eval x1) (u.eval x2 - f x2) := lt_min hm1 hm2
    refine ⟨min (f x1 - l.eval x1) (u.eval x2 - f x2) / 2, by linarith,
      by rw [natDegree_add_C]; exact hl, by rw [natDegree_sub_C]; exact hu, ?_⟩
    intro y hy
    have h1 : f x1 - l.eval x1 ≤ f y - l.eval y := isMinOn_iff.mp hmin1 y hy
    have h2 : u.eval x2 - f x2 ≤ u.eval y - f y := isMinOn_iff.mp hmin2 y hy
    simp only [eval_sub, eval_add, eval_C]
    constructor <;> linarith
