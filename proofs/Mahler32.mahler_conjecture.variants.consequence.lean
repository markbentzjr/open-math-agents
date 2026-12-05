import FormalConjectures.Wikipedia.Mahler32

open Filter

theorem OMA.solution : type_of% @Mahler32.mahler_conjecture.variants.consequence := by
  intro h x hx
  let f (y : ℝ) (n : ℕ) := Int.fract (y * (3 / 2 : ℝ) ^ n)
  have b (y : ℝ) : IsBoundedUnder (· ≤ ·) atTop (f y) ∧ IsBoundedUnder (· ≥ ·) atTop (f y) :=
    ⟨isBoundedUnder_of ⟨1, fun n => (Int.fract_lt_one _).le⟩, isBoundedUnder_of ⟨0, fun n => Int.fract_nonneg _⟩⟩
  refine h.not_ge (le_trans (b := limsup (f x) atTop - liminf (f x) atTop) (csInf_le ⟨0, ?_⟩ ⟨x, hx.1, rfl⟩) ?_)
  · rintro _ ⟨y, -, rfl⟩
    exact sub_nonneg.2 (liminf_le_limsup (b y).1 (b y).2)
  · simpa using sub_le_sub (limsup_le_of_le (b x).2.isCoboundedUnder_le ((eventually_ge_atTop 1).mono fun n hn => (hx.2 n hn).le)) (le_liminf_of_le (b x).1.isCoboundedUnder_ge (Eventually.of_forall fun n => Int.fract_nonneg _))
