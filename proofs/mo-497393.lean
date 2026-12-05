import OMAStatements.S_mo_497393
import Mathlib.RingTheory.Idempotents

/-!
Proof. Let `f : R → R/J`. Its kernel `J` is nilpotent since `R` is artinian, so idempotents lift
along `f` orthogonally to a given idempotent of `R`. If `ē = u + v` with `u, v` nonzero
orthogonal idempotents, then `u · f(1 - e) = 0 = f(1 - e) · u`, so `u` lifts to an idempotent
`x` with `x(1 - e) = 0 = (1 - e)x`, that is `xe = x = ex`. Then `e = x + (e - x)` is a sum of
orthogonal idempotents with `f x = u ≠ 0` and `f (e - x) = v ≠ 0`, contradicting primitivity of
`e`. Finally `ē ≠ 0`, since an idempotent in the nil ideal `J` is zero.
-/

namespace OMA.P_mo_497393

open OMA.S_mo_497393

theorem nil_ker {R : Type} [Ring R] [IsArtinianRing R] :
    ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (⊥ : Ideal R).jacobson), IsNilpotent x := by
  intro x hx
  rw [Ideal.mk_ker] at hx
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  refine ⟨n, ?_⟩
  have : x ^ n ∈ (⊥ : Ideal R).jacobson ^ n := Ideal.pow_mem_pow hx n
  rw [hn] at this
  simpa using this

theorem solve (R : Type) [Ring R] [IsArtinianRing R] (e : R) (he : IsPrimitiveIdempotent e) :
    IsPrimitiveIdempotent (Ideal.Quotient.mk (⊥ : Ideal R).jacobson e) := by
  obtain ⟨hidem, hne, hprim⟩ := he
  set f := Ideal.Quotient.mk (⊥ : Ideal R).jacobson with hf
  have hnil := nil_ker (R := R)
  refine ⟨hidem.map f, ?_, ?_⟩
  · intro h0
    apply hne
    have hk : e ∈ RingHom.ker f := h0
    obtain ⟨n, hn⟩ := hnil e hk
    rcases n with _ | n
    · simp at hn
      exact (hne (by simpa using congrArg (· * e) hn)).elim
    · rw [hidem.pow_succ_eq] at hn
      exact hn
  · intro u v hu hv huv hvu hsum
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hu0, hv0⟩ := hcon
    have hidem' : IsIdempotentElem (1 - e) := hidem.one_sub
    have h1 : u * f (1 - e) = 0 := by
      rw [map_sub, map_one, ← hsum, mul_sub, mul_one, mul_add, hu.eq, huv]; abel
    have h2 : f (1 - e) * u = 0 := by
      rw [map_sub, map_one, ← hsum, sub_mul, one_mul, add_mul, hu.eq, hvu]; abel
    have hur : u ∈ f.range := Ideal.Quotient.mk_surjective u
    obtain ⟨x, hx, hfx, hxe, hex⟩ :=
      exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent f hnil u hur hu (1 - e) hidem' h1 h2
    have hxe' : x * e = x := by
      rw [mul_sub, mul_one] at hxe; exact (sub_eq_zero.mp hxe).symm
    have hex' : e * x = x := by
      rw [sub_mul, one_mul] at hex; exact (sub_eq_zero.mp hex).symm
    have hy : IsIdempotentElem (e - x) := by
      unfold IsIdempotentElem
      rw [sub_mul, mul_sub, mul_sub, hidem.eq, hex', hxe', hx.eq]; abel
    have hxy : x * (e - x) = 0 := by rw [mul_sub, hxe', hx.eq, sub_self]
    have hyx : (e - x) * x = 0 := by rw [sub_mul, hex', hx.eq, sub_self]
    rcases hprim x (e - x) hx hy hxy hyx (by abel) with h | h
    · apply hu0; rw [← hfx, h, map_zero]
    · apply hv0
      have : f (e - x) = v := by
        rw [map_sub, hfx, ← hsum]; abel
      rw [← this, h, map_zero]

end OMA.P_mo_497393

theorem OMA.solution : type_of% @OMA.S_mo_497393.main := by
  intro R _ _ e he
  exact OMA.P_mo_497393.solve R e he
