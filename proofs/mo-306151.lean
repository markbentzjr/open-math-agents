import OMAStatements.S_mo_306151
import Mathlib

namespace TwoResidues

abbrev R := ℤ × ℤ
def modFirst (p : ℕ) : R →+* ZMod p := (Int.castRingHom _).comp (RingHom.fst ℤ ℤ)
def second : R →+* ℤ := RingHom.snd ℤ ℤ

lemma comax (p : ℕ) : IsCoprime (RingHom.ker (modFirst p)) (RingHom.ker second) :=
  Ideal.isCoprime_iff_exists.mpr ⟨(0,1), by change ((0 : ℤ) : ZMod p) = 0; simp,
    (1,0), rfl, by decide⟩

lemma lifts (p : ℕ) [Fact p.Prime] : OMA.S_mo_306151.Lifts (RingHom.ker (modFirst p)) (RingHom.ker second) := by
  intro x hx
  rw [RingHom.mem_ker, map_sub, map_pow] at hx
  have hid : IsIdempotentElem (modFirst p x) := by
    change _ * _ = _
    rw [← pow_two]
    exact sub_eq_zero.mp hx
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hid with h | h
  · exact ⟨0, (RingHom.ker second).zero_mem, by simp [IsIdempotentElem], by simpa [RingHom.mem_ker] using h⟩
  · refine ⟨(1,0), rfl, rfl, ?_⟩
    rw [RingHom.mem_ker, map_sub, h]
    change 1 - ((1 : ℤ) : ZMod p) = 0
    simp

end TwoResidues

open OMA.S_mo_306151 TwoResidues in
theorem OMA.solution : type_of% @OMA.S_mo_306151.main := by
  constructor
  · intro R _ I K
    constructor
    · rintro ⟨h, hi, he, hk⟩
      refine ⟨Ideal.span {h}, Ideal.span {1-h}, (Ideal.span_singleton_le_iff_mem I).mpr hi,
        (Ideal.span_singleton_le_iff_mem K).mpr hk, ?_, ?_⟩
      · exact Ideal.isCoprime_iff_exists.mpr ⟨h, Ideal.mem_span_singleton_self _,
          1-h, Ideal.mem_span_singleton_self _, by ring⟩
      · rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot, mul_sub, mul_one, he.eq, sub_self]
    · rintro ⟨U, V, hU, hV, hUV, h0⟩
      obtain ⟨u, hu, v, hv, hs⟩ := hUV.exists
      have hz : u*v = 0 := Ideal.mem_bot.mp (h0 ▸ Ideal.mul_mem_mul hu hv)
      have hv' : 1-u = v := by linear_combination -hs
      exact ⟨u, hU hu, by
        change u*u = u
        rw [← hv', mul_sub, mul_one] at hz
        exact (sub_eq_zero.mp hz).symm, hv' ▸ hV hv⟩
  · let I := RingHom.ker (modFirst 2)
    let J := RingHom.ker second
    let K := RingHom.ker (modFirst 3)
    refine ⟨R, inferInstance, I, J, K, RingHom.ker_ne_top _, RingHom.ker_ne_top _,
      RingHom.ker_ne_top _, comax 2, ?_, (comax 3).symm, lifts 2, lifts 3, ?_⟩
    · refine Ideal.isCoprime_iff_exists.mpr ⟨((-2,1) : R), ?_, ((3,0) : R), ?_, by decide⟩
      · change ((-2 : ℤ) : ZMod 2) = 0
        decide
      · change ((3 : ℤ) : ZMod 3) = 0
        decide
    · rintro ⟨h, hi, he, hk⟩
      have hid : IsIdempotentElem h.1 := congrArg Prod.fst he.eq
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp hid with hh | hh
      · change (((1 - h.1 : ℤ) : ZMod 3)) = 0 at hk
        simp [hh] at hk
      · change (h.1 : ZMod 2) = 0 at hi
        simp [hh] at hi
