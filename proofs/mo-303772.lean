import OMAStatements.S_mo_303772
import Mathlib

namespace OMA.P303772

open OMA.S_mo_303772

theorem main : (∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∃ m : ℕ, 0 < m ∧
        (∀ p ∈ S, ∀ (i : Fin 2),
          (MvPolynomial.X i * (1 - MvPolynomial.C (m : ZMod p) * MvPolynomial.X 0) :
            MvPolynomial (Fin 2) (ZMod p)) = MvPolynomial.X i) ∧
        (∀ y : ℚ, let x := (m : ℚ)⁻¹
          x * (1 - (m : ℚ) * x) = 0 ∧ y * (1 - (m : ℚ) * x) = 0)) ∧
    (∀ t : ℚ, let x : ℚ := 0; let y := t; let z : ℚ := 0
      5/2*x*z^4 - 6*y*z^4 + 27/4*y^2*z^2 + 9/4*z^4 = 0 ∧
      243/32*x*y*z^2 + 405/32*x^2*y - 243/64*x^2 = 0 ∧
      27/8*y^4*z^4 - 135/8*x*y*z^6 + 9*y^2*z^6 + 9/4*z^8 - 9/4*x^2*y^5 = 0) := by
  constructor
  · intro S hS
    let m := ∏ p ∈ S, p
    have hm : 0 < m := Finset.prod_pos fun p hp => (hS p hp).pos
    refine ⟨m, hm, ?_, ?_⟩
    · intro p hp i
      have hd : p ∣ m := Finset.dvd_prod_of_mem id hp
      have hc : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).2 hd
      simp [hc]
    · intro y
      have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      simp [hq]
  · intro t
    simp

end OMA.P303772

theorem OMA.solution : type_of% @OMA.S_mo_303772.main := OMA.P303772.main
