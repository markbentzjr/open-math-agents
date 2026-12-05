import OMAStatements.S_mo_244114
import Mathlib

open Polynomial OMA.S_mo_244114

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244114.main) := by
  intro h
  let s : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1
  let p : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1
  let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {s, p}
  have hr : I.IsRadical := h ℂ 2 le_rfl I fun i a => by
    let c : ℂ := a (if i = 0 then 1 else 0)
    have hm : I.map (specialize i a) = Ideal.span ({X + C c, C c * X} : Set ℂ[X]) := by
      rw [show I = Ideal.span {s, p} from rfl, Ideal.map_span, Set.image_pair]
      fin_cases i <;> simp [s, p, specialize, c, mul_comm X, add_comm _ X]
    rw [hm]
    by_cases hc : c = 0
    · simpa [hc, Ideal.span_insert_zero, Set.pair_comm] using (Ideal.isPrime_span_singleton_of_prime (prime_X (R := ℂ))).isRadical
    · rw [Ideal.eq_top_of_isUnit_mem _ (show C (c ^ 2) ∈ Ideal.span ({X + C c, C c * X} : Set ℂ[X]) by
          rw [map_pow, show C c ^ 2 = C c * (X + C c) - C c * X by ring]
          exact Submodule.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) (Ideal.subset_span (by simp)))
        (isUnit_C.mpr (IsUnit.mk0 _ (pow_ne_zero 2 hc)))]
      exact fun _ _ => Submodule.mem_top
  have hx0 : MvPolynomial.X 0 ∈ I := hr ⟨2, by
    rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 = MvPolynomial.X 0 * s - p by simp [s, p]; ring]
    exact I.sub_mem (I.mul_mem_left _ (Ideal.subset_span (by simp))) (Ideal.subset_span (by simp))⟩
  let φ : MvPolynomial (Fin 2) ℂ →+* ℂ[X] := MvPolynomial.eval₂Hom C ![X, -X]
  have hm := Ideal.mem_map_of_mem φ hx0
  rw [show I.map φ = Ideal.span ({-X ^ 2} : Set ℂ[X]) by
    rw [show I = Ideal.span {s, p} from rfl, Ideal.map_span, Set.image_pair]
    simp [s, p, φ, sq]] at hm
  have hd : -X ^ 2 ∣ (X : ℂ[X]) := Ideal.mem_span_singleton.mp (by simpa [φ] using hm)
  have hdeg := natDegree_le_of_dvd hd (X_ne_zero (R := ℂ))
  simp at hdeg
