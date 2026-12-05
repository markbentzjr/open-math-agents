import OMAStatements.S_mo_449959
import Mathlib

/-!
MathOverflow 449959: the guessed converse is false. Take `f = x^2 + x y + y^2` over `ℚ` and
`a = (1,1)`, the exponent of `x y`. It is in the support and maximal for the componentwise order
(the other exponents `(2,0)` and `(0,2)` are not `≥ (1,1)`). If `m` were a monomial order with
leading exponent `a`, then `(2,0) ≼ (1,1)` and `(0,2) ≼ (1,1)`, while
`(2,0) + (0,2) = (1,1) + (1,1)`; in an ordered cancellative monoid this forces
`(2,0) = (1,1)` under `toSyn`, contradicting injectivity.
-/

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449959.main) := by
  intro h
  set a : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 with ha_def
  set b : Fin 2 →₀ ℕ := Finsupp.single 0 2 with hb_def
  set c : Fin 2 →₀ ℕ := Finsupp.single 1 2 with hc_def
  have hba : b ≠ a := by
    intro e
    have := congrArg (fun g : Fin 2 →₀ ℕ => g 1) e
    simp [ha_def, hb_def] at this
  have hca : c ≠ a := by
    intro e
    have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) e
    simp [ha_def, hc_def] at this
  have hbc : b ≠ c := by
    intro e
    have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) e
    simp [hb_def, hc_def] at this
  set f : MvPolynomial (Fin 2) ℚ := monomial b 1 + monomial a 1 + monomial c 1 with hf_def
  have hcoeff : ∀ x, coeff x f = (if b = x then 1 else 0) + (if a = x then 1 else 0) +
      (if c = x then 1 else 0) := by
    intro x
    simp only [hf_def, coeff_add, coeff_monomial]
  have hmem : ∀ x, x ∈ f.support ↔ (x = b ∨ x = a ∨ x = c) := by
    intro x
    rw [mem_support_iff, hcoeff]
    by_cases h1 : b = x
    · subst h1
      simp [hba, hca, hbc, Ne.symm hba, Ne.symm hca, Ne.symm hbc]
    · by_cases h2 : a = x
      · subst h2
        simp [hba, hca, hbc, Ne.symm hba, Ne.symm hca, Ne.symm hbc]
      · by_cases h3 : c = x
        · subst h3
          simp [hba, hca, hbc, Ne.symm hba, Ne.symm hca, Ne.symm hbc]
        · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have ha : a ∈ f.support := (hmem a).mpr (Or.inr (Or.inl rfl))
  have hb : b ∈ f.support := (hmem b).mpr (Or.inl rfl)
  have hc : c ∈ f.support := (hmem c).mpr (Or.inr (Or.inr rfl))
  have hmax : ∀ x ∈ f.support, a ≤ x → x = a := by
    intro x hx hax
    rcases (hmem x).mp hx with rfl | rfl | rfl
    · have := hax 1
      simp [ha_def, hb_def] at this
    · rfl
    · have := hax 0
      simp [ha_def, hc_def] at this
  obtain ⟨m, hm⟩ := h ℚ 2 f a ha hmax
  have h1 : m.toSyn b ≤ m.toSyn a := by
    have := MonomialOrder.le_degree (m := m) hb
    rwa [hm] at this
  have h2 : m.toSyn c ≤ m.toSyn a := by
    have := MonomialOrder.le_degree (m := m) hc
    rwa [hm] at this
  have hsum : b + c = a + a := by
    ext i
    fin_cases i <;> simp [ha_def, hb_def, hc_def]
  have hsyn : m.toSyn b + m.toSyn c = m.toSyn a + m.toSyn a := by
    rw [← map_add, ← map_add, hsum]
  rcases lt_or_eq_of_le h1 with hlt | heq
  · have := add_lt_add_of_lt_of_le hlt h2
    rw [hsyn] at this
    exact lt_irrefl _ this
  · exact hba (m.toSyn.injective heq)
