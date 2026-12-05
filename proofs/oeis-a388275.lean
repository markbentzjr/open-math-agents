import OMAStatements.S_oeis_a388275

/-!
The square of 29 · 37 · 67 is powerful. Its divisor sum has factorization
3² · 7³ · 13 · 31 · 67², so both numbers have largest prime 67 with exponent 2.
-/
namespace OMA.A388275
open S_oeis_a388275 ArithmeticFunction

theorem sigma_value : sigma 1 5168315881 = 5584589829 := by
  rw [show (5168315881 : ℕ) = 29^2 * (37^2 * 67^2) by norm_num]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (29^2) (37^2*67^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (37^2) (67^2)),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 37),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67)]
  decide

theorem counterexample : InSeq 5168315881 ∧ Powerful 5168315881 := by
  constructor
  · refine ⟨by decide, ?_⟩
    rw [sigma_value]
    decide +kernel
  · refine ⟨by decide, ?_⟩
    intro p hp h
    have hf : p ∈ (5168315881:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h,by decide⟩
    have eq : (5168315881:ℕ).primeFactors = {29,37,67} := by decide +kernel
    rw [eq] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> decide

end OMA.A388275

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a388275.main) := by
  intro h
  have eq := h 5168315881 OMA.A388275.counterexample.1 OMA.A388275.counterexample.2
  omega
