import OMAStatements.S_mo_275035
import Mathlib

namespace OMA.Proof_mo_275035

open OMA.S_mo_275035

private lemma lhs_eq (i j k l p q : Fin 2) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c * pauli a i j * pauli b k l * pauli c p q =
    pauli 0 i j * pauli 1 k l * pauli 2 p q +
    pauli 1 i j * pauli 2 k l * pauli 0 p q +
    pauli 2 i j * pauli 0 k l * pauli 1 p q -
    pauli 0 i j * pauli 2 k l * pauli 1 p q -
    pauli 2 i j * pauli 1 k l * pauli 0 p q -
    pauli 1 i j * pauli 0 k l * pauli 2 p q := by
  simp only [Fin.sum_univ_three, leviCivita]
  simp
  ring

private lemma main_proof : ∀ i j k l p q : Fin 2,
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c * pauli a i j * pauli b k l * pauli c p q =
    2 * Complex.I * (kronecker j k * kronecker l p * kronecker q i -
      kronecker i l * kronecker k q * kronecker p j) := by
  intro i j k l p q
  rw [lhs_eq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases p <;> fin_cases q <;>
    simp [pauli, kronecker] <;> ring

end OMA.Proof_mo_275035

theorem OMA.solution : type_of% @OMA.S_mo_275035.main :=
  OMA.Proof_mo_275035.main_proof
