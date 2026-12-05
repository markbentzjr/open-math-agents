import OMAStatements.S_mo_101522

namespace OMA
open Finset S_mo_101522

noncomputable def Z1 (i j : Fin 3) : ℝ := if i = j then 3 else 2
noncomputable def Z2 (i j : Fin 3) : ℝ := if i = j then 2 else 1
def Z3 (i j : Fin 3) : Bool := decide (i ≠ j)

lemma Z4 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

lemma Z5 : (2 : Fin 3) ≠ 0 ∧ (0 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 := by decide


lemma Z9 : Feasible Z2 (fun _ => 2) Z3 := by
  intro j
  rcases Z4 j with rfl | rfl | rfl <;>
    norm_num [Z5, Fin.sum_univ_three, Z2, Z3, bitValue]

lemma Z10 : assignmentValue Z1 Z3 = 12 := by
  norm_num [Z5, assignmentValue, rowValue, Fin.sum_univ_three, Z1, Z3,
    bitValue]

lemma Z11 (j : Fin 3) (y : Fin 3 → Bool)
    (h : ∑ i, Z2 i j * bitValue (y i) ≤ 2) :
    (∑ i, Z1 i j * bitValue (y i) ≤ 4) ∧
      (y j = true → ∑ i, Z1 i j * bitValue (y i) ≤ 3) := by
  rcases Z4 j with rfl | rfl | rfl <;> cases h₀ : y 0 <;>
    cases h₁ : y 1 <;> cases h₂ : y 2 <;>
    norm_num [Z5, Fin.sum_univ_three, Z2, bitValue, h₀, h₁, h₂] at h <;>
    norm_num [Z5, Fin.sum_univ_three, Z1, bitValue, h₀, h₁, h₂]

lemma Z12 (i : Fin 3) (y : Fin 3 → Bool)
    (h : rowValue Z1 i (fun _ => true) ≤ rowValue Z1 i y) : y i = true := by
  rcases Z4 i with rfl | rfl | rfl <;> cases h₀ : y 0 <;>
    cases h₁ : y 1 <;> cases h₂ : y 2 <;>
    norm_num [Z5, rowValue, Fin.sum_univ_three, Z1, bitValue, h₀, h₁, h₂] at *

end OMA

open Finset OMA OMA.S_mo_101522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101522.main) := by
  intro h
  obtain ⟨π, X, hG, hR⟩ := h 3 3 Z1 Z2 (fun _ => 2) ⟨Z3, Z9⟩
  have w1 : WithinRemaining Z2 (fun _ => 2) π X 0 (fun _ => true) := by
    have w2 : ∀ i : Fin 3, ¬ i < 0 := fun i => by omega
    intro j
    simp only [w2, filter_false, sum_empty, zero_add, bitValue, mul_one, Z2]
    split <;> norm_num
  have w3 : X (π 0) (π 0) = true := Z12 _ _ ((hR 0).2 _ w1)
  have hge : 12 ≤ assignmentValue Z1 X := Z10 ▸ hG.2 Z3 Z9
  have w4 (j : Fin 3) :=
    Z11 j (fun i => X i j) (hG.1 j)
  have hlt : (∑ j : Fin 3, ∑ i : Fin 3, Z1 i j * bitValue (X i j)) < ∑ _ : Fin 3, (4 : ℝ) :=
    sum_lt_sum (fun j _ => (w4 j).1)
      ⟨π 0, mem_univ _, lt_of_le_of_lt ((w4 (π 0)).2 w3) (by norm_num)⟩
  rw [sum_comm, show (∑ _ : Fin 3, (4 : ℝ)) = 12 by norm_num] at hlt
  exact not_lt_of_ge hge hlt

