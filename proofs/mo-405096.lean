import OMAStatements.S_mo_405096
import Mathlib

namespace OMA.P_mo_405096

open OMA.S_mo_405096

private noncomputable def witness (x : R3) : R3 :=
  ![x 2, x 0 * Real.sin (x 2) - x 1 * Real.cos (x 2), 0]

private theorem smoothWitness : ContDiff ℝ ⊤ witness := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [witness] <;> fun_prop

private theorem d0 (i : Fin 3) (x : R3) :
    partialDeriv i (fun y => witness y 0) x = ![0, 0, 1] i := by
  fin_cases i <;> simp [partialDeriv, witness, Function.update]

private theorem d1 (i : Fin 3) (x : R3) :
    partialDeriv i (fun y => witness y 1) x =
      ![Real.sin (x 2), -Real.cos (x 2), x 0 * Real.cos (x 2) + x 1 * Real.sin (x 2)] i := by
  fin_cases i <;> simp [partialDeriv, witness, Function.update]

private theorem d2 (i : Fin 3) (x : R3) :
    partialDeriv i (fun y => witness y 2) x = 0 := by
  simp [witness, partialDeriv]

private theorem codiff01 (j : Fin 3) (x : R3) :
    codiff witness 0 1 j x = ![Real.cos (x 2), Real.sin (x 2), 0] j := by
  fin_cases j <;>
    simp only [codiff, Fin.sum_univ_three] <;>
    unfold partialDeriv <;>
    simp [wedgeEntry, d0, d1, Function.update]

private theorem codiffSwap (a b j : Fin 3) (x : R3) :
    codiff witness b a j x = -codiff witness a b j x := by
  have h (i : Fin 3) : wedgeEntry witness b a i j = fun x => -wedgeEntry witness a b i j x := by
    funext y
    simp only [wedgeEntry]
    ring
  simp only [codiff, h, partialDeriv, deriv.fun_neg, Finset.sum_neg_distrib]

private theorem codiffDiag (a j : Fin 3) (x : R3) : codiff witness a a j x = 0 := by
  have h (i : Fin 3) : wedgeEntry witness a a i j = fun _ => 0 := by
    funext y
    simp only [wedgeEntry]
    ring
  simp [codiff, h, partialDeriv]

private theorem codiffZero (a j : Fin 3) (x : R3) : codiff witness a 2 j x = 0 := by
  unfold codiff partialDeriv
  simp [wedgeEntry, d2]

theorem main : ∃ f : R3 → R3, ContDiff ℝ ⊤ f ∧
    (∀ (x : R3) (c a b : Fin 3),
      (∑ j : Fin 3, partialDeriv j (fun y => f y c) x * codiff f a b j x) = 0) ∧
    (∃ (x : R3) (a b j : Fin 3), codiff f a b j x ≠ 0) := by
  refine ⟨witness, smoothWitness, ?_, ⟨0, 0, 1, 0, by simp [codiff01]⟩⟩
  have h01 (x : R3) (c : Fin 3) :
      (∑ j : Fin 3, partialDeriv j (fun y => witness y c) x * codiff witness 0 1 j x) = 0 := by
    fin_cases c <;> simp [Fin.sum_univ_three, d0, d1, d2, codiff01] <;> ring
  intro x c a b
  fin_cases a <;> fin_cases b
  all_goals
    simp [codiffDiag, codiffZero, codiffSwap (0 : Fin 3) 2, codiffSwap (1 : Fin 3) 2,
      codiffSwap (0 : Fin 3) 1, mul_neg, Finset.sum_neg_distrib, h01]

end OMA.P_mo_405096

theorem OMA.solution : type_of% @OMA.S_mo_405096.main := OMA.P_mo_405096.main
