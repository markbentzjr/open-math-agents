import OMAStatements.S_mo_495303
import Mathlib

namespace OMA.P_mo_495303

open OMA.S_mo_495303

private def both {A : Type} [DecidableEq A] (z o x y : A) : A :=
  if x = o ∧ y = o then o else z

private def singleTerm {A : Type} [DecidableEq A] (z o : A)
    (a : Fin 3 → A) (v : A) : Term A :=
  .unary (fun u => if u = o then v else z)
    (.binary (both z o)
      (.binary (both z o)
        (.unary (fun u => if u = a 0 then o else z) (.var 0))
        (.unary (fun u => if u = a 1 then o else z) (.var 1)))
      (.unary (fun u => if u = a 2 then o else z) (.var 2)))

private theorem singleRun {A : Type} [DecidableEq A] {z o : A} (hzo : z ≠ o)
    (a x : Fin 3 → A) (v : A) :
    (singleTerm z o a v).run x = if x = a then v else z := by
  have heq : x = a ↔ x 0 = a 0 ∧ x 1 = a 1 ∧ x 2 = a 2 := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, h1, h2⟩
      funext i
      fin_cases i <;> assumption
  by_cases h0 : x 0 = a 0 <;> by_cases h1 : x 1 = a 1 <;> by_cases h2 : x 2 = a 2 <;>
    simp [singleTerm, Term.run, both, heq, hzo, h0, h1, h2]

private def combine {A : Type} [DecidableEq A] (z : A) (v w : A) : A :=
  if v = z then w else v

private def table {A : Type} [DecidableEq A] (z o : A) (f : (Fin 3 → A) → A) :
    List (Fin 3 → A) → Term A
  | [] => .unary (fun _ => z) (.var 0)
  | a :: tail => .binary (combine z) (singleTerm z o a (f a)) (table z o f tail)

private theorem tableRun {A : Type} [DecidableEq A] {z o : A} (hzo : z ≠ o)
    (f : (Fin 3 → A) → A) (x : Fin 3 → A) (l : List (Fin 3 → A)) :
    (table z o f l).run x = if x ∈ l then f x else z := by
  induction l with
  | nil => simp [table, Term.run]
  | cons a l ih =>
      simp only [table, Term.run, singleRun hzo, ih, List.mem_cons]
      by_cases h : x = a
      · subst a
        by_cases hz : f x = z <;> simp [combine, hz]
      · simp [combine, h]

theorem main : ∀ (A : Type) (f : (Fin 3 → A) → A),
    ∃ t : Term A, ∀ x, t.run x = f x := by
  intro A f
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨.var 0, fun _ => Subsingleton.elim _ _⟩
  · obtain ⟨z, o, hzo⟩ := exists_pair_ne A
    rcases finite_or_infinite A with hfin | hinf
    · let := Fintype.ofFinite A
      let l : List (Fin 3 → A) := Finset.univ.toList
      refine ⟨table z o f l, fun x => ?_⟩
      simp [tableRun hzo, l]
    · have hcard : Cardinal.mk (A × A) = Cardinal.mk A := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk A)]
      obtain ⟨e⟩ := Cardinal.eq.mp hcard
      refine ⟨.binary (fun v c => f ![(e.symm v).1, (e.symm v).2, c])
        (.binary (fun a b => e (a, b)) (.var 0) (.var 1)) (.var 2), fun x => ?_⟩
      simp only [Term.run, Equiv.symm_apply_apply]
      congr 1
      funext i
      fin_cases i <;> rfl

end OMA.P_mo_495303

theorem OMA.solution : type_of% @OMA.S_mo_495303.main := OMA.P_mo_495303.main
