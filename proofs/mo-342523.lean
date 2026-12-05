import OMAStatements.S_mo_342523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342523.main := by
  intro H
  have key := H (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) Unit (MonoidHom.id _)
    (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) 1 1
    (fun g h => by simp [mul_comm])
    (fun h h' => by simp [mul_comm])
    (fun h j => by simp)
    (fun j j' => Subsingleton.elim _ _)
    (fun x hx _ => by simpa using hx)
    (Multiplicative.ofAdd 1)
  obtain ⟨j, hj⟩ := key
  have : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by simpa using hj
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)
