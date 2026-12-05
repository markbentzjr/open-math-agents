import OMAStatements.S_mo_211276
import Mathlib

-- l = 1: every additive permutation of Fin 3 is even (decide), so the closure lies in the kernel of sign,
-- which does not contain the transposition swap 0 1.
open Equiv OMA.S_mo_211276 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211276.main) := fun h => by
  have := (Subgroup.closure_le (MonoidHom.ker Perm.sign)).2 (fun p (⟨q, hq⟩ : IsAdditive 1 p) => (by decide +kernel : ∀ p q : Perm (Fin 3),
    (∀ i, label 1 i + label 1 (p i) = label 1 (q i)) → Perm.sign p = 1) p q hq) ((h 1).ge (Subgroup.mem_top (swap (0 : Fin 3) 1)))
  simp [MonoidHom.mem_ker] at this
