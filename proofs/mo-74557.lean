import OMAStatements.S_mo_74557
import Mathlib

open OMA.S_mo_74557

namespace OMA.Aux74557

lemma p0 : (Finset.univ.filter (fun r : Fin 0 → Fin 0 → Bool => IsPoset 0 r)).card = 1 := by decide +kernel
lemma p1 : (Finset.univ.filter (fun r : Fin 1 → Fin 1 → Bool => IsPoset 1 r)).card = 1 := by decide +kernel
lemma p2 : (Finset.univ.filter (fun r : Fin 2 → Fin 2 → Bool => IsPoset 2 r)).card = 3 := by decide +kernel
lemma p3 : (Finset.univ.filter (fun r : Fin 3 → Fin 3 → Bool => IsPoset 3 r)).card = 19 := by decide +kernel
lemma t0 : (Finset.univ.filter (fun r : Fin 0 → Fin 0 → Bool => IsTrans 0 r)).card = 1 := by decide +kernel
lemma t1 : (Finset.univ.filter (fun r : Fin 1 → Fin 1 → Bool => IsTrans 1 r)).card = 2 := by decide +kernel
lemma t2 : (Finset.univ.filter (fun r : Fin 2 → Fin 2 → Bool => IsTrans 2 r)).card = 13 := by decide +kernel
lemma t3 : (Finset.univ.filter (fun r : Fin 3 → Fin 3 → Bool => IsTrans 3 r)).card = 171 := by decide +kernel

end OMA.Aux74557

theorem OMA.solution : type_of% @OMA.S_mo_74557.main := by
  constructor
  · intro n hn
    interval_cases n
    · exact OMA.Aux74557.p0
    · exact OMA.Aux74557.p1
    · exact OMA.Aux74557.p2
    · exact OMA.Aux74557.p3
  · intro n hn
    interval_cases n
    · exact OMA.Aux74557.t0
    · exact OMA.Aux74557.t1
    · exact OMA.Aux74557.t2
    · exact OMA.Aux74557.t3
