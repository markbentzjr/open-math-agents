import OMAStatements.S_oeis_a101363

-- Problem: A101363 disproof: the center of the 30-gon lies on 15 diameters, more than 7
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a101363.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A101363

open OMA.S_oeis_a101363

def endpoints (i : Fin 8) : Fin 30 × Fin 30 :=
  (⟨i.val, by omega⟩, ⟨i.val + 15, by omega⟩)

theorem opposite_vertex (i : Fin 8) :
    vertex 30 (endpoints i).2 = -vertex 30 (endpoints i).1 := by
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i.val + 15 : ℕ) : ℂ) / 30) =
    -Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i.val : ℂ) / 30)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((i.val + 15 : ℕ) : ℂ) / 30 =
      2 * (Real.pi : ℂ) * Complex.I * (i.val : ℂ) / 30 + Real.pi * Complex.I by
        push_cast
        ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

theorem through_center (i : Fin 8) :
    OnOpenDiagonal 30 0 (endpoints i).1 (endpoints i).2 := by
  constructor
  · change i.val < i.val + 15 ∧ i.val + 15 - i.val ≠ 1 ∧ i.val + 30 - (i.val + 15) ≠ 1
    omega
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [opposite_vertex]
    push_cast
    ring

theorem center_lower_bound : 8 ≤ diagMult 30 0 := by
  classical
  let e : Fin 8 ↪ Fin 30 × Fin 30 :=
    ⟨endpoints, by
      intro i j h
      exact Fin.ext (congrArg (fun p : Fin 30 × Fin 30 => p.1.val) h)⟩
  let t := Finset.univ.map e
  have hs : (↑t : Set (Fin 30 × Fin 30)) ⊆
      {p | OnOpenDiagonal 30 0 p.1 p.2} := by
    intro p hp
    change p ∈ Finset.univ.map e at hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    exact through_center i
  have hc := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hc
  simpa [t, diagMult] using hc

end A101363

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101363.main) := by
  intro h
  have upper : OMA.S_oeis_a101363.diagMult 30 0 ≤ 7 := (h 1 (by decide)).1 0
  exact (by decide : ¬ (8 ≤ 7)) (A101363.center_lower_bound.trans upper)
