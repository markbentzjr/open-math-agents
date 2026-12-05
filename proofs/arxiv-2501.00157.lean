import OMAStatements.S_arxiv_2501_00157
import Mathlib

/-!
# Disproof of Conjecture 1 of arXiv 2501.00157

Take three copies of the edge `{0, 1, 2}` over `F = ZMod 3`, with coefficients `1, 1, -1` on
every edge. The polynomial is `(x₀ + x₁ - x₂)^3 = x₀^3 + x₁^3 - x₂^3` by the Frobenius identity,
so every nonzero coefficient has an exponent `3` and `AT(p) = 4`. The edge density is
`3 / 3 = 1`, so the conjectured bound is `2 * 1 + 1 = 3`.

The counterexample and the outline of this argument follow the kernel-checked refutation
`D5/S3/Combinatorics/Hypergraphs/AlonTarsiRefutation` in the repository
the-omega-institute/trureturing (Copyright the Omega Institute contributors, Apache-2.0),
used under Apache-2.0 and rewritten for this statement.
-/

namespace OMA.P_arxiv_2501_00157

open MvPolynomial OMA.S_arxiv_2501_00157

abbrev F := ZMod 3

def edge : Fin 3 → Finset (Fin 3) := fun _ => Finset.univ

def coef : Fin 3 → Fin 3 → F := fun _ v => if v = 2 then -1 else 1

theorem poly_eq : hypergraphPoly edge coef = X 0 ^ 3 + X 1 ^ 3 - X 2 ^ 3 := by
  have h : hypergraphPoly edge coef = (X 0 + X 1 - X 2 : MvPolynomial (Fin 3) F) ^ 3 := by
    simp [hypergraphPoly, edge, coef, Fin.sum_univ_succ]
    ring
  rw [h, sub_pow_char, add_pow_char]

theorem density_eq : edgeDensity edge = 1 := by
  unfold edgeDensity
  apply le_antisymm
  · refine Finset.sup'_le _ _ ?_
    intro S hS
    have hne : S.Nonempty := (Finset.mem_filter.mp hS).2
    by_cases hU : S = Finset.univ
    · subst hU
      norm_num [edgesIn, edge]
    · have hn : ¬ Finset.univ ⊆ S := fun h => hU (Finset.eq_univ_of_forall fun x => h (by simp))
      have hpos : (0 : ℚ) < S.card := by exact_mod_cast hne.card_pos
      simp [edgesIn, edge, hn]
  · refine Finset.le_sup'_of_le _ (b := (Finset.univ : Finset (Fin 3))) (by simp) ?_
    norm_num [edgesIn, edge]

theorem coeff_small (d : Fin 3 →₀ ℕ) (hd : ∀ i, d i ≤ 2) :
    (hypergraphPoly edge coef).coeff d = 0 := by
  have h (i : Fin 3) : Finsupp.single i 3 ≠ d := by
    intro he
    have hi := hd i
    rw [← he, Finsupp.single_eq_same] at hi
    omega
  simp [poly_eq, coeff_X_pow, h]

end OMA.P_arxiv_2501_00157

open MvPolynomial OMA.P_arxiv_2501_00157 OMA.S_arxiv_2501_00157 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_00157.main) := by
  intro hmain
  have hsize : ∀ e, 2 ≤ (edge e).card := by intro e; simp [edge]
  have hnz : ∀ e, ∀ i ∈ edge e, coef e i ≠ 0 := by
    intro e i _
    fin_cases i <;> simp [coef]
  obtain ⟨d, hd, hb⟩ := hmain F 3 3 edge coef hsize hnz
  rw [density_eq] at hb
  norm_num at hb
  exact hd (coeff_small d fun i => by have := hb i; omega)
