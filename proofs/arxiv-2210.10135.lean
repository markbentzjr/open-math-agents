import OMAStatements.S_arxiv_2210_10135

/-!
Disproof of Conjecture 4.1 of arXiv:2210.10135, part (i), for t = n = 3, m = 10.

The coloring `col` of the ordered complete graph on `Fin 10` below has, for a < b, color
`col a b` given by the base-3 digit of index 10a+b of the number `tbl`. In rows a = 0..9 and
columns b > a the colors are

  0: 001101122   1: 01000122   2: 1100122   3: 111122   4: 11122
  5: 2222        6: 222        7: 22        8: 2

(row a lists the colors of the edges (a, a+1), ..., (a, 9)). A finite kernel check shows that
any three pairwise disjoint edges of one color contain a nested pair, so there is no
monochromatic non-nested matching with 3 edges. The existence of such a coloring at the
Cockayne-Lorimer threshold is due to P. M. M. de Castro (Hexagon preprint 2610.00329); the
coloring used here was found independently by a SAT search.
-/

namespace OMA.P_arxiv_2210_10135

open OMA.S_arxiv_2210_10135

/-- The coloring table, as base-3 digits indexed by 10a+b. -/
def tbl : ℕ := 5818773766761775612858636541691847736582832

/-- The counterexample coloring of the ordered complete graph on `Fin 10`. -/
def col (a b : Fin 10) : Fin 3 :=
  ⟨tbl / 3 ^ (10 * a.val + b.val) % 3, Nat.mod_lt _ (by norm_num)⟩

set_option synthInstance.maxSize 4096 in
/-- Any three pairwise disjoint edges of one color contain a nested pair. -/
theorem key : ∀ a1 b1 : Fin 10, a1 < b1 → ∀ a2 b2 : Fin 10, a2 < b2 → col a2 b2 = col a1 b1 →
    a1 ≠ a2 → a1 ≠ b2 → b1 ≠ a2 → b1 ≠ b2 →
    ¬ (a1 < a2 ∧ b2 < b1) → ¬ (a2 < a1 ∧ b1 < b2) →
    ∀ a3 b3 : Fin 10, a3 < b3 → col a3 b3 = col a1 b1 →
    a1 ≠ a3 → a1 ≠ b3 → b1 ≠ a3 → b1 ≠ b3 →
    a2 ≠ a3 → a2 ≠ b3 → b2 ≠ a3 → b2 ≠ b3 →
    ¬ (a1 < a3 ∧ b3 < b1) → ¬ (a3 < a1 ∧ b1 < b3) →
    ¬ (a2 < a3 ∧ b3 < b2) → ¬ (a3 < a2 ∧ b2 < b3) → False := by
  decide +kernel

theorem main_proof : ¬ Conjecture41 := by
  intro h
  obtain ⟨e, i, hm, hc, hn⟩ := (h 3 3 (by norm_num) (by norm_num) col).1
  have h01 := hm.2 0 1 (by decide)
  have h02 := hm.2 0 2 (by decide)
  have h12 := hm.2 1 2 (by decide)
  have hc0 : col (e 0).1 (e 0).2 = i := hc 0
  have hc1 : col (e 1).1 (e 1).2 = i := hc 1
  have hc2 : col (e 2).1 (e 2).2 = i := hc 2
  exact key (e 0).1 (e 0).2 (hm.1 0) (e 1).1 (e 1).2 (hm.1 1) (hc1.trans hc0.symm)
    h01.1 h01.2.1 h01.2.2.1 h01.2.2.2 (hn 0 1) (hn 1 0)
    (e 2).1 (e 2).2 (hm.1 2) (hc2.trans hc0.symm)
    h02.1 h02.2.1 h02.2.2.1 h02.2.2.2 h12.1 h12.2.1 h12.2.2.1 h12.2.2.2
    (hn 0 2) (hn 2 0) (hn 1 2) (hn 2 1)

end OMA.P_arxiv_2210_10135

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10135.main :=
  OMA.P_arxiv_2210_10135.main_proof
