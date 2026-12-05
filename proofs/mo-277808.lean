import OMAStatements.S_mo_277808
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open SimpleGraph OMA.S_mo_277808

private theorem path_chordal (n : ℕ) : Chordal (pathGraph n) := by
  refine ⟨Equiv.refl _, ?_⟩
  intro i j k hij hik hjk h₁ h₂
  change (pathGraph n).Adj i j at h₁
  change (pathGraph n).Adj i k at h₂
  have h₁' := pathGraph_adj.mp h₁
  have h₂' := pathGraph_adj.mp h₂
  exact (hjk (Fin.ext (by omega))).elim

private theorem path_local_clique (n : ℕ) (v : Fin n) :
    ((pathGraph n).induce ((pathGraph n).neighborSet v)).cliqueNum ≤ 1 := by
  let G := pathGraph n
  obtain ⟨t, ht⟩ := (G.induce (G.neighborSet v)).exists_isNClique_cliqueNum
  by_contra! h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (ht.card_eq ▸ h)
  have h₁ := pathGraph_adj.mp (show (pathGraph n).Adj v a.val from a.property)
  have h₂ := pathGraph_adj.mp (show (pathGraph n).Adj v b.val from b.property)
  have h₃ := pathGraph_adj.mp (show (pathGraph n).Adj a.val b.val from ht.isClique ha hb hab)
  omega

private theorem path_good_count (n : ℕ) : goodCount (pathGraph (n + 2)) 1 ≤ 2 := by
  classical
  let G := pathGraph (n + 2)
  let ends : Finset (Fin (n + 2)) := {0, Fin.last (n + 1)}
  unfold goodCount
  refine (Finset.card_le_card (t := ends) ?_).trans ?_
  · intro v hv
    have hgood := (Finset.mem_filter.mp hv).2
    have hsmall := path_local_clique (n + 2) v
    by_contra h
    have h₀ : v ≠ 0 := fun e => h (by simp [ends, e])
    have hlast : v ≠ Fin.last (n + 1) := fun e => h (by simp [ends, e])
    have h₀' : v.val ≠ 0 := fun e => h₀ (Fin.ext e)
    have hlast' : v.val ≠ n + 1 := fun e => hlast (Fin.ext e)
    let a : Fin (n + 2) := ⟨v.val - 1, by omega⟩
    let b : Fin (n + 2) := ⟨v.val + 1, by omega⟩
    have ha : a ∈ G.neighborSet v := pathGraph_adj.mpr (Or.inr (by dsimp [a]; omega))
    have hb : b ∈ G.neighborSet v := pathGraph_adj.mpr (Or.inl rfl)
    have hab : a ≠ b := by
      intro he
      have hval := congrArg Fin.val he
      dsimp [a, b] at hval
      omega
    have hd : 1 < (G.neighborSet v).ncard :=
      (Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨a, b, ha, hb, hab⟩
    change (G.neighborSet v).ncard ≤ 1 * (G.induce (G.neighborSet v)).cliqueNum at hgood
    rw [one_mul] at hgood
    exact (not_lt_of_ge (hgood.trans hsmall)) hd
  · calc
      ends.card ≤ ({Fin.last (n + 1)} : Finset (Fin (n + 2))).card + 1 :=
        Finset.card_insert_le _ _
      _ = 2 := by simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277808.main) := by
  intro h
  obtain ⟨ε, hε, h⟩ := h 1
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hεn : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hn' : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n 2
  have hlarge : 2 < ε * ((n + 2 : ℕ) : ℝ) := by
    rw [mul_comm ε]
    exact hεn.trans_le (mul_le_mul_of_nonneg_right hn' hε.le)
  have hsmall : (goodCount (pathGraph (n + 2)) 1 : ℝ) ≤ 2 := by
    exact_mod_cast path_good_count n
  exact hlarge.not_ge ((h (n + 2) _ (path_chordal _)).trans hsmall)
