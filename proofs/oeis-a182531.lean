import OMAStatements.S_oeis_a182531
import Mathlib

-- Problem: A182531: Extremal graph numbers for a triangle with an edge off it.
-- Upstream: formal-conjectures statements/oeis-a182531.lean:0 (declaration OMA.S_oeis_a182531.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Proof. Lower bound: the triangle is contained in the paw, so ex(n, paw) is at least the Turan
-- number ex(n, K3) = n^2/4 (Mathlib); for n = 3 the complete graph has 3 edges and no paw.
-- Upper bound, by induction on n: a paw-free graph without a triangle has at most n^2/4 edges
-- (Turan). If it has a triangle, no vertex outside the triangle is adjacent to it. Deleting a
-- vertex v loses deg v edges and leaves at most ex(n-1, paw) edges: a triangle vertex has
-- degree 2 (used for n >= 5), and for n = 4 the fourth vertex has degree 0.

namespace Paw182531Proof
open SimpleGraph Finset OMA.S_oeis_a182531

lemma paw_isContained {V : Type} {G : SimpleGraph V} {a b c d : V} (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (had : G.Adj a d) (hdb : d ≠ b) (hdc : d ≠ c) :
    paw ⊑ G := by
  rw [isContained_iff_exists_le_comap]
  have := hab.ne; have := hac.ne; have := hbc.ne; have := had.ne
  refine ⟨⟨![a, b, c, d], fun i j h => ?_⟩,
    fun i j h => show G.Adj (![a, b, c, d] i) (![a, b, c, d] j) from ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [paw, eq_comm, G.adj_comm]

lemma nbr_mem {V : Type} [DecidableEq V] {G : SimpleGraph V} (hG : paw.Free G) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) {x y : V}
    (hx : x ∈ ({a, b, c} : Finset V)) (hxy : G.Adj x y) : y ∈ ({a, b, c} : Finset V) := by
  by_contra hy
  simp only [mem_insert, mem_singleton, not_or] at hy
  obtain ⟨hya, hyb, hyc⟩ := hy
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with hx | hx | hx
  · rw [hx] at hxy
    exact hG (paw_isContained hab hac hbc hxy hyb hyc)
  · rw [hx] at hxy
    exact hG (paw_isContained hab.symm hbc hac hxy hya hyc)
  · rw [hx] at hxy
    exact hG (paw_isContained hac.symm hbc.symm hab hxy hya hyb)

def g (n : ℕ) : ℕ := if n = 3 then 3 else n ^ 2 / 4

lemma mantel_bound (n : ℕ) :
    (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) + (n % 2).choose 2 = n ^ 2 / 4 := by
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have h1 : n % 2 = 0 := by omega
    rw [h1]
    simp
  · have h1 : n % 2 = 1 := by omega
    have h2 : n ^ 2 = 4 * (k * k + k) + 1 := by rw [hk]; ring
    rw [h1, h2]
    simp
    omega

lemma edge_bound (n : ℕ) (ih : ∀ m, m + 1 = n → extremalNumber m paw ≤ g m)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : paw.Free G) :
    #G.edgeFinset ≤ g n := by
  by_cases hcf : G.CliqueFree 3
  · have h := CliqueFree.card_edgeFinset_le (r := 2) hcf
    simp only [Fintype.card_fin] at h
    rw [mantel_bound] at h
    unfold g
    split_ifs with h3
    · have e : n ^ 2 / 4 ≤ 3 := by rw [h3]; decide
      exact le_trans h e
    · exact h
  · simp only [CliqueFree, not_forall, not_not] at hcf
    obtain ⟨T, hT⟩ := hcf
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hT
    have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := hT.card_eq
    have hn3 : 3 ≤ n := by
      have h := Finset.card_le_univ ({a, b, c} : Finset (Fin n))
      rw [hcard, Fintype.card_fin] at h
      exact h
    have hdel : ∀ v, #G.edgeFinset ≤ extremalNumber (n - 1) paw + G.degree v := by
      intro v
      have h1 := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hG v
      rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin] at h1
      omega
    have ih' := ih (n - 1) (by omega)
    have hdega : G.degree a ≤ 2 := by
      have hsub : G.neighborFinset a ⊆ {b, c} := by
        intro y hy
        rw [mem_neighborFinset] at hy
        have hmem := nbr_mem hG hab hac hbc (x := a) (by simp) hy
        simp only [mem_insert, mem_singleton] at hmem ⊢
        rcases hmem with h | h | h
        · rw [h] at hy
          exact absurd hy (G.irrefl)
        · exact Or.inl h
        · exact Or.inr h
      calc G.degree a = (G.neighborFinset a).card := (G.card_neighborFinset_eq_degree a).symm
        _ ≤ ({b, c} : Finset (Fin n)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | h5
    · simpa [g] using G.card_edgeFinset_le_card_choose_two
    · obtain ⟨d, -, hd⟩ := exists_mem_notMem_of_card_lt_card (s := {a, b, c}) (t := univ)
        (by simp [hcard])
      have hs : G.neighborFinset d ⊆ (insert d {a, b, c})ᶜ := fun y hy => by
        rw [mem_neighborFinset] at hy
        simpa [hy.ne'] using fun h => hd (nbr_mem hG hab hac hbc h hy.symm)
      have := card_le_card hs
      rw [card_compl, card_insert_of_notMem hd, hcard, card_neighborFinset_eq_degree] at this
      have := hdel d
      simp [g] at *
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have := hdel a
      simp [g] at ih' this ⊢
      rw [show (m + 5) ^ 2 = (m + 4) ^ 2 + 2 * m + 9 by ring]
      omega

theorem upper (n : ℕ) : extremalNumber n paw ≤ g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have := (extremalNumber_le_iff (V := Fin n) paw (g n)).mpr
      fun G _ hG => edge_bound n (fun m hm => ih m (by omega)) G hG
    rwa [Fintype.card_fin] at this

theorem lower (n : ℕ) : n ^ 2 / 4 ≤ extremalNumber n paw := by
  have hK3 : (⊤ : SimpleGraph (Fin 3)) ⊑ paw := by
    rw [isContained_iff_exists_le_comap]
    refine ⟨Fin.castSuccEmb, ?_⟩
    intro i j hij
    rw [SimpleGraph.comap_adj]
    have hne : i ≠ j := hij
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · intro h
      exact hne (Fin.castSuccEmb.injective h)
    · exact i.isLt
    · exact j.isLt
  have h := hK3.extremalNumber_le (n := n)
  have h2 : Fintype.card (Fin 3) - 1 = 2 := by simp
  rw [extremalNumber_top, card_edgeFinset_turanGraph, h2, mantel_bound] at h
  exact h

theorem lower3 : 3 ≤ extremalNumber 3 paw := by
  have hfree : paw.Free (⊤ : SimpleGraph (Fin 3)) := by
    rintro ⟨f⟩
    have h := Fintype.card_le_of_injective f f.injective
    simp at h
  have h := card_edgeFinset_le_extremalNumber hfree
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h
  have hc : Nat.choose 3 2 = 3 := by decide
  rw [hc] at h
  exact h

end Paw182531Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a182531.main := by
  intro n _
  refine le_antisymm (Paw182531Proof.upper n) ?_
  split_ifs with h3
  · exact h3 ▸ Paw182531Proof.lower3
  · exact Paw182531Proof.lower n
