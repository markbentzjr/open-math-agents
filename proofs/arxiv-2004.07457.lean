import OMAStatements.S_arxiv_2004_07457
import Mathlib

-- Proposition 5 of arXiv:2004.07457. Give the j-th vertex of B the colours delta*j + i (i < delta) and
-- the vertex of A indexed by a tuple x : Fin k -> Fin delta the colours delta*j + x_j. Any list colouring
-- of B is such a tuple, and the matching vertex of A then clashes with one of its neighbours.

namespace OMA.Proof_arxiv_2004_07457

theorem main_proof : ∀ δ k : ℕ, 2 ≤ δ → 2 ≤ k →
    ∃ L : Fin (δ ^ k) ⊕ Fin k → Finset ℕ,
      (∀ a, (L (Sum.inl a)).card = k) ∧ (∀ b, (L (Sum.inr b)).card = δ) ∧
      ∀ c : Fin (δ ^ k) ⊕ Fin k → ℕ, (∀ v, c v ∈ L v) →
        ∃ u v, (completeBipartiteGraph (Fin (δ ^ k)) (Fin k)).Adj u v ∧ c u = c v := by
  intro δ k hδ hk
  classical
  have hδ0 : 0 < δ := by omega
  let e : (Fin k → Fin δ) ≃ Fin (δ ^ k) := finFunctionFinEquiv
  have hdiv : ∀ (j x : ℕ), x < δ → (δ * j + x) / δ = j := by
    intro j x hx
    rw [Nat.mul_add_div hδ0, Nat.div_eq_of_lt hx, add_zero]
  let L : Fin (δ ^ k) ⊕ Fin k → Finset ℕ := fun v => match v with
    | Sum.inl a => Finset.univ.image (fun j : Fin k => δ * j.val + (e.symm a j).val)
    | Sum.inr j => Finset.univ.image (fun i : Fin δ => δ * j.val + i.val)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro a
    show (Finset.univ.image (fun j : Fin k => δ * j.val + (e.symm a j).val)).card = k
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro j j' h
    have h1 := hdiv j.val _ (e.symm a j).isLt
    have h2 := hdiv j'.val _ (e.symm a j').isLt
    simp only at h
    rw [h] at h1
    exact Fin.ext (h1.symm.trans h2)
  · intro j
    show (Finset.univ.image (fun i : Fin δ => δ * j.val + i.val)).card = δ
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i i' h
    simp only at h
    exact Fin.ext (by omega)
  · intro c hc
    have hB : ∀ j : Fin k, ∃ i : Fin δ, δ * j.val + i.val = c (Sum.inr j) := by
      intro j
      have := hc (Sum.inr j)
      simpa [L] using this
    choose f hf using hB
    have hA := hc (Sum.inl (e f))
    simp only [L, Finset.mem_image, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hA
    obtain ⟨j, hj⟩ := hA
    refine ⟨Sum.inl (e f), Sum.inr j, by simp, ?_⟩
    rw [← hj, hf j]

end OMA.Proof_arxiv_2004_07457

open OMA.Proof_arxiv_2004_07457 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_07457.main := main_proof
