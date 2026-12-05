import OMAStatements.S_mo_365873
import Mathlib

/-!
# Proof of MathOverflow 365873

We exhibit an explicit `(2, 3)`-nice digraph on `Fin 8` obtained by switching
the edges `(0, 1), (2, 5)` of the binary de Bruijn digraph `B(2, 3)` (in
binary vertex order `0..7`) to `(0, 5), (2, 1)`. Direct verification shows
`A ^ 3 = J_8`, while vertex `0` has a unique out-neighborhood `{0, 5}`,
whereas every vertex in `B(2, 3)` shares its out-neighborhood with another
vertex (`x` and `x` with bit `0` flipped), so the digraph is not isomorphic
to `B(2, 3)`.
-/

namespace OMA.Mo365873Proof

open OMA.S_mo_365873

private def adjBool (u v : Fin 8) : Bool :=
  if u == 0 then v == 0 || v == 5
  else if u == 2 then v == 1 || v == 4
  else v.val == (2 * u.val) % 8 || v.val == (2 * u.val + 1) % 8

private def witnessG : Digraph (Fin 8) where
  Adj u v := adjBool u v = true

private instance : DecidableRel witnessG.Adj :=
  fun u v => inferInstanceAs (Decidable (adjBool u v = true))

private lemma check_pow3 :
    ∀ u v : Fin 8,
      (∑ k : Fin 8,
        (∑ l : Fin 8,
          (if adjBool u l = true then 1 else 0) * (if adjBool l k = true then 1 else 0)) *
          (if adjBool k v = true then 1 else 0)) = 1 := by
  decide

private lemma adjMat_pow_three :
    adjMat witnessG ^ 3 = Matrix.of (fun _ _ => 1) := by
  ext u v
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, Matrix.mul_apply]
  simp only [Matrix.mul_apply, adjMat, Matrix.of_apply, witnessG]
  exact check_pow3 u v

private lemma not_iso_deBruijn :
    ¬ ∃ e : Fin 8 ≃ (Fin 3 → Fin 2),
      ∀ u v, witnessG.Adj u v ↔ (deBruijn 2 3).Adj (e u) (e v) := by
  rintro ⟨e, he⟩
  let x : Fin 3 → Fin 2 := e 0
  let y : Fin 3 → Fin 2 := fun i => if i = 0 then x 0 + 1 else x i
  have hyx : y ≠ x := by
    intro h
    have h0 := congrFun h 0
    simp only [y, ↓reduceIte] at h0
    have h1 : (1 : Fin 2) = 0 := add_left_cancel (by simpa using h0 : x 0 + 1 = x 0 + 0)
    exact absurd h1 (by decide)
  have hadj : ∀ z : Fin 3 → Fin 2, (deBruijn 2 3).Adj x z ↔ (deBruijn 2 3).Adj y z := by
    intro z
    simp only [deBruijn, y]
    refine forall₂_congr fun i hi => ?_
    have hne : (⟨i + 1, hi⟩ : Fin 3) ≠ 0 := by
      simp [Fin.ext_iff]
    simp [hne]
  set v : Fin 8 := e.symm y
  have hv0 : v ≠ 0 := by
    intro hv
    apply hyx
    calc
      y = e (e.symm y) := (e.apply_symm_apply y).symm
      _ = e v := rfl
      _ = e 0 := by rw [hv]
  have hG0v : ∀ w : Fin 8, witnessG.Adj 0 w ↔ witnessG.Adj v w := by
    intro w
    rw [he 0 w, he v w, show e v = y from e.apply_symm_apply y]
    exact hadj (e w)
  have hno : ¬ ∃ v : Fin 8, v ≠ 0 ∧ ∀ w : Fin 8, witnessG.Adj 0 w ↔ witnessG.Adj v w := by
    decide
  exact hno ⟨v, hv0, hG0v⟩

private lemma witness_main :
    ∃ (k : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V)
      (_ : DecidableRel G.Adj),
      1 ≤ k ∧ IsNice 2 k G ∧
        ¬ ∃ e : V ≃ (Fin k → Fin 2), ∀ u v, G.Adj u v ↔ (deBruijn 2 k).Adj (e u) (e v) :=
  ⟨3, Fin 8, inferInstance, inferInstance, witnessG, inferInstance,
    by decide, ⟨adjMat_pow_three, by decide⟩, not_iso_deBruijn⟩

end OMA.Mo365873Proof

theorem OMA.solution : type_of% @OMA.S_mo_365873.main :=
  OMA.Mo365873Proof.witness_main
