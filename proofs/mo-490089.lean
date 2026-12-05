import OMAStatements.S_mo_490089
import Mathlib

/-!
Every transposition `swap a b` is an automorphism of some binary partition tree: relabel so
that `a` and `b` get labels differing only in the last bit. Then the swap preserves every
`d`-bit prefix for `d < n`, and for `d = n` the condition only concerns equal points. Since
transpositions generate the symmetric group, so do the tree automorphisms.
-/

open OMA.S_mo_490089

namespace Mo490089Proof

lemma swap_mem (n : ℕ) (a b : Fin (2 ^ n)) (hab : a ≠ b) :
    ∃ e : Fin (2 ^ n) ≃ (Fin n → Bool), IsTreeAut e (Equiv.swap a b) := by
  have hcard : Fintype.card (Fin (2 ^ n)) = Fintype.card (Fin n → Bool) := by simp
  let f : Fin (2 ^ n) ≃ (Fin n → Bool) := Fintype.equivOfCardEq hcard
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (Fin.ext (by have := a.isLt; have := b.isLt; simp at *)) hab
    · exact h
  let last : Fin n := ⟨n - 1, by omega⟩
  let s : Fin n → Bool := Function.update (f a) last (!(f a last))
  have hsa : s ≠ f a := by
    intro h
    have := congrFun h last
    simp [s] at this
  have hfab : f a ≠ f b := fun h => hab (f.injective h)
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := f.trans (Equiv.swap (f b) s)
  have hea : e a = f a := by
    simp only [e, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hfab (Ne.symm hsa)]
  have heb : e b = s := by
    simp only [e, Equiv.trans_apply, Equiv.swap_apply_left]
  have key : ∀ z : Fin (2 ^ n), ∀ i : Fin n, i ≠ last → e (Equiv.swap a b z) i = e z i := by
    intro z i hi
    by_cases hza : z = a
    · rw [hza, Equiv.swap_apply_left, hea, heb]
      simp [s, Function.update_of_ne hi]
    · by_cases hzb : z = b
      · rw [hzb, Equiv.swap_apply_right, hea, heb]
        simp [s, Function.update_of_ne hi]
      · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
  refine ⟨e, ?_⟩
  intro d x y hxy i hi
  by_cases hil : i = last
  · have hall : e x = e y := by
      funext j
      apply hxy j
      have : i.val = n - 1 := by rw [hil]
      have := j.isLt
      omega
    have : x = y := e.injective hall
    rw [this]
  · rw [key x i hil, key y i hil]
    exact hxy i hi

theorem solution_main : ∀ n : ℕ,
    Subgroup.closure {σ : Equiv.Perm (Fin (2 ^ n)) |
      ∃ e : Fin (2 ^ n) ≃ (Fin n → Bool), IsTreeAut e σ} = ⊤ := by
  intro n
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
  apply Subgroup.closure_mono
  rintro σ ⟨a, b, hab, rfl⟩
  exact swap_mem n a b hab

end Mo490089Proof

theorem OMA.solution : type_of% @OMA.S_mo_490089.main :=
  Mo490089Proof.solution_main
