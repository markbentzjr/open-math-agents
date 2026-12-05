import OMAStatements.S_mo_492660
import Mathlib

-- Problem: MO 492660, an I-compressed set is J-compressed for every J ⊆ I.
-- Upstream: formal-conjectures statements/mo-492660.lean:0 (declaration OMA.S_mo_492660.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `≺` is a strict total order. In a finite set `T`, `IS(a, T)` is always a down-set of `T`, and a
down-set `D ⊆ T` satisfies `IS(|D|, T) = D`. If `A` is `I`-compressed, `A ∩ (x + H_I)` is a
down-set of `x + H_I`; for `J ⊆ I` the coset `x + H_J` lies in `x + H_I`, so
`A ∩ (x + H_J)` is a down-set of `x + H_J`, hence equal to its own initial segment. -/

namespace MO492660Aux

open OMA.S_mo_492660

variable {n : ℕ}

theorem lt_irrefl' (x : Fin n → ZMod 2) : ¬ LexLt x x := by
  rintro ⟨i, h0, h1, _⟩
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem lt_trans' {x y z : Fin n → ZMod 2} (hxy : LexLt x y) (hyz : LexLt y z) : LexLt x z := by
  obtain ⟨i, hxi, hyi, hi⟩ := hxy
  obtain ⟨j, hyj, hzj, hj⟩ := hyz
  rcases lt_trichotomy i j with h | h | h
  · refine ⟨j, ?_, hzj, fun k hk => (hi k (h.trans hk)).trans (hj k hk)⟩
    rw [hi j h]
    exact hyj
  · subst h
    rw [hyi] at hyj
    exact absurd hyj (by decide)
  · refine ⟨i, hxi, ?_, fun k hk => (hi k hk).trans (hj k (h.trans hk))⟩
    rw [← hj i h]
    exact hyi

theorem zmod2_cases (a b : ZMod 2) (h : a ≠ b) : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  revert a b
  decide

theorem lt_total' {x y : Fin n → ZMod 2} (hne : x ≠ y) : LexLt x y ∨ LexLt y x := by
  have hs : (Finset.univ.filter (fun k => x k ≠ y k)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hne (funext fun k => by simpa using h (Finset.mem_univ k))
  set i := (Finset.univ.filter (fun k => x k ≠ y k)).max' hs with hi
  have hmem := Finset.max'_mem _ hs
  rw [← hi, Finset.mem_filter] at hmem
  have habove : ∀ k, i < k → x k = y k := by
    intro k hk
    by_contra hne'
    have : k ≤ i := Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne'⟩)
    exact absurd hk (not_lt.mpr this)
  rcases zmod2_cases (x i) (y i) hmem.2 with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact Or.inl ⟨i, h0, h1, habove⟩
  · exact Or.inr ⟨i, h0, h1, fun k hk => (habove k hk).symm⟩

theorem IS_down (a : ℕ) (T : Set (Fin n → ZMod 2)) :
    ∀ x ∈ IS a T, ∀ y ∈ T, LexLt y x → y ∈ IS a T := by
  intro x hx y hy hyx
  refine ⟨hy, lt_of_le_of_lt ?_ hx.2⟩
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro z hz
  exact ⟨hz.1, lt_trans' hz.2 hyx⟩

theorem ds_IS (T D : Set (Fin n → ZMod 2)) (hDT : D ⊆ T)
    (hdown : ∀ x ∈ D, ∀ y ∈ T, LexLt y x → y ∈ D) : IS D.ncard T = D := by
  ext x
  constructor
  · intro hx
    by_contra hxD
    have hsub : D ⊆ {y | y ∈ T ∧ LexLt y x} := by
      intro y hy
      refine ⟨hDT hy, ?_⟩
      have hne : y ≠ x := fun h => hxD (h ▸ hy)
      rcases lt_total' hne with h | h
      · exact h
      · exact absurd (hdown y hy x hx.1 h) hxD
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    exact absurd hx.2 (not_lt.mpr this)
  · intro hx
    refine ⟨hDT hx, ?_⟩
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    rw [Set.ssubset_iff_of_subset]
    · exact ⟨x, hx, fun h => lt_irrefl' x h.2⟩
    · intro y hy
      exact hdown x hx y hy.1 hy.2

theorem solve : ∀ (n : ℕ) (I J : Finset (Fin n)) (A : Set (Fin n → ZMod 2)),
    J ⊆ I → IsCompressed I A → IsCompressed J A := by
  intro n I J A hJI hI x
  have hT : coset J x ⊆ coset I x := fun y hy i hi => hy i (fun hj => hi (hJI hj))
  have hIx := hI x
  apply ds_IS
  · exact Set.inter_subset_right
  · intro z hz y hy hyz
    have hzI : z ∈ A ∩ coset I x := ⟨hz.1, hT hz.2⟩
    rw [← hIx] at hzI
    have h2 := IS_down _ _ z hzI y (hT hy) hyz
    rw [hIx] at h2
    exact ⟨h2.1, hy⟩

end MO492660Aux

theorem OMA.solution : type_of% @OMA.S_mo_492660.main := MO492660Aux.solve
