import OMAStatements.S_mo_282925
import Mathlib

-- Problem mo-282925: a bounded distributive lattice with an antichain larger than 2 ^ |C| for
-- every chain C.
-- Counterexample (from a comment by Joseph Van Name on the question, with the observation of
-- Wojowu that its chains are countable): L is the lattice of finite subsets of a set X together
-- with a top element, where X = Set (Set ℕ) has cardinality 2 ^ (2 ^ ℵ₀). The singletons form an
-- antichain of cardinality |X|. Distinct elements of a chain of finite sets have distinct
-- cardinalities, so every chain is countable and 2 ^ |C| ≤ 2 ^ ℵ₀ < |X|.

namespace OMA.P_mo_282925

abbrev X := Set (Set ℕ)

noncomputable instance : DecidableEq X := Classical.decEq _

abbrev L := WithTop (Finset X)

theorem chain_countable (C : Set L) (hC : IsChain (· ≤ ·) C) : C.Countable := by
  let f : C → Option ℕ := fun c => match c.1 with
    | ⊤ => none
    | (s : Finset X) => some s.card
  have hf : Function.Injective f := by
    rintro ⟨c, hc⟩ ⟨d, hd⟩ h
    apply Subtype.ext
    induction c using WithTop.recTopCoe with
    | top =>
      induction d using WithTop.recTopCoe with
      | top => rfl
      | coe t => simp [f] at h
    | coe s =>
      induction d using WithTop.recTopCoe with
      | top => simp [f] at h
      | coe t =>
        simp only [f, Option.some.injEq] at h
        show (s : L) = t
        by_cases hst : (s : L) = t
        · exact hst
        · rcases hC hc hd hst with h1 | h1
          · rw [WithTop.coe_le_coe] at h1
            exact congrArg _ (Finset.eq_of_subset_of_card_le h1 h.ge)
          · rw [WithTop.coe_le_coe] at h1
            exact congrArg _ (Finset.eq_of_subset_of_card_le h1 h.le).symm
  exact Set.countable_coe_iff.mp hf.countable

end OMA.P_mo_282925

open OMA.P_mo_282925 in
theorem OMA.solution : type_of% @OMA.S_mo_282925.main := by
  intro h
  let g : X → L := fun x => (({x} : Finset X) : L)
  have hg : Function.Injective g := by
    intro x y hxy
    simpa [g] using hxy
  have hA : IsAntichain (· ≤ ·) (Set.range g) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne hle
    apply hne
    simp only [g, WithTop.coe_le_coe, Finset.singleton_subset_singleton] at hle
    rw [hle]
  obtain ⟨C, hC, hcard⟩ := h L (Set.range g) hA
  rw [Cardinal.mk_range_eq g hg, Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat] at hcard
  have hle : Cardinal.mk C ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (chain_countable C hC).to_subtype
  have h1 : (2 : Cardinal) ^ Cardinal.mk C ≤ 2 ^ Cardinal.aleph0 :=
    Cardinal.power_le_power_left two_ne_zero hle
  exact absurd (hcard.trans h1) (not_le.mpr (Cardinal.cantor _))
