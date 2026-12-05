import OMAStatements.S_mo_102908
import Mathlib

open OMA.S_mo_102908 in
abbrev witnessGroup := DihedralGroup 15 × Multiplicative (ZMod 5)

def witnessMem (g : DihedralGroup 15) : Prop :=
  match g with
  | .r i => i.val % 3 = 0
  | .sr _ => False

instance (g : DihedralGroup 15) : Decidable (witnessMem g) := by
  unfold witnessMem
  split <;> infer_instance

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
def witnessSubgroup : Subgroup witnessGroup where
  carrier := {g | witnessMem g.1}
  one_mem' := by decide
  mul_mem' := by
    intro a b ha hb
    have h : ∀ a b : DihedralGroup 15, witnessMem a → witnessMem b → witnessMem (a * b) := by decide
    exact h _ _ ha hb
  inv_mem' := by
    intro a ha
    have h : ∀ a : DihedralGroup 15, witnessMem a → witnessMem a⁻¹ := by decide
    exact h _ ha

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
lemma witnessNormal : witnessSubgroup.Normal := by
  constructor
  intro a ha b
  have h : ∀ a b : DihedralGroup 15, witnessMem a → witnessMem (b * a * b⁻¹) := by decide
  exact h a.1 b.1 ha

set_option maxRecDepth 20000 in
lemma witnessCard : Nat.card witnessSubgroup = 25 := by
  letI (g : witnessGroup) : Decidable (g ∈ witnessSubgroup) := inferInstanceAs (Decidable (witnessMem g.1))
  rw [Nat.card_eq_fintype_card]
  decide

set_option maxRecDepth 20000 in
lemma witnessGroupCard : Nat.card witnessGroup = 150 := by
  rw [Nat.card_eq_fintype_card]
  decide

set_option maxRecDepth 20000 in
lemma witnessSylow : ∃ P : Sylow 5 witnessGroup, (P : Subgroup witnessGroup) = witnessSubgroup := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp : IsPGroup 5 witnessSubgroup := by
    have hh : Nat.card witnessSubgroup = 5 ^ 2 := witnessCard
    exact IsPGroup.of_card hh
  have hindex : witnessSubgroup.index = 6 := by
    have h := witnessSubgroup.card_mul_index
    rw [witnessCard, witnessGroupCard] at h
    omega
  exact ⟨hp.toSylow (by rw [hindex]; decide), rfl⟩

open OMA.S_mo_102908 in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102908.main) := by
  intro h
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨P, hP⟩ := witnessSylow
  have hn : (P : Subgroup witnessGroup).Normal := hP ▸ witnessNormal
  have hc : Nat.card P = 5 ^ 2 := by
    change Nat.card (P : Subgroup witnessGroup) = 25
    rw [hP, witnessCard]
  have h5 : cyclicSubgroupCount (G := witnessGroup) 5 = 5 + 1 := by decide
  have h2 : cyclicSubgroupCount (G := witnessGroup) 2 = 5 * (5 + 1) / 2 := by decide
  have hbad : ¬ (elementCount (G := witnessGroup) 5 ∣ elementCount (G := witnessGroup) (2 * 5)) := by decide
  exact hbad (@h witnessGroup _ _ _ 5 _ P (by decide) hn hc h5 h2)
