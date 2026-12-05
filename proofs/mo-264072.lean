import OMAStatements.S_mo_264072

/-!
# MathOverflow 264072, Problem D: `β(p) - Δ(C_p) ≤ 1` fails at `p = 37`

Written with Claude Code (AI-assisted).

Source of the problem: Taras Banakh, MathOverflow question 264072
(https://mathoverflow.net/questions/264072), Problem D.

Source of the counterexample: the community-wiki answer by Mamuka Jibladze on the same page
(https://mathoverflow.net/a/264119), which reports from a Mathematica computation that
`β(37) = 9` while `Δ(C_37) = 7`. This file only re-checks that reported counterexample inside
Lean; the mathematical content is due to that answer.

Proof. Take `p = 37`.
* `Δ(C_37) ≤ 7`: the set `{0, 1, 2, 4, 10, 15, 22}` is a difference-basis of `ZMod 37`
  (all 37 residues are differences; checked by `decide`).
* `β(37) ≥ 9`: for each of the 12 generators `g` of the unit group, the residue `w g` in the
  table below is not a difference of two of `g^1, ..., g^8`, so `B_8` is not a difference-basis,
  and neither is any smaller `B_k`. Generators are recognised by `g^18 ≠ 1` and `g^12 ≠ 1`,
  which every element of order 36 satisfies. (The generator hypothesis matters: for the
  non-generators 7, 9, 12, 16, 33, 34 the set `B_8` is a difference-basis.)
* The set defining `β(37)` is nonempty: `g = 2` is a generator and `{2^1, ..., 2^9}` is a
  difference-basis. So the infimum is attained and `β(37) ≥ 9 > 7 + 1 ≥ Δ(C_37) + 1`.
-/

-- Problem mo-264072
-- Credit: @timlantin

namespace OMA.P264072

open OMA.S_mo_264072

/-- For each generator `a` of `(ZMod 37)ˣ`, a residue that is not a difference of two of
`a^1, ..., a^8`. The entry at `0` is `1`, because `0` also passes the two power tests used
below and its powers only give the difference `0`; the entries at the other residues are unused. -/
def w (a : ZMod 37) : ZMod 37 :=
  (([1, 0, 3, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 6, 0, 14, 0, 9, 9, 18, 1, 0, 3, 0, 17, 0, 0, 0, 0,
    0, 0, 0, 11, 0, 0, 3, 0] : List ℕ).getD a.val 0 : ℕ)

set_option maxRecDepth 100000 in
theorem miss : ∀ a : ZMod 37, a ^ 18 ≠ 1 → a ^ 12 ≠ 1 →
    ∀ i j : Fin 8, w a ≠ a ^ (i.val + 1) - a ^ (j.val + 1) := by
  decide

set_option maxRecDepth 100000 in
theorem cover : ∀ x : ZMod 37, ∃ i j : Fin 9,
    x = (2 : ZMod 37) ^ (i.val + 1) - (2 : ZMod 37) ^ (j.val + 1) := by
  decide

set_option maxRecDepth 100000 in
theorem delta_cover : ∀ x : ZMod 37,
    ∃ a ∈ ({0, 1, 2, 4, 10, 15, 22} : Finset (ZMod 37)),
    ∃ b ∈ ({0, 1, 2, 4, 10, 15, 22} : Finset (ZMod 37)), x = a - b := by
  decide

set_option maxRecDepth 100000 in
theorem ord2 : ∀ m : Fin 36, 0 < m.val → (2 : ZMod 37) ^ m.val ≠ 1 := by
  decide

theorem delta_le : Delta (ZMod 37) ≤ 7 := by
  apply Nat.sInf_le
  refine ⟨{0, 1, 2, 4, 10, 15, 22}, by decide, ?_⟩
  intro x
  obtain ⟨a, ha, b, hb, h⟩ := delta_cover x
  exact ⟨a, Finset.mem_coe.2 ha, b, Finset.mem_coe.2 hb, h⟩

theorem card_units37 : Nat.card (ZMod 37)ˣ = 36 := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

/-- The unit `2` of `ZMod 37`. -/
def g2 : (ZMod 37)ˣ := ⟨2, 19, by decide, by decide⟩

theorem g2_top : Subgroup.zpowers g2 = ⊤ := by
  have ho : orderOf g2 = 36 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      show (2 : ZMod 37) ^ 36 = 1
      decide
    · intro m hm hpos h
      have h' := congrArg Units.val h
      rw [Units.val_pow_eq_pow_val] at h'
      exact ord2 ⟨m, hm⟩ hpos h'
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, ho, card_units37]

theorem gen_pow (g : (ZMod 37)ˣ) (hg : Subgroup.zpowers g = ⊤) (n : ℕ) (hn0 : 0 < n)
    (hn : n < 36) : (g : ZMod 37) ^ n ≠ 1 := by
  have ho : orderOf g = 36 := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top, card_units37]
  intro h
  have h1 : g ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, h]
    rfl
  have h2 := Nat.le_of_dvd hn0 (orderOf_dvd_of_pow_eq_one h1)
  omega

theorem not_basis8 (g : (ZMod 37)ˣ) (hg : Subgroup.zpowers g = ⊤) :
    ¬ IsDifferenceBasis (powerSet 37 g 8) := by
  intro hb
  obtain ⟨a, ⟨i, hi1, hi8, rfl⟩, b, ⟨j, hj1, hj8, rfl⟩, h⟩ := hb (w (g : ZMod 37))
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
  have hm := miss (g : ZMod 37) (gen_pow g hg 18 (by norm_num) (by norm_num))
    (gen_pow g hg 12 (by norm_num) (by norm_num)) ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩
  apply hm
  show w (g : ZMod 37) = (g : ZMod 37) ^ (i - 1 + 1) - (g : ZMod 37) ^ (j - 1 + 1)
  rw [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1]
  exact h

theorem beta_mem : ∃ g : (ZMod 37)ˣ, Subgroup.zpowers g = ⊤ ∧
    IsDifferenceBasis (powerSet 37 g 9) := by
  refine ⟨g2, g2_top, ?_⟩
  intro x
  obtain ⟨i, j, h⟩ := cover x
  refine ⟨(2 : ZMod 37) ^ (i.val + 1), ⟨i.val + 1, Nat.succ_le_succ (Nat.zero_le _),
    Nat.succ_le_of_lt i.isLt, ?_⟩, (2 : ZMod 37) ^ (j.val + 1),
    ⟨j.val + 1, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt j.isLt, ?_⟩, h⟩
  · rw [Units.val_pow_eq_pow_val]
    rfl
  · rw [Units.val_pow_eq_pow_val]
    rfl

theorem beta_ge : 9 ≤ beta 37 := by
  by_contra hlt
  have hk : beta 37 ≤ 8 := by omega
  have hmem : ∃ g : (ZMod 37)ˣ, Subgroup.zpowers g = ⊤ ∧
      IsDifferenceBasis (powerSet 37 g (beta 37)) :=
    Nat.sInf_mem (s := {k : ℕ | ∃ g : (ZMod 37)ˣ, Subgroup.zpowers g = ⊤ ∧
      IsDifferenceBasis (powerSet 37 g k)}) ⟨9, beta_mem⟩
  obtain ⟨g, hg, hb⟩ := hmem
  apply not_basis8 g hg
  intro x
  obtain ⟨a, ⟨i, hi1, hik, ha⟩, b, ⟨j, hj1, hjk, hb'⟩, h⟩ := hb x
  exact ⟨a, ⟨i, hi1, le_trans hik hk, ha⟩, b, ⟨j, hj1, le_trans hjk hk, hb'⟩, h⟩

end OMA.P264072

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264072.main) := by
  intro h
  have h1 := h 37 (by norm_num)
  have h2 := OMA.P264072.delta_le
  have h3 := OMA.P264072.beta_ge
  omega
