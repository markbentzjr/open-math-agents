import FormalConjectures.ErdosProblems.«902»

-- Problem: Erdős Problem 902 — f two
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/902.lean:130 (declaration Erdos902.erdos_902.variants.f_two)
/-! Tournament counting: shortened adaptation of @luciusacarr’s merged proof, using the double-counting method in Wilder’s Erdos902Counting.lean. -/
-- Credit: @jaredwilder; original merged proof @luciusacarr
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.f_two := by
  refine le_antisymm Erdos902.f_two_le (le_csInf ⟨7, ?_⟩ ?_)
  · exact ⟨by norm_num, ⟨fun a b => b - a ∈ ({1, 2, 4} : Finset (Fin 7))⟩,
      ⟨by decide, by decide⟩, by unfold Erdos902.HasPropertyS; decide +kernel⟩
  · rintro m ⟨hm, G, hG, hS⟩
    classical
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
    have h3 (v) : 3 ≤ #{x | G.Adj x v} := by
      obtain ⟨u, hu⟩ := exists_ne v
      obtain ⟨a, -, h1⟩ := hS {v, u} (card_pair hu.symm)
      obtain ⟨b, -, h2⟩ := hS {v, a} (card_pair fun h => hG.1 v (h ▸ h1 v (by simp)))
      obtain ⟨c, -, h3⟩ := hS {v, b} (card_pair fun h => hG.1 v (h ▸ h2 v (by simp)))
      have hab : a ≠ b := fun h => hG.1 a (h ▸ h2 a (by simp))
      have hbc : b ≠ c := fun h => hG.1 b (h ▸ h3 b (by simp))
      have hac : a ≠ c := fun h => (hG.2 a b hab).1 (h ▸ h3 b (by simp)) (h2 a (by simp))
      refine (card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩).symm.le.trans (card_le_card ?_)
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simpa using h1 v (by simp)
      · simpa using h2 v (by simp)
      · simpa using h3 v (by simp)
    let I (x y : Fin m) : ℕ := if G.Adj x y then 1 else 0
    have hI (x y : Fin m) : I x y + I y x + (if x = y then 1 else 0) = 1 := by
      by_cases h : x = y
      · subst y; simp [I, hG.1]
      · by_cases e : G.Adj x y
        · simp [I, h, e, (hG.2 x y h).1 e]
        · simp [I, h, e, (hG.2 y x (Ne.symm h)).2 e]
    have hi (v : Fin m) : (∑ x, I x v) = #{x | G.Adj x v} := by
      simp only [I, card_filter]
    have h2 : ∑ y : Fin m, ∑ x : Fin m, (I x y + I y x + (if x = y then 1 else 0)) = m*m := by
      simp [hI]
    simp only [sum_add_distrib, hi, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    rw [sum_comm (f := fun y x => I y x)] at h2
    simp only [hi] at h2
    have h1 := sum_le_sum (fun v (_ : v ∈ univ) => h3 v)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    by_contra hlt
    have : m < 7 := by omega
    interval_cases m <;> omega
