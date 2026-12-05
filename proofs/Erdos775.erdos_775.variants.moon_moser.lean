import FormalConjectures.ErdosProblems.«775»

-- Problem: Erdős Problem 775 — moon moser
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/775.lean:78 (declaration Erdos775.erdos_775.variants.moon_moser)
-- Credit: @vkascheev (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset

theorem mm_comb (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ k ≤ n, (SimpleGraph.cliqueSizes G).ncard ≤ k + 1 ∧
      (SimpleGraph.cliqueSizes G).ncard ≤ 2 ^ (n - k) := by
  classical
  set P : Finset (Fin n) → Prop := fun T => G.IsClique (T : Set (Fin n)) with hP
  obtain ⟨K, hKm, hKmax⟩ := exists_max_image (univ.powerset.filter P) card ⟨∅, by simp [hP]⟩
  have hK : P K := (mem_filter.1 hKm).2
  refine ⟨K.card, by simpa using card_le_univ K, ?_, ?_⟩
  · calc _ ≤ ((range (K.card + 1) : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard (by
            rintro x ⟨S, hS, h⟩
            simpa [← h, Nat.lt_succ_iff] using hKmax S (by simp [hS.1, hP])) (finite_toSet _)
      _ = _ := by simp
  · have key : ∀ S S', Maximal P S → Maximal P S' → S \ K = S' \ K → S ⊆ S' := by
      intro S S' hS hS' heq x hx
      by_cases hxK : x ∈ K
      · refine hS'.2 (y := insert x S') ?_ (subset_insert x S') (mem_insert_self x S')
        simp only [hP, coe_insert]
        refine hS'.1.insert fun y hy hxy => ?_
        by_cases hyK : y ∈ K
        · exact hK (by simpa using hxK) (by simpa using hyK) hxy
        · have := heq ▸ mem_sdiff.2 ⟨hy, hyK⟩
          exact hS.1 (by simpa using hx) (by simpa using (mem_sdiff.1 this).1) hxy
      · exact (mem_sdiff.1 (heq ▸ mem_sdiff.2 ⟨hx, hxK⟩)).1
    calc _ ≤ {S | Maximal P S}.ncard := Set.ncard_image_le (Set.toFinite _)
      _ ≤ ((univ \ K).powerset : Set (Finset (Fin n))).ncard :=
          Set.ncard_le_ncard_of_injOn (· \ K) (fun S _ => by simp) (fun S hS S' hS' h =>
            (key S S' hS hS' h).antisymm (key S' S hS' hS h.symm)) (finite_toSet _)
      _ = _ := by rw [Set.ncard_coe_finset, card_powerset, card_sdiff_of_subset (subset_univ _)]; simp

theorem OMA.solution : type_of% @Erdos775.erdos_775.variants.moon_moser := by
  refine ⟨2, fun n G => ?_⟩
  obtain ⟨k, hkn, h1, h2⟩ := mm_comb n G
  have hL := Nat.lt_floor_add_one (Real.logb 2 n)
  rw [show ⌊Real.logb 2 n⌋₊ = _ by exact_mod_cast Real.natFloor_logb_natCast 2 n] at hL
  have : (SimpleGraph.cliqueSizes G).ncard + Nat.log 2 n ≤ n + 1 := by
    by_cases hm : Nat.log 2 n ≤ n - k
    · omega
    · obtain ⟨s, hs⟩ : ∃ s, Nat.log 2 n = s + 1 := ⟨Nat.log 2 n - 1, by omega⟩
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show n - k ≤ s by omega)
      have := Nat.pow_log_le_self 2 (show n ≠ 0 by rintro rfl; simp at hm)
      have := Nat.lt_two_pow_self (n := s)
      rw [hs, pow_succ] at *
      omega
  have : ((SimpleGraph.cliqueSizes G).ncard : ℝ) + Nat.log 2 n ≤ n + 1 := by exact_mod_cast this
  linarith
