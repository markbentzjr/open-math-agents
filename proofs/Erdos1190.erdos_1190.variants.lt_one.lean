import FormalConjectures.ErdosProblems.«1190»

open ZMod Finset Function

-- Problem: Erdős Problem 1190 — lt one
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1190.lean:72 (declaration Erdos1190.erdos_1190.variants.lt_one)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


lemma cf (L n : ℕ) [NeZero L] (h : n ∣ L) (c : ZMod n) :
    #{x : ZMod L | (cast x : ZMod n) = c} * n = L := by
  classical
  have : NeZero n := ⟨fun h0 => NeZero.ne L (by subst h0; simpa using h)⟩
  have h1 := card_eq_sum_card_fiberwise
    (f := fun x : ZMod L => (cast x : ZMod n)) (s := univ) (t := univ) (by simp)
  have h2 (b : ZMod n) : #{a : ZMod L | (cast a : ZMod n) = b} = #{a : ZMod L | (cast a : ZMod n) = c} :=
    AddMonoidHom.card_fiber_eq_of_mem_range (castHom h (ZMod n))
      (castHom_surjective h b) (castHom_surjective h c)
  simpa [h2, ZMod.card, mul_comm] using h1.symm

lemma ss (L N : ℕ) [NeZero L] [NeZero N] (h : N ∣ L) (A : Finset (ZMod L)) (d : ZMod L)
    (hd : (cast d : ZMod N) ≠ 0) (hA : ∀ x, x ∈ A ↔ x + d ∈ A) :
    ∑ x ∈ A, (stdAddChar (cast x : ZMod N) : ℂ) = 0 := by
  have e : ∑ x ∈ A, (stdAddChar (cast x : ZMod N) : ℂ)
      = ∑ x ∈ A, (stdAddChar (cast (x + d) : ZMod N) : ℂ) :=
    (sum_equiv (Equiv.addRight d) (fun x => by simpa using hA x) (by simp)).symm
  simp only [← castHom_apply (h := h), map_add, AddChar.map_add_eq_mul, ← sum_mul] at e
  by_contra h0
  exact hd (injective_stdAddChar (((mul_eq_left₀ h0).1 e.symm).trans
    (stdAddChar (N := N)).map_zero_eq_one.symm))

theorem OMA.solution : type_of% @Erdos1190.erdos_1190.variants.lt_one := by
  classical
  intro m hm S a hS hdisj
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set L : ℕ := ∏ n ∈ S, n with hL
  have hp : ∀ n ∈ S, 2 ≤ n := fun n hn => by have := hS n hn; omega
  have hL0 : L ≠ 0 := prod_ne_zero_iff.2 fun n hn => by have := hp n hn; omega
  have : NeZero L := ⟨hL0⟩
  have hdvd : ∀ n ∈ S, n ∣ L := fun n hn => dvd_prod_of_mem _ hn
  let C : ℕ → Finset (ZMod L) := fun n => {x | (cast x : ZMod n) = (a n : ZMod n)}
  have hpd : (S : Set ℕ).PairwiseDisjoint C := by
    intro n hn n' hn' hnn
    rw [onFun, disjoint_left]
    intro x hx hx'
    simp only [C, mem_filter, mem_univ, true_and] at hx hx'
    refine hdisj n hn n' hn' hnn ⟨(cast x : ℤ), ?_, ?_⟩
    · rw [← intCast_eq_intCast_iff, intCast_cast]; exact hx
    · rw [← intCast_eq_intCast_iff, intCast_cast]; exact hx'
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL0
  have hsum : (∑ n ∈ S, (n : ℝ)⁻¹) = (#(S.biUnion C) : ℝ) / L := by
    rw [card_biUnion hpd, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := by have := hp n hn; positivity
    have h2 : (#(C n) : ℝ) * n = L := by exact_mod_cast cf L n (hdvd n hn) _
    rw [eq_div_iff hLR.ne', ← h2]; field_simp
  rw [hsum, div_lt_one hLR]
  suffices hU : S.biUnion C ≠ univ by
    have := card_lt_card (ssubset_univ_iff.2 hU)
    rw [card_univ, ZMod.card] at this
    exact_mod_cast this
  intro hU
  set N : ℕ := S.max' hne with hN
  have hNS : N ∈ S := max'_mem S hne
  have hN2 : 2 ≤ N := hp N hNS
  have : NeZero N := ⟨by omega⟩
  have hNL : N ∣ L := hdvd N hNS
  have htot : ∑ x : ZMod L, (stdAddChar (cast x : ZMod N) : ℂ) = 0 := by
    refine ss L N hNL univ 1 ?_ (by simp)
    rw [← castHom_apply (h := hNL), map_one]
    intro h1
    have := Nat.le_of_dvd one_pos ((natCast_eq_zero_iff 1 N).1 (by simpa using h1))
    omega
  have hother : ∀ n ∈ S, n ≠ N → ∑ x ∈ C n, (stdAddChar (cast x : ZMod N) : ℂ) = 0 := by
    intro n hn hnN
    have hnle : n ≤ N := le_max' S n hn
    have hn2 := hp n hn
    refine ss L N hNL (C n) (n : ZMod L) ?_ ?_
    · rw [← castHom_apply (h := hNL), map_natCast]
      intro h1
      have := Nat.le_of_dvd (by omega) ((natCast_eq_zero_iff n N).1 h1)
      omega
    · intro x
      simp only [C, mem_filter, mem_univ, true_and]
      rw [← castHom_apply (h := hdvd n hn), ← castHom_apply (h := hdvd n hn), map_add,
        map_natCast, natCast_self, add_zero]
  have hmain : ∑ x ∈ C N, (stdAddChar (cast x : ZMod N) : ℂ) = #(C N) * stdAddChar (a N : ZMod N) := by
    rw [sum_congr rfl (g := fun _ => (stdAddChar (a N : ZMod N) : ℂ))]
    · rw [sum_const, nsmul_eq_mul]
    · intro x hx
      simp only [C, mem_filter, mem_univ, true_and] at hx
      rw [hx]
  have hsplit : ∑ x : ZMod L, (stdAddChar (cast x : ZMod N) : ℂ)
      = ∑ n ∈ S, ∑ x ∈ C n, (stdAddChar (cast x : ZMod N) : ℂ) := by
    rw [← hU, sum_biUnion hpd]
  rw [sum_eq_single_of_mem N hNS fun n hn hnN => hother n hn hnN, hmain, htot] at hsplit
  rcases mul_eq_zero.1 hsplit.symm with h0 | h0
  · have := cf L N hNL (a N)
    rw [show #(C N) = 0 by exact_mod_cast h0, zero_mul] at this
    exact hL0 this.symm
  · have h1 : (stdAddChar (a N : ZMod N) : ℂ) * stdAddChar (-(a N : ZMod N)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
