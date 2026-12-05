import OMAStatements.S_mo_385217
import Mathlib

namespace OMA.P385217

open Polynomial OMA.S_mo_385217

theorem fermat_rep (q : ℕ) [hq : Fact q.Prime] (s : ZMod q) :
    Represents (1 - (X - C s) ^ (q - 1)) s := by
  intro t
  simp only [eval_sub, eval_one, eval_pow, eval_X, eval_C]
  split_ifs with h
  · subst h
    have : q - 1 ≠ 0 := by have := hq.out.two_le; omega
    simp [zero_pow this]
  · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), sub_self]

theorem no_rep (q : ℕ) (hq1 : 1 < q) (hnp : ¬ q.Prime) (s : ZMod q)
    (P : Polynomial (ZMod q)) (hP : Represents P s) : False := by
  have hq0 : q ≠ 1 := by omega
  have hp : (Nat.minFac q).Prime := Nat.minFac_prime hq0
  have hpq : Nat.minFac q ∣ q := Nat.minFac_dvd q
  have hle : Nat.minFac q ≤ q := Nat.minFac_le (by omega)
  have hlt : Nat.minFac q < q := lt_of_le_of_ne hle fun h => hnp (h ▸ hp)
  set p := Nat.minFac q with hpdef
  have hne : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
  have h1 := hP (s + p)
  have h0 := hP s
  rw [if_neg (by simpa using hne)] at h1
  rw [if_pos rfl] at h0
  have hd := Polynomial.sub_dvd_eval_sub (s + p) s P
  rw [h1, h0, add_sub_cancel_left] at hd
  obtain ⟨c, hc⟩ := hd
  have hc' := congrArg (ZMod.castHom hpq (ZMod p)) hc
  have := Fact.mk hp
  rw [zero_sub, map_neg, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
    neg_eq_zero] at hc'
  exact one_ne_zero hc'

theorem deg_bound (q : ℕ) [hq : Fact q.Prime] (s : ZMod q) (P : Polynomial (ZMod q))
    (hP : Represents P s) : q - 1 ≤ P.natDegree := by
  have hP0 : P ≠ 0 := by
    intro h
    have := hP s
    rw [h, if_pos rfl, eval_zero] at this
    exact zero_ne_one this
  have hsub : (Finset.univ.erase s).val ⊆ P.roots := by
    intro a ha
    have ha' : a ≠ s := (Finset.mem_erase.mp (Finset.mem_def.mpr ha)).1
    rw [mem_roots hP0, IsRoot.def, hP a, if_neg ha']
  have := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, ZMod.card] at this
  exact this

theorem unique (q : ℕ) [hq : Fact q.Prime] (s : ZMod q) (P : Polynomial (ZMod q))
    (hP : Represents P s) (hdeg : P.natDegree < q) : P = 1 - (X - C s) ^ (q - 1) := by
  have hF := fermat_rep q s
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P _ (f := id) Function.injective_id
  · intro t
    rw [id, hP t, hF t]
  · rw [ZMod.card]
    refine max_lt hdeg ?_
    have h1 : (1 - (X - C s) ^ (q - 1) : Polynomial (ZMod q)).natDegree ≤ q - 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine natDegree_pow_le.trans ?_
      rw [natDegree_X_sub_C, mul_one]
    have := hq.out.two_le
    omega

end OMA.P385217

open OMA.P385217 OMA.S_mo_385217 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_385217.main := by
  intro q hq0 s
  refine ⟨⟨fun ⟨P, hP⟩ => ?_, fun h => ?_⟩, fun hp P hP => ?_⟩
  · by_contra hcon
    rw [not_or] at hcon
    exact no_rep q (by omega) hcon.2 s P hP
  · rcases h with h | h
    · subst h
      exact ⟨1, fun t => by rw [if_pos (Subsingleton.elim t s), eval_one]⟩
    · haveI := Fact.mk h
      exact ⟨_, fermat_rep q s⟩
  · haveI := Fact.mk hp
    exact ⟨deg_bound q s P hP, unique q s P hP⟩
