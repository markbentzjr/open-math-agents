import OMAStatements.S_mo_265111
import Mathlib

/-! Proof. (→) Let `c s` be the number of `x` with `u x = s`. Summing fibres gives `∑ c = r` and,
over the patterns containing `i`, the number `q` of `x` with `i ∈ u x`; a pair `i, j` covered by
`u x` gives `c (u x) > 0`. (←) Enumerate the multiset: `Fin r ≃ Σ s, Fin (c s)` since the sigma
type has `∑ c = r` elements, and let `u x` be the first component. The number of `x` whose pattern
contains `i` is the card of the sigma over patterns containing `i`, which is `∑_{s ∋ i} c s = q`;
a pattern with `c s > 0` containing `i, j` is the pattern of some `x`. -/

open OMA.S_mo_265111 in
theorem OMA.solution : type_of% @OMA.S_mo_265111.main := by
  intro p q r hr
  classical
  constructor
  · rintro ⟨u, hu, hpair⟩
    refine ⟨fun s => (Finset.univ.filter (fun x => u x = s)).card, ?_, ?_, ?_⟩
    · rw [← Finset.card_eq_sum_card_fiberwise (f := u) (s := Finset.univ) (t := Finset.univ)
        (fun x _ => Finset.mem_univ (u x))]
      simp
    · intro i
      refine Eq.trans ?_ (hu i)
      rw [Finset.card_eq_sum_card_fiberwise (f := u)
        (s := Finset.univ.filter (fun x => i ∈ (u x).val))
        (t := Finset.univ.filter (fun s : Pattern p q r => i ∈ s.val))
        (fun x hx => by simpa using hx)]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      show (Finset.univ.filter (fun x => u x = s)).card = _
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · intro h; exact ⟨by rw [h]; exact hs, h⟩
      · rintro ⟨_, h⟩; exact h
    · intro i j hij
      obtain ⟨x, hi, hj⟩ := hpair i j hij
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨u x, by simp [hi, hj], Finset.card_pos.mpr ⟨x, by simp⟩⟩
  · rintro ⟨c, hsum, hq, hpos⟩
    have hcard : Fintype.card (Σ s : Pattern p q r, Fin (c s)) = r := by
      simp [Fintype.card_sigma, hsum]
    let e : Fin r ≃ Σ s : Pattern p q r, Fin (c s) := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun x => (e x).1, ?_, ?_⟩
    · intro i
      refine Eq.trans ?_ (hq i)
      have h1 : (Finset.univ.filter (fun x : Fin r => i ∈ (e x).1.val)).card =
          (Finset.univ.filter (fun y : Σ s : Pattern p q r, Fin (c s) => i ∈ y.1.val)).card :=
        Finset.card_equiv e (by intro x; simp)
      have h2 : (Finset.univ.filter (fun y : Σ s : Pattern p q r, Fin (c s) => i ∈ y.1.val)) =
          (Finset.univ.filter (fun s : Pattern p q r => i ∈ s.val)).sigma (fun _ => Finset.univ) := by
        ext ⟨s, k⟩
        simp
      rw [h1, h2, Finset.card_sigma]
      simp
    · intro i j hij
      obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpos i j hij).ne'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨e.symm ⟨s, ⟨0, Nat.pos_of_ne_zero hcs⟩⟩, ?_⟩
      simp [hs]
