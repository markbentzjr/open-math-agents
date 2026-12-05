import OMAReductions.R_CernyConjecture_cerny_conjecture_R1

/-!
A one-letter rank drop followed by pair merges proves the close-pairs step
of the Černý reduction. The argument follows linche89's PR 25711 for
xsgxlz's R1. The iterative bound below permits an arbitrary pair cost.
-/

namespace OMA.ClosePairs

private theorem merging_letter {α σ : Type} (M : DFA α σ) {x y : σ} {w : List α}
    (hne : x ≠ y) (h : M.evalFrom x w = M.evalFrom y w) :
    ∃ a u v, u ≠ v ∧ M.step u a = M.step v a := by
  induction w generalizing x y with
  | nil => exact absurd h hne
  | cons a t ih =>
    by_cases hs : M.step x a = M.step y a
    · exact ⟨a, x, y, hne, hs⟩
    · exact ih hs h

private theorem rank_drop {σ : Type} [DecidableEq σ] {S : Finset σ} {f : σ → σ}
    {x y : σ} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (h : f x = f y) :
    (S.image f).card < S.card :=
  lt_of_le_of_ne Finset.card_image_le (fun eq => hne (Finset.card_image_iff.mp eq hx hy h))

private theorem collapse {α σ : Type} [DecidableEq σ] (M : DFA α σ) {cost : ℕ}
    (pairs : ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ cost)
    (k : ℕ) (S : Finset σ) (hc : S.card ≤ k + 1) :
    ∃ w : List α, (S.image (fun x => M.evalFrom x w)).card ≤ 1 ∧ w.length ≤ k * cost := by
  induction k generalizing S with
  | zero => exact ⟨[], by simpa using hc, by simp⟩
  | succ k ih =>
    by_cases small : S.card ≤ 1
    · exact ⟨[], by simpa using small, by simp⟩
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
    obtain ⟨u, same, hu⟩ := pairs x y
    have drop := rank_drop (f := fun q => M.evalFrom q u) hx hy hne same
    obtain ⟨v, one, hv⟩ := ih (S.image (fun x => M.evalFrom x u)) (by omega)
    exact ⟨u ++ v, by simpa [Finset.image_image, DFA.evalFrom_of_append, Function.comp_def] using one,
      by rw [List.length_append, Nat.succ_mul]; omega⟩

end OMA.ClosePairs

open OMA.ClosePairs in
theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1.H2 := by
  classical
  intro α σ inst M pairs
  set n := Fintype.card σ
  by_cases small : n ≤ 1
  · exact ⟨[], ⟨M.start, fun q => Fintype.card_le_one_iff.mp small q M.start⟩, by simp⟩
  obtain ⟨x, _, y, _, hne⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ : Finset σ).card by simpa [n] using lt_of_not_ge small)
  obtain ⟨w, same, _⟩ := pairs x y
  obtain ⟨a, u, v, huv, merge⟩ := merging_letter M hne same
  let S := Finset.univ.image (fun q => M.step q a)
  have hS : S.card < n := by
    simpa [S, n] using rank_drop (Finset.mem_univ u) (Finset.mem_univ v) huv merge
  obtain ⟨t, one, length⟩ := collapse M pairs (n-2) S (by omega)
  have mem q : M.evalFrom q (a :: t) ∈ S.image (fun z => M.evalFrom z t) :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
  refine ⟨a :: t, ⟨_, fun q => Finset.card_le_one.mp one _ (mem q) _ (mem M.start)⟩, ?_⟩
  change t.length + 1 ≤ (n - 1)^2
  change t.length ≤ (n - 2) * n at length
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  rw [hm] at length ⊢
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at length ⊢
  nlinarith
