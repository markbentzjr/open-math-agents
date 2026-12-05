import OMAStatements.S_oeis_a050972
import Mathlib

open OMA.S_oeis_a050972

private def pick (k : ℕ) : List ℕ → Finset ℕ
  | [] => ∅
  | d :: ds => if d ≤ k then insert d (pick (k-d) ds) else pick k ds

private lemma practical42 : IsPractical 42 := by
  let w (i : ℕ) := pick i [42, 21, 14, 7, 6, 3, 2, 1]
  have hall : ∀ i : Fin 43, w i.val ⊆ (42 : ℕ).divisors ∧
      ∑ d ∈ w i.val, d = i.val := by decide
  refine ⟨by decide, ?_⟩
  intro k _ hk
  exact ⟨w k, hall ⟨k, by omega⟩⟩

private lemma sigma_large : sigma 544635 = 1244880 := by
  unfold sigma
  change (∑ d ∈ ((9 * 5) * (49 * (13 * 19)) : ℕ).divisors, d) = _
  rw [(show Nat.Coprime (9*5) (49*(13*19)) by decide).sum_divisors_mul,
    (show Nat.Coprime 9 5 by decide).sum_divisors_mul,
    (show Nat.Coprime 49 (13*19) by decide).sum_divisors_mul,
    (show Nat.Coprime 13 19 by decide).sum_divisors_mul]
  decide

private lemma not_practical_large : ¬ IsPractical 544635 := by
  intro h
  obtain ⟨s, hs, he⟩ := h.2 2 (by decide) (by decide)
  have hsub : s ⊆ {1} := by
    intro d hd
    have hle := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
    have hdiv := (Nat.mem_divisors.mp (hs hd)).1
    have hn0 : d ≠ 0 := by rintro rfl; norm_num at hdiv
    have hn2 : d ≠ 2 := by rintro rfl; norm_num at hdiv
    simp only [Finset.mem_singleton]
    omega
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hsub
    (fun _ _ _ => Nat.zero_le _)
  simp at hu
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a050972.main) := by
  intro h
  apply not_practical_large
  apply h 42 544635 (by decide) (by decide) _ practical42
  rw [sigma_large, show sigma 42 = 96 by decide]
