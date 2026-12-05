import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R1

/-!
# Erdos1093.erdos_1093.parts.i.R1.H1

We derive the infinitude of pairs `(k, n)` with `2k ≤ n`, deficiency `1`, and all prime factors
of `C(n, k)` exceeding `k`, from the hypothesis supplying such data with `k + n ≥ B` for every `B`.

* Deficiency one. Given `i₀ < k` with `n - i₀` having only prime factors `≤ k`, and every other
  `i < k` having a prime factor `p > k` of `n - i`: an index `i < k` has `n - i` `k`-smooth
  (all prime factors `< k + 1`) iff `i = i₀`. Indeed for `i = i₀` this is the hypothesis, and for
  `i ≠ i₀` the prime `p > k` dividing `n - i` violates smoothness. So the filtered range defining
  `deficiency n k` is `{i₀}`, of cardinality `1`.
* Infinitude. If the set were finite, its image under `(k, n) ↦ k + n` would be bounded by some
  `B`; the hypothesis at `B + 1` yields a member with `k + n ≥ B + 1`, a contradiction.
-/

namespace OMAProof.Erdos1093iR1H1

theorem defic_eq_one (k n i₀ : ℕ) (hi₀ : i₀ < k)
    (h1 : ∀ p : ℕ, p.Prime → p ∣ (n - i₀) → p ≤ k)
    (h2 : ∀ i : ℕ, i < k → i ≠ i₀ → ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n - i)) :
    Erdos1093.deficiency n k = 1 := by
  unfold Erdos1093.deficiency
  rw [Finset.card_eq_one]
  refine ⟨i₀, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hik, hs⟩
    by_contra hne
    obtain ⟨p, hp, hkp, hpd⟩ := h2 i hik hne
    have := (Nat.mem_smoothNumbers'.1 hs) p hp hpd
    omega
  · rintro rfl
    exact ⟨hi₀, Nat.mem_smoothNumbers'.2 (fun p hp hpd => Nat.lt_succ_of_le (h1 p hp hpd))⟩

end OMAProof.Erdos1093iR1H1

open OMAProof.Erdos1093iR1H1 in
theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_i_R1.H1 := by
  intro h hfin
  obtain ⟨B, hB⟩ := (hfin.image (fun x : ℕ × ℕ => x.1 + x.2)).bddAbove
  obtain ⟨k, n, i₀, hBk, hk1, h2k, hi₀, h1, h2, h3⟩ := h (B + 1)
  have key : (k, n).1 + (k, n).2 ≤ B :=
    hB ⟨(k, n), ⟨h2k, defic_eq_one k n i₀ hi₀ h1 h2, h3⟩, rfl⟩
  simp only at key
  omega
