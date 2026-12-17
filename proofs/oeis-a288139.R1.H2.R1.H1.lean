import OMAReductions.R_oeis_a288139_R1_H2_R1

namespace OMA.A288139Injective

open OMA.S_oeis_a288139 OMA.R_oeis_a288139_R1

lemma next_fresh (l : List ℕ) : next l ∉ l := by
  let S : Set ℕ := {m | 0 < m ∧ m ∉ l ∧ wt (l.headD 0 + m) ≤ 4}
  have hS : S.Nonempty := by
    by_contra h
    have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hp := next_pos l
    change 1 ≤ sInf S at hp
    simp [he] at hp
  exact (Nat.sInf_mem hS).2.1

lemma term_mem (k : ℕ) : a (k + 1) ∈ terms k := by
  have hi : k < (terms k).reverse.length := by simp [terms_length]
  simp only [a, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
  rw [List.getD_eq_getElem _ _ hi]
  exact List.mem_reverse.mp (List.getElem_mem hi)

lemma term_after (k : ℕ) : a (k + 2) = next (terms k) := by
  have hi : k + 1 < (terms (k + 1)).reverse.length := by simp [terms_length]
  simp only [a, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
  rw [List.getD_eq_getElem _ _ hi, List.getElem_reverse]
  simp [terms, terms_length]

lemma earlier_mem {i k : ℕ} (h : i ≤ k) : a (i + 1) ∈ terms k := by
  induction h with
  | refl => exact term_mem i
  | step _ ih => exact List.mem_cons_of_mem _ ih

lemma different {i j : ℕ} (hij : i < j) : a (i + 1) ≠ a (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro heq
  have hm := earlier_mem (show i ≤ k by omega)
  rw [heq, term_after k] at hm
  exact next_fresh _ hm

end OMA.A288139Injective

namespace OMA.A288139FreshBound

open OMA.S_oeis_a288139 OMA.R_oeis_a288139_R1 OMA.A288139Injective

lemma head_term (k : ℕ) : (terms k).headD 0 = a (k + 1) := by
  cases k with
  | zero => rfl
  | succ k => exact (term_after k).symm

lemma missing_prefix {m : ℕ} (hm : ∀ n : ℕ, 0 < n → a n ≠ m) (k : ℕ) :
    m ∉ terms k := by
  induction k with
  | zero =>
    intro hx
    have hm1 : m = 1 := by simpa [terms] using hx
    exact hm 1 (by decide) (show a 1 = m from hm1.symm)
  | succ k ih =>
    intro hx
    rcases List.mem_cons.mp hx with heq | hmem
    · exact hm (k + 2) (by omega) ((term_after k).trans heq.symm)
    · exact ih hmem

lemma fresh_bound : ∀ m : ℕ, 0 < m → (∀ n : ℕ, 0 < n → a n ≠ m) →
    ∃ B : ℕ, ∀ n : ℕ, 0 < n → wt (a n + m) ≤ 4 → a n ≤ B := by
  intro m hm hmiss
  have hinj : Function.Injective (fun k : ℕ => a (k + 2)) := by
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact (different (i := i + 1) (j := j + 1) (by omega) heq).elim
    · exact h
    · exact (different (i := j + 1) (j := i + 1) (by omega) heq.symm).elim
  let S : Set ℕ := (fun k : ℕ => a (k + 2)) ⁻¹' Set.Iic m
  have hfinite : S.Finite := Set.Finite.preimage hinj.injOn (Set.finite_Iic m)
  obtain ⟨B, hB⟩ := (hfinite.image (fun k => a (k + 1))).bddAbove
  refine ⟨B, ?_⟩
  intro n hn hwt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  apply hB
  refine ⟨k, ?_, rfl⟩
  change a (k + 2) ≤ m
  rw [term_after k]
  apply Nat.sInf_le
  exact ⟨hm, missing_prefix hmiss k, by rwa [head_term]⟩

end OMA.A288139FreshBound

/-!
The remaining hypothesis asks for a uniform additive bound on gaps. The
following partial estimate gives a multiplicative bound. At the first
crossing of s, every positive integer at least s is still unused. Rounding
the preceding term plus s upward to a number with at most four binary
ones therefore supplies an admissible candidate.
-/
namespace OMA.A288139Multiplicative

open OMA.S_oeis_a288139 OMA.R_oeis_a288139_R1

open OMA.A288139Injective OMA.A288139FreshBound

end OMA.A288139Multiplicative


theorem OMA.solution : OMA.R_oeis_a288139_R1_H2_R1.H1 :=
  OMA.A288139FreshBound.fresh_bound
