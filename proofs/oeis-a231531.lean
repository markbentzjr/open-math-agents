import OMAStatements.S_oeis_a231531
import Mathlib

/-!
# OEIS A231531: every prime divides the imaginary part of prod_{k=1..n} (k + i) for some n >= 1

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. For p = 2 take n = 3: a(3) = 10. For odd p take n = p - 1 and pair the factor k with the factor p -
k (1 <= k <= (p-1)/2): (k + i)(p - k + i) = k(p-k) - 1 + p*i, whose imaginary part is p. The
Gaussian integers whose imaginary part is divisible by p form a subring, so the whole product has
imaginary part divisible by p.
-/

open OMA.S_oeis_a231531

namespace OMA.A231531Proof

def factor (k : ℕ) : GaussianInt := ⟨(k : ℤ), 1⟩

lemma im_dvd_prod (d : ℤ) (s : Finset ℕ) (f : ℕ → GaussianInt)
    (hf : ∀ k ∈ s, d ∣ (f k).im) : d ∣ (∏ k ∈ s, f k).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Zsqrtd.im_mul]
      exact dvd_add
        (dvd_mul_of_dvd_right (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))) _)
        (dvd_mul_of_dvd_left (hf k (Finset.mem_insert_self k s)) _)

lemma paired_product (h : ℕ) :
    (∏ k ∈ Finset.Icc 1 (2 * h), factor k) =
      ∏ k ∈ Finset.Icc 1 h, factor k * factor (2 * h + 1 - k) := by
  have hsplit : Finset.Icc 1 (2 * h) =
      Finset.Icc 1 h ∪ Finset.Icc (h + 1) (2 * h) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (2 * h)) := by
    apply Finset.disjoint_left.mpr
    intro k hk hl
    simp only [Finset.mem_Icc] at hk hl
    omega
  have hreflect : (∏ k ∈ Finset.Icc (h + 1) (2 * h), factor k) =
      ∏ k ∈ Finset.Icc 1 h, factor (2 * h + 1 - k) := by
    apply Finset.prod_bij (fun k _ => 2 * h + 1 - k)
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk l hl heq
      simp only [Finset.mem_Icc] at hk hl
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨2 * h + 1 - k, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        omega
      · omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      congr 1
      omega
  rw [hsplit, Finset.prod_union hdisj, hreflect, Finset.prod_mul_distrib]

lemma odd_modulus (h : ℕ) : ((2 * h + 1 : ℕ) : ℤ) ∣ a (2 * h) := by
  unfold a
  change ((2 * h + 1 : ℕ) : ℤ) ∣ (∏ k ∈ Finset.Icc 1 (2 * h), factor k).im
  rw [paired_product]
  apply im_dvd_prod
  intro k hk
  have hk' : k ≤ 2 * h + 1 := by
    simp only [Finset.mem_Icc] at hk
    omega
  have him : (factor k * factor (2 * h + 1 - k)).im = ((2 * h + 1 : ℕ) : ℤ) := by
    simp only [Zsqrtd.im_mul, factor, Nat.cast_sub hk', mul_one, one_mul]
    ring
  rw [him]

end OMA.A231531Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a231531.main := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨h, rfl⟩
  · exact ⟨3, by decide, by decide⟩
  · refine ⟨2 * h, ?_, OMA.A231531Proof.odd_modulus h⟩
    have := hp.two_le
    omega
