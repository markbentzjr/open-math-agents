import OMAReductions.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1
import Mathlib

-- Step Erdos218.erdos_218.variants.infinite_equal_prime_gap.R1.H1: hypothesis H1 of reduction Erdos218.erdos_218.variants.infinite_equal_prime_gap.R1
-- Credit: @ehsanmok

namespace OMA.Erdos218H1

theorem cnt_step (p q : ℕ) (hp : p.Prime) (hpq : p < q)
    (hno : ∀ m : ℕ, p < m → m < q → ¬ m.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have key : ∀ k : ℕ, p + (k + 1) ≤ q → Nat.count Nat.Prime (p + (k + 1)) = Nat.count Nat.Prime p + 1 := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.count_succ, if_pos hp]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : ¬ (p + (k + 1)).Prime := hno _ (by omega) (by omega)
      rw [show p + (k + 1 + 1) = (p + (k + 1)) + 1 by omega, Nat.count_succ, if_neg h2, h1]
  have := key (q - p - 1) (by omega)
  rwa [show p + (q - p - 1 + 1) = q by omega] at this

end OMA.Erdos218H1

theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1.H1 := by
  unfold OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1.H1
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, d, hN, hd, hp, hq, hr, h1, h2⟩ := h (Nat.nth Nat.Prime (a + 1))
  have c1 := OMA.Erdos218H1.cnt_step p (p + 2 * d) hp (by omega) h1
  have c2 := OMA.Erdos218H1.cnt_step (p + 2 * d) (p + 4 * d) hq (by omega) h2
  have e0 : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have e1 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = p + 2 * d := by
    rw [← c1]; exact Nat.nth_count hq
  have e2 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1 + 1) = p + 4 * d := by
    rw [← c1, ← c2]; exact Nat.nth_count hr
  refine ⟨Nat.count Nat.Prime p, ?_, ?_⟩
  · show primeGap _ = primeGap _
    unfold primeGap
    rw [e0, e1, e2]
    omega
  · have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime (a + 1)) = a + 1 :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (a + 1)
    have hm := Nat.count_monotone Nat.Prime hN
    omega
