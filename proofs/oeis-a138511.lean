import OMAStatements.S_oeis_a138511
import Mathlib

/-!
Proof of Karttunen's characterization.

`q + 1 ∈ S p q` (take `k = 0`), and no `r ≤ q` with `k = 0` works. For `k ≥ 1`, `r ∈ S p q`
forces `r ≤ r^k ≤ p` and then `q < r^(k+1) ≤ p^2`. So if `p^2 < q` the least element is `q + 1`.
Conversely, if `p < q ≤ p^2` then `q ≠ p^2` (as `q` is prime), so `q < p^2` and `r = p`, `k = 1`
gives `p ∈ S p q` with `p < q + 1`.
-/

namespace OMA.A138511Proof

open OMA.S_oeis_a138511

theorem mem_succ (p q : ℕ) (hp : 1 ≤ p) : q + 1 ∈ S p q := ⟨0, by simpa using hp, by simp⟩

theorem lower (p q : ℕ) (hpq : p ^ 2 < q) : ∀ r ∈ S p q, q + 1 ≤ r := by
  rintro r ⟨k, hk1, hk2⟩
  by_contra hlt
  push_neg at hlt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hk2; omega
  · -- r ≤ p
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hk2
    have hr1 : r ≤ p := le_trans (Nat.le_self_pow (by omega) r) hk1
    have : r ^ (k + 1) ≤ p ^ 2 := by
      calc r ^ (k + 1) = r ^ k * r := pow_succ r k
        _ ≤ p * p := Nat.mul_le_mul hk1 hr1
        _ = p ^ 2 := by ring
    omega

theorem sInf_eq (p q : ℕ) (hp : 1 ≤ p) (hpq : p ^ 2 < q) : sInf (S p q) = q + 1 :=
  le_antisymm (Nat.sInf_le (mem_succ p q hp)) (le_csInf ⟨_, mem_succ p q hp⟩ (lower p q hpq))

end OMA.A138511Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a138511.main := by
  intro m
  constructor
  · rintro ⟨p, q, hp, hq, hle, rfl, hpq⟩
    have hp2 := hp.two_le
    have hlt : p < q := by nlinarith
    exact ⟨p, q, hp, hq, hlt, rfl, OMA.A138511Proof.sInf_eq p q (by omega) hpq⟩
  · rintro ⟨p, q, hp, hq, hlt, rfl, hS⟩
    refine ⟨p, q, hp, hq, hlt.le, rfl, ?_⟩
    by_contra hcon
    push_neg at hcon
    have hp2 := hp.two_le
    have hne : q ≠ p ^ 2 := by
      rintro rfl
      rcases Nat.Prime.eq_one_or_self_of_dvd hq p (dvd_pow_self p two_ne_zero) with h1 | h1
      · omega
      · nlinarith
    have hq2 : q < p ^ 2 := lt_of_le_of_ne hcon hne
    have hmem : p ∈ OMA.S_oeis_a138511.S p q := ⟨1, by simp, by simpa using hq2⟩
    have := Nat.sInf_le hmem
    omega
