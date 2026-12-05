import OMAStatements.S_oeis_a383166
import Mathlib

/-!
# OEIS A383166: a(n) = sum_k 2^(n-k) Stirling2(n,k) Stirling1(k,3) is eventually periodic modulo every positive integer

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Write c(k,j) for the unsigned Stirling numbers of the first kind, c(k+1,j) = k*c(k,j) + c(k,j-1).
(1) m divides c(k,j) for k >= j*m + 1, j = 1, 2, 3: c(k,1) = (k-1)!, and if m divides c(k,j-1) for
all k >= K then c(k+1,j) = k*c(k,j) mod m for k >= K, so c(K+m,j) is a multiple of the product
K(K+1)...(K+m-1) of m consecutive integers, which m divides, and divisibility persists. (2) So
modulo m only the terms k <= 3m of the sum matter. For fixed k put b_k(n) = 2^(n-k)*Stirling2(n,k)
for n >= k; the recurrence Stirling2(n+1,k) = k*Stirling2(n,k) + Stirling2(n,k-1) gives b_k(n+1) =
2k*b_k(n) + b_(k-1)(n). (3) Hence for n >= 3m the vector (b_0(n), ..., b_(3m)(n)) mod m is obtained
from the previous one by a fixed map of the finite set (Z/m)^(3m+1); a sequence of iterates in a
finite set is eventually periodic, and a(n) mod m is a fixed linear combination of the coordinates.
-/

open OMA.S_oeis_a383166

namespace OMA.A383166Proof

-- A multiple of the modulus resets each column after the preceding column vanishes.
lemma first_eventually_zero (m : ℕ) (hm : 0 < m) :
    ∀ j : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (Nat.stirlingFirst k j : ZMod m) = 0 := by
  intro j
  induction j with
  | zero =>
      refine ⟨1, ?_⟩
      intro k hk
      cases k with
      | zero => omega
      | succ k => simp
  | succ j ih =>
      obtain ⟨K, hK⟩ := ih
      have hbound : K ≤ m * K := by nlinarith
      refine ⟨m * K + 1, ?_⟩
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
          simp [Nat.stirlingFirst_succ_succ, Nat.cast_mul, hK (m * K) hbound]
      | succ k hk ih =>
          simp [Nat.stirlingFirst_succ_succ, ih, hK k (by omega)]

def b (m n k : ℕ) : ZMod m :=
  2 ^ (n - k) * (Nat.stirlingSecond n k : ZMod m)

lemma b_succ (m n k : ℕ) (hk : k + 1 ≤ n) :
    b m (n + 1) (k + 1) = 2 * (k + 1 : ℕ) * b m n (k + 1) + b m n k := by
  simp only [b, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [show n + 1 - (k + 1) = n - k by omega]
  have hp : (2 : ZMod m) ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
    rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]
    ring
  rw [hp]
  ring

def state (m K n : ℕ) : Fin K → ZMod m := fun k => b m n k

lemma state_next (m K n r : ℕ) (hn : K ≤ n) (hr : K ≤ r)
    (h : state m K n = state m K r) :
    state m K (n + 1) = state m K (r + 1) := by
  funext k
  obtain ⟨k, hk⟩ := k
  cases k with
  | zero => simp [state, b]
  | succ k =>
      change b m (n + 1) (k + 1) = b m (r + 1) (k + 1)
      rw [b_succ m n k (by omega), b_succ m r k (by omega)]
      have h₁ := congrFun h ⟨k + 1, hk⟩
      have h₀ := congrFun h ⟨k, by omega⟩
      change b m n (k + 1) = b m r (k + 1) at h₁
      change b m n k = b m r k at h₀
      rw [h₁, h₀]

-- Equal values in a finite deterministic sequence stay equal at every later offset.
lemma finite_cycle {α : Type*} [Finite α] (u : ℕ → α)
    (step : ∀ i j : ℕ, u i = u j → u (i + 1) = u (j + 1)) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → u (n + p) = u n := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite u
  have hex : ∃ i j : ℕ, i < j ∧ u i = u j := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hlt, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hex
  have hshift : ∀ t : ℕ, u (i + t) = u (j + t) := by
    intro t
    induction t with
    | zero => simpa using heq
    | succ t ih => simpa [Nat.add_assoc] using step (i + t) (j + t) ih
  refine ⟨i, j - i, by omega, ?_⟩
  intro n hn
  have ht := (hshift (n - i)).symm
  simpa only [show i + (n - i) = n by omega,
    show j + (n - i) = n + (j - i) by omega] using ht

lemma state_eventually_periodic (m K : ℕ) [NeZero m] :
    ∃ N p : ℕ, K ≤ N ∧ 0 < p ∧ ∀ n : ℕ, N ≤ n →
      state m K (n + p) = state m K n := by
  obtain ⟨N, p, hp, hperiod⟩ := finite_cycle (fun i => state m K (K + i)) (by
    intro i j h
    simpa only [Nat.add_assoc] using
      state_next m K (K + i) (K + j) (by omega) (by omega) h)
  refine ⟨K + N, p, by omega, hp, ?_⟩
  intro n hn
  have h := hperiod (n - K) (by omega)
  simpa only [show K + (n - K + p) = n + p by omega,
    show K + (n - K) = n by omega] using h

lemma cast_a (m K : ℕ)
    (hK : ∀ k : ℕ, K ≤ k → (Nat.stirlingFirst k 3 : ZMod m) = 0)
    (n : ℕ) (hn : K ≤ n) :
    (a n : ZMod m) = ∑ k ∈ Finset.range K,
      b m n k * ((-1) ^ (k + 3) * (Nat.stirlingFirst k 3 : ZMod m)) := by
  simp only [a, b, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_neg, Int.cast_natCast, Int.cast_one]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hkK
  have hbound : K ≤ k := by simpa only [Finset.mem_range, not_lt] using hkK
  simp [hK k hbound]

end OMA.A383166Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a383166.main := by
  intro m hm
  let : NeZero m := ⟨by omega⟩
  obtain ⟨K, hK⟩ := OMA.A383166Proof.first_eventually_zero m hm 3
  obtain ⟨N, p, hN, hp, hperiod⟩ := OMA.A383166Proof.state_eventually_periodic m K
  refine ⟨N, p, hp, ?_⟩
  intro n hn
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a (n + p) - a n) m).mp
  rw [Int.cast_sub, OMA.A383166Proof.cast_a m K hK (n + p) (by omega),
    OMA.A383166Proof.cast_a m K hK n (by omega), sub_eq_zero]
  apply Finset.sum_congr rfl
  intro k hk
  have h := congrFun (hperiod n hn) ⟨k, Finset.mem_range.mp hk⟩
  change OMA.A383166Proof.b m (n + p) k = OMA.A383166Proof.b m n k at h
  rw [h]
