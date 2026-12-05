import OMAStatements.S_oeis_a318712
import Mathlib

/-!
Proof of the formula a(n) = A225184(n+1) + 1 of OEIS A318712.

For a deck of k = m * s cards the shuffle sends position x < k - 1 to x * m mod (k - 1)
(and fixes position k - 1), so the cycle of position 1 is the orbit of 1 under multiplication
by m modulo k - 1. Its length is k - 2 exactly when m has order k - 2 modulo k - 1; by Lucas'
primality test k - 1 is then prime and m is a primitive root dividing (k - 1) + 1. Conversely
a primitive root r of a prime p >= 3 dividing p + 1 satisfies 2 <= r < p + 1. So k is a term
iff k >= 4 and k - 1 is in A225184, and since 2 is the only term of A225184 below 3 the
counts match with a shift of one.
-/

namespace OMA.A318712Proof

open OMA.S_oeis_a318712

theorem shuffle_eq (m s x : ℕ) (hx : x < m * s - 1) :
    shuffle m s x = x * m % (m * s - 1) := by
  unfold shuffle
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hx
    · exact h
  set a := x / s with ha
  set b := x % s with hb
  have hxab : x = s * a + b := (Nat.div_add_mod x s).symm
  have hbs : b < s := Nat.mod_lt x hs
  have hlt : s * a + b + 1 < m * s := by omega
  have hbound : b * m + a < m * s - 1 := by
    suffices h : b * m + a + 2 ≤ m * s by omega
    have ham : a < m := by
      have : s * a < s * m := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
    rcases Nat.lt_or_ge (b + 1) s with h1 | h1
    · have h2 : (b + 2) * m ≤ s * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    · have hb1 : b + 1 = s := by omega
      have hbm : (b + 1) * m = s * m := by rw [hb1]
      have ham2 : a + 1 < m := by
        have : s * (a + 1) < s * m := by rw [← hb1] at hlt ⊢; nlinarith
        exact Nat.lt_of_mul_lt_mul_left this
      nlinarith
  have hxm : x * m = (b * m + a) + (m * s - 1) * a := by
    have hk : m * s - 1 + 1 = m * s := by
      have : 0 < m * s := by omega
      omega
    have : x * m = (s * a + b) * m := by rw [← hxab]
    rw [this]
    have e : (m * s - 1) * a + a = m * s * a := by
      calc (m * s - 1) * a + a = (m * s - 1 + 1) * a := by ring
        _ = m * s * a := by rw [hk]
    nlinarith [e]
  rw [hxm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]

theorem iterate_eq (m s : ℕ) (hk : 3 ≤ m * s) :
    ∀ t, (shuffle m s)^[t] 1 = m ^ t % (m * s - 1) := by
  intro t
  induction t with
  | zero => simp; rw [Nat.mod_eq_of_lt (by omega)]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, shuffle_eq m s _ (Nat.mod_lt _ (by omega)),
      Nat.mod_mul_mod, pow_succ]

/-- The order condition on m modulo n. -/
def ordCond (m n : ℕ) : Prop :=
  m ^ (n - 1) % n = 1 ∧ ∀ t ∈ Finset.Ico 1 (n - 1), m ^ t % n ≠ 1

theorem prime_of_ordCond (m n : ℕ) (hn : 2 ≤ n) (h : ordCond m n) : n.Prime := by
  obtain ⟨h1, h2⟩ := h
  have cast1 : ∀ e : ℕ, m ^ e % n = 1 → (m : ZMod n) ^ e = 1 := by
    intro e he
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, he, Nat.cast_one]
  have cast2 : ∀ e : ℕ, (m : ZMod n) ^ e = 1 → m ^ e % n = 1 := by
    intro e he
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at he
    rw [he, Nat.mod_eq_of_lt (by omega)]
  apply lucas_primality n (m : ZMod n) (cast1 _ h1)
  intro q hq hqd he
  have hq2 := hq.two_le
  have hpos : 0 < n - 1 := by omega
  have hqle : q ≤ n - 1 := Nat.le_of_dvd hpos hqd
  have hlo : 1 ≤ (n - 1) / q := (Nat.one_le_div_iff hq.pos).2 hqle
  have hhi : (n - 1) / q < n - 1 := Nat.div_lt_self hpos (by omega)
  exact h2 _ (Finset.mem_Ico.2 ⟨hlo, hhi⟩) (cast2 _ he)

theorem isTerm_iff (k : ℕ) : isTerm k ↔ 4 ≤ k ∧ isA225184 (k - 1) := by
  constructor
  · rintro ⟨m, hm, hm2, hmk, hit, hne⟩
    have hk0 : k ≠ 0 := (Nat.mem_divisors.1 hm).2
    obtain ⟨s, rfl⟩ := (Nat.mem_divisors.1 hm).1
    have hs2 : 2 ≤ s := by
      by_contra hc
      push Not at hc
      interval_cases s <;> simp_all
    have hk4 : 4 ≤ m * s := by nlinarith
    have hdiv : m * s / m = s := Nat.mul_div_cancel_left s (by omega)
    rw [hdiv] at hit hne
    have it := iterate_eq m s (by omega)
    rw [it] at hit
    have hoc : ordCond m (m * s - 1) := by
      refine ⟨?_, ?_⟩
      · have : m * s - 1 - 1 = m * s - 2 := by omega
        rw [this]; exact hit
      · intro t ht
        have : m * s - 1 - 1 = m * s - 2 := by omega
        rw [this] at ht
        have := hne t ht
        rwa [it] at this
    refine ⟨hk4, prime_of_ordCond m _ (by omega) hoc, m, ?_, hoc.1, hoc.2⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    have : m * s - 1 + 1 = m * s := by omega
    rw [this]
    exact dvd_mul_right m s
  · rintro ⟨hk4, hp, r, hr, h1, h2⟩
    have hk' : k - 1 + 1 = k := by omega
    rw [hk'] at hr
    have hrd := (Nat.mem_divisors.1 hr).1
    have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hrd (by omega)
    have hrk : r ≤ k := Nat.le_of_dvd (by omega) hrd
    have hlt : 1 < k - 1 - 1 := by omega
    have hr1 : r ≠ 1 := by
      rintro rfl
      exact h2 1 (Finset.mem_Ico.2 ⟨le_refl 1, hlt⟩) (by rw [one_pow]; exact Nat.mod_eq_of_lt (by omega))
    have hrk' : r ≠ k := by
      rintro rfl
      apply h2 1 (Finset.mem_Ico.2 ⟨le_refl 1, hlt⟩)
      rw [pow_one]
      have h := Nat.add_mod_right 1 (r - 1)
      rw [show 1 + (r - 1) = r by omega, Nat.mod_eq_of_lt (by omega : 1 < r - 1)] at h
      exact h
    obtain ⟨s, hs⟩ := hrd
    have hs2 : 2 ≤ s := by
      by_contra hc
      push Not at hc
      interval_cases s <;> omega
    refine ⟨r, Nat.mem_divisors.2 ⟨⟨s, hs⟩, by omega⟩, by omega, by omega, ?_, ?_⟩
    · have hdiv : k / r = s := by rw [hs]; exact Nat.mul_div_cancel_left s hr0
      rw [hdiv]
      have it := iterate_eq r s (by rw [← hs]; omega)
      rw [it, ← hs]
      have : k - 2 = k - 1 - 1 := by omega
      rw [this]; exact h1
    · have hdiv : k / r = s := by rw [hs]; exact Nat.mul_div_cancel_left s hr0
      rw [hdiv]
      intro t ht
      have it := iterate_eq r s (by rw [← hs]; omega)
      rw [it, ← hs]
      apply h2 t
      have : k - 2 = k - 1 - 1 := by omega
      rwa [this] at ht

theorem count_eq : ∀ k, 4 ≤ k → Nat.count isA225184 (k - 1) = Nat.count isTerm k + 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have e : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [e, Nat.count_succ, Nat.count_succ, ih]
    have hiff : isTerm k ↔ isA225184 (k - 1) := by
      rw [isTerm_iff]; exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
    by_cases h : isTerm k
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

end OMA.A318712Proof

open OMA.S_oeis_a318712 OMA.A318712Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a318712.main := by
  intro n hn k
  constructor
  · rintro ⟨hk, hc⟩
    obtain ⟨hk4, hA⟩ := (isTerm_iff k).1 hk
    refine ⟨k - 1, by omega, hA, ?_⟩
    rw [count_eq k hk4]
    omega
  · rintro ⟨p, rfl, hp, hc⟩
    have hp2 := hp.1.two_le
    have hp3 : 3 ≤ p := by
      by_contra h
      have : p = 2 := by omega
      subst this
      have : Nat.count isA225184 2 = 0 := by decide
      omega
    have hk : isTerm (p + 1) := (isTerm_iff _).2 ⟨by omega, by simpa using hp⟩
    refine ⟨hk, ?_⟩
    have := count_eq (p + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    omega
