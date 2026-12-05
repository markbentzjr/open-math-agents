import OMAStatements.S_mo_107895
import Mathlib

open OMA.S_mo_107895

private def weighted {R : Type*} [CommRing R] (z w : ℕ → R) (xs : List ℕ) (k : ℕ) : R :=
  (xs.map fun x => w x * z x ^ k).sum

private theorem weighted_succ_sub {R : Type*} [CommRing R] (z w : ℕ → R)
    (a : R) (xs : List ℕ) (k : ℕ) :
    weighted z w xs (k + 1) - a * weighted z w xs k =
      weighted z (fun x => (z x - a) * w x) xs k := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    simp only [weighted, List.map_cons, List.sum_cons] at ih ⊢
    rw [pow_succ (z x)]
    linear_combination ih

private theorem weighted_vanish {R : Type*} [CommRing R] (z : ℕ → R) (xs : List ℕ) :
    ∀ w : ℕ → R,
      (∀ k < xs.length, weighted z w xs k = 0) → ∀ k, weighted z w xs k = 0 := by
  induction xs with
  | nil => intro w _ k; simp [weighted]
  | cons a xs ih =>
    intro w h
    let w' := fun x => (z x - z a) * w x
    have hstep (k : ℕ) :
        weighted z w (a :: xs) (k + 1) - z a * weighted z w (a :: xs) k =
          weighted z w' xs k := by
      simpa only [weighted, w', List.map_cons, List.sum_cons, sub_self, zero_mul, zero_add]
        using weighted_succ_sub z w (z a) (a :: xs) k
    have htail : ∀ k, weighted z w' xs k = 0 := by
      apply ih
      intro k hk
      have he := hstep k
      rw [h (k + 1) (by simp only [List.length_cons]; omega),
        h k (by simp only [List.length_cons]; omega), mul_zero, sub_zero] at he
      exact he.symm
    intro k
    induction k with
    | zero => exact h 0 (by simp)
    | succ k ihk => simpa only [ihk, htail k, mul_zero, sub_zero] using hstep k

theorem OMA.solution : type_of% @OMA.S_mo_107895.main := by
  intro n xs _ _ _
  constructor
  · intro h k hk
    exact h k (Finset.mem_Icc.mp hk).1
  · intro h
    let z : ℕ → ZMod n := fun x => x
    have hcast (k : ℕ) : weighted z z xs k = (powerSum xs (k + 1) : ZMod n) := by
      have hmap : (fun x : ℕ => (x : ZMod n) * (x : ZMod n) ^ k) =
          (Nat.cast : ℕ → ZMod n) ∘ (fun x => x ^ (k + 1)) := by
        funext x
        change (x : ZMod n) * (x : ZMod n) ^ k = ((x ^ (k + 1) : ℕ) : ZMod n)
        rw [Nat.cast_pow, pow_succ, mul_comm]
      simp only [weighted, z, powerSum, Nat.cast_list_sum, List.map_map, hmap]
    have hinitial (k : ℕ) (hk : k < xs.length) : weighted z z xs k = 0 := by
      rw [hcast, ZMod.natCast_eq_zero_iff]
      exact h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hall := weighted_vanish z xs z hinitial
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      exact (hcast k).symm.trans (hall k)
