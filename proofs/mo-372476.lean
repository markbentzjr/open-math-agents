import OMAStatements.S_mo_372476
import Mathlib

-- Counterexample m = 945, the smallest odd abundant number: f(945, 945) = -12645234000 < 0.
-- The divisor sums are replaced by `Nat.rec` loops, proved equal to `σ` and to the sums `aᵢ`,
-- and the final integer inequality is checked by kernel evaluation.

namespace OMA.P372476

open OMA.S_mo_372476

/-- `go n d = ∑_{e < d} (e + 1 if e + 1 ∣ n)`. -/
def go (n : ℕ) : ℕ → ℕ := fun d =>
  Nat.rec 0 (fun e acc => (if n % (e + 1) = 0 then e + 1 else 0) + acc) d

theorem go_eq (n d : ℕ) :
    go n d = ∑ e ∈ Finset.range d, (if n % (e + 1) = 0 then e + 1 else 0) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact add_comm _ _

theorem sigma_eq (n : ℕ) : ArithmeticFunction.sigma 1 n = go n n := by
  rw [ArithmeticFunction.sigma_one_apply, go_eq, Nat.divisors, Finset.sum_filter,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro e _
  rw [add_comm 1 e]
  simp only [Nat.dvd_iff_mod_eq_zero]

/-- `S n i m = ∑_{k=1}^{m} k^i σ(k) σ(n-k)` as a loop. -/
def S (n i : ℕ) : ℕ → ℕ := fun m =>
  Nat.rec 0 (fun k acc => acc + (k + 1) ^ i * go (k + 1) (k + 1) * go (n - (k + 1)) (n - (k + 1)))
    m

theorem S_eq (n i m : ℕ) :
    S n i m = ∑ k ∈ Finset.Icc 1 m,
      k ^ i * ArithmeticFunction.sigma 1 k * ArithmeticFunction.sigma 1 (n - k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, sigma_eq, sigma_eq]
    rfl

theorem a_eq (n i : ℕ) : a n i = S n i ((n - 1) / 2) := by
  rw [a, S_eq]

end OMA.P372476

open OMA.P372476 OMA.S_mo_372476 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372476.main) := by
  intro h
  have h1 := h 945 ⟨472, rfl⟩ (by norm_num)
  rw [f, a_eq, a_eq, a_eq] at h1
  revert h1
  set_option maxRecDepth 100000 in
  decide +kernel
