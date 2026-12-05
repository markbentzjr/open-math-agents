import OMAStatements.S_oeis_a107667
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proof of Kurkov's conjecture for OEIS A107667

Extending `P(n, k, m)` by `0` outside `1 <= k <= n` as `Pm m n k`, we prove by induction
on `(n, k)` the first-return decomposition for all `2 <= n` and `1 <= k <= n`:

  `Pm m n k = Pm (m + 1) (n - 1) k +`
    `∑ s ∈ Icc 2 k, Pm (m + 1) (s - 1) (s - 1) * ((s + m) * Pm (m + s - 1) (n - s + 1) (k - s + 1))`.

Taking `k = n` yields the exact quadratic shift equation for
`T0 n k := if k <= n then (n + 1) * Pm k (n - k + 1) (n - k + 1) else 0`,
establishing `IsA107667 T0`. Strong induction on `(n, n - k)` shows `T0` is the unique
solution to `IsA107667`, and `Pm m n k = P n k m` on `1 <= k <= n` concludes the proof.
-/

namespace A107667Proof

open OMA.S_oeis_a107667

/-- Shifted Kurkov auxiliary array `P(n, k, m)` extended by `0` outside `1 <= k <= n`. -/
def Pm (m n k : ℕ) : ℤ :=
  if k = 0 ∨ n < k then 0
  else if k = 1 then 1
  else Pm m (n - 1) k + ((n + m : ℕ) : ℤ) * Pm m n (k - 1)
termination_by (n, k)
decreasing_by all_goals omega

lemma Pm_of_lt {m n k : ℕ} (h : n < k) : Pm m n k = 0 := by
  unfold Pm
  simp [h]

lemma Pm_one {m n : ℕ} (hn : 1 ≤ n) : Pm m n 1 = 1 := by
  unfold Pm
  have h : ¬ (n < 1) := by omega
  simp [h]

lemma Pm_rec {m n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    Pm m n k = Pm m (n - 1) k + ((n + m : ℕ) : ℤ) * Pm m n (k - 1) := by
  conv_lhs => unfold Pm
  have h1 : ¬ (k = 0 ∨ n < k) := by omega
  have h2 : k ≠ 1 := by omega
  simp [h1, h2]

lemma Pm_diag {m n : ℕ} (hn : 2 ≤ n) :
    Pm m n n = ((n + m : ℕ) : ℤ) * Pm m n (n - 1) := by
  rw [Pm_rec hn le_rfl, Pm_of_lt (by omega : n - 1 < n), zero_add]

lemma Pm_eq_P (m n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : Pm m n k = P n k m := by
  by_cases hk : k = 1
  · subst hk
    rw [Pm_one (by omega)]
    unfold P
    simp
  · have hk2 : 2 ≤ k := by omega
    by_cases hlt : k < n
    · rw [Pm_rec hk2 hkn]
      conv_rhs => unfold P
      have h1 : ¬ (k ≤ 1) := by omega
      simp only [h1, ↓reduceIte, hlt]
      rw [Pm_eq_P m (n - 1) k (by omega) (by omega),
          Pm_eq_P m n (k - 1) (by omega) (by omega)]
    · have hkn_eq : k = n := by omega
      subst hkn_eq
      rw [Pm_diag (by omega)]
      conv_rhs => unfold P
      have h1 : ¬ (k ≤ 1) := by omega
      simp only [h1, ↓reduceIte, lt_irrefl]
      rw [Pm_eq_P m k (k - 1) (by omega) (by omega)]
termination_by (n, k)
decreasing_by all_goals omega

/-- First-return decomposition for `Pm m n k`. -/
lemma Pm_decomp (n k m : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Pm m n k = Pm (m + 1) (n - 1) k +
      ∑ s ∈ Finset.Icc 2 k,
        Pm (m + 1) (s - 1) (s - 1) *
          (((s + m : ℕ) : ℤ) * Pm (m + s - 1) (n - s + 1) (k - s + 1)) := by
  by_cases hk : k = 1
  · subst hk
    rw [Pm_one (by omega), Pm_one (by omega)]
    have hempty : Finset.Icc 2 1 = ∅ := by simp
    rw [hempty, Finset.sum_empty, add_zero]
  · have hk2 : 2 ≤ k := by omega
    have hsplit : ∀ g : ℕ → ℤ,
        ∑ s ∈ Finset.Icc 2 k, g s = (∑ s ∈ Finset.Icc 2 (k - 1), g s) + g k := by
      intro g
      have hsub : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hsub]
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ (k - 1) + 1), ← hsub]
    by_cases hlt : k < n
    · rw [Pm_rec hk2 hkn]
      rw [Pm_decomp (n - 1) k m (by omega) hk1 (by omega)]
      rw [Pm_decomp n (k - 1) m hn (by omega) (by omega)]
      rw [hsplit, hsplit]
      rw [mul_add, Finset.mul_sum]
      have hhead : Pm (m + 1) (n - 1 - 1) k +
          ((n + m : ℕ) : ℤ) * Pm (m + 1) (n - 1) (k - 1) = Pm (m + 1) (n - 1) k := by
        rw [Pm_rec hk2 (by omega : k ≤ n - 1)]
        have hnm : (n - 1) + (m + 1) = n + m := by omega
        rw [hnm]
      have htop : Pm (m + k - 1) (n - 1 - k + 1) (k - k + 1) =
          Pm (m + k - 1) (n - k + 1) (k - k + 1) := by
        have hk0 : k - k + 1 = 1 := by omega
        rw [hk0, Pm_one (by omega), Pm_one (by omega)]
      have hsum :
          (∑ s ∈ Finset.Icc 2 (k - 1),
              Pm (m + 1) (s - 1) (s - 1) *
                (((s + m : ℕ) : ℤ) * Pm (m + s - 1) (n - 1 - s + 1) (k - s + 1))) +
            (∑ s ∈ Finset.Icc 2 (k - 1),
              ((n + m : ℕ) : ℤ) *
                (Pm (m + 1) (s - 1) (s - 1) *
                  (((s + m : ℕ) : ℤ) * Pm (m + s - 1) (n - s + 1) (k - 1 - s + 1)))) =
          ∑ s ∈ Finset.Icc 2 (k - 1),
            Pm (m + 1) (s - 1) (s - 1) *
              (((s + m : ℕ) : ℤ) * Pm (m + s - 1) (n - s + 1) (k - s + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' : 2 ≤ s ∧ s ≤ k - 1 := Finset.mem_Icc.mp hs
        have hrec := Pm_rec (m := m + s - 1) (n := n - s + 1) (k := k - s + 1)
          (by omega) (by omega)
        have h1 : (n - s + 1) - 1 = n - 1 - s + 1 := by omega
        have h2 : (k - s + 1) - 1 = k - 1 - s + 1 := by omega
        have h3 : (n - s + 1) + (m + s - 1) = n + m := by omega
        rw [h1, h2, h3] at hrec
        rw [hrec]
        ring
      rw [← hhead, ← htop, ← hsum]
      ring
    · have hkn_eq : k = n := by omega
      subst hkn_eq
      rw [Pm_diag hn]
      rw [Pm_decomp k (k - 1) m hn (by omega) (by omega)]
      rw [Pm_of_lt (by omega : k - 1 < k), zero_add]
      rw [hsplit, mul_add, Finset.mul_sum]
      have htop : ((k + m : ℕ) : ℤ) * Pm (m + 1) (k - 1) (k - 1) =
          Pm (m + 1) (k - 1) (k - 1) *
            (((k + m : ℕ) : ℤ) * Pm (m + k - 1) (k - k + 1) (k - k + 1)) := by
        have hk0 : k - k + 1 = 1 := by omega
        rw [hk0, Pm_one (by omega)]
        ring
      have hsum :
          ∑ s ∈ Finset.Icc 2 (k - 1),
            ((k + m : ℕ) : ℤ) *
              (Pm (m + 1) (s - 1) (s - 1) *
                (((s + m : ℕ) : ℤ) * Pm (m + s - 1) (k - s + 1) (k - 1 - s + 1))) =
          ∑ s ∈ Finset.Icc 2 (k - 1),
            Pm (m + 1) (s - 1) (s - 1) *
              (((s + m : ℕ) : ℤ) * Pm (m + s - 1) (k - s + 1) (k - s + 1)) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' : 2 ≤ s ∧ s ≤ k - 1 := Finset.mem_Icc.mp hs
        have hdiag := Pm_diag (m := m + s - 1) (n := k - s + 1) (by omega)
        have h1 : (k - s + 1) - 1 = k - 1 - s + 1 := by omega
        have h2 : (k - s + 1) + (m + s - 1) = k + m := by omega
        rw [h1, h2] at hdiag
        rw [hdiag]
        ring
      rw [hsum, htop, add_comm]
termination_by (n, k)
decreasing_by all_goals omega

/-- Explicit candidate triangle for OEIS A107667. -/
def T0 (n k : ℕ) : ℤ :=
  if k ≤ n then ((n : ℤ) + 1) * Pm k (n - k + 1) (n - k + 1) else 0

lemma T0_spec : IsA107667 T0 := by
  constructor
  · intro n k hlt
    simp [T0, Nat.not_le.mpr hlt]
  · intro n k hkn
    by_cases hnk : n = k
    · subst hnk
      have hzero : ∑ j ∈ Finset.range (n + 1), T0 n j * T0 j (n + 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < n + 1 := Finset.mem_range.mp hj
        simp [T0, Nat.not_le.mpr hjlt]
      rw [hzero]
      simp [T0, Pm_one (by omega : 1 ≤ 1)]
    · have hlt : k < n := by omega
      have hne : n ≠ k := hnk
      simp only [hne, ↓reduceIte, zero_add]
      have hsum_restrict :
          ∑ j ∈ Finset.range (n + 1), T0 n j * T0 j (k + 1) =
            ∑ j ∈ Finset.Icc (k + 1) n, T0 n j * T0 j (k + 1) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro j hj
          have hj' := Finset.mem_Icc.mp hj
          exact Finset.mem_range.mpr (by omega)
        · intro j hj hnot
          have hjlt : j < n + 1 := Finset.mem_range.mp hj
          have hjle : j < k + 1 := by
            by_contra hge
            exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          simp [T0, Nat.not_le.mpr hjle]
      rw [hsum_restrict]
      simp only [T0, hkn, ↓reduceIte]
      rw [Pm_decomp (n - k + 1) (n - k + 1) k (by omega) (by omega) le_rfl]
      rw [Pm_of_lt (by omega : n - k + 1 - 1 < n - k + 1), zero_add, Finset.mul_sum]
      refine Finset.sum_nbij (fun s => k + s - 1) ?_ ?_ ?_ ?_
      · intro s hs
        have hs' := Finset.mem_Icc.mp hs
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 := Finset.mem_Icc.mp hs₁
        have h2 := Finset.mem_Icc.mp hs₂
        dsimp only at heq
        omega
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        refine ⟨j - k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        dsimp only
        omega
      · intro s hs
        have hs' := Finset.mem_Icc.mp hs
        have hjle : k + s - 1 ≤ n := by omega
        have hkle : k + 1 ≤ k + s - 1 := by omega
        simp only [hjle, hkle, ↓reduceIte]
        have h1 : n - k + 1 - s + 1 = n - (k + s - 1) + 1 := by omega
        have h2 : k + s - 1 - (k + 1) + 1 = s - 1 := by omega
        have h3 : ((s + k : ℕ) : ℤ) = ((k + s - 1 : ℕ) : ℤ) + 1 := by omega
        rw [h1, h2, h3]
        ring

lemma T_unique {T : ℕ → ℕ → ℤ} (hT : IsA107667 T) : ∀ n k, T n k = T0 n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_row =>
    have hrow : ∀ d, d ≤ n → T n (n - d) = T0 n (n - d) := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih_col =>
        intro hd
        set k := n - d with hk_def
        have hkn : k ≤ n := by omega
        rw [hT.2 n k hkn, T0_spec.2 n k hkn]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n + 1 := Finset.mem_range.mp hj
        by_cases hjk : j < k + 1
        · rw [hT.1 j (k + 1) hjk, T0_spec.1 j (k + 1) hjk, mul_zero, mul_zero]
        · have hkj : k + 1 ≤ j := by omega
          have hnj : T n j = T0 n j := by
            have hd' : n - j < d := by omega
            have h := ih_col (n - j) hd' (by omega)
            have heq : n - (n - j) = j := by omega
            rwa [heq] at h
          have hjk1 : T j (k + 1) = T0 j (k + 1) := by
            by_cases hjn : j < n
            · exact ih_row j hjn (k + 1)
            · have heq_jn : j = n := by omega
              rw [heq_jn]
              have hd' : d - 1 < d := by omega
              have h := ih_col (d - 1) hd' (by omega)
              have heq_k : n - (d - 1) = k + 1 := by omega
              rwa [heq_k] at h
          rw [hnj, hjk1]
    intro k
    by_cases hkn : k ≤ n
    · have h := hrow (n - k) (by omega)
      have heq : n - (n - k) = k := by omega
      rwa [heq] at h
    · rw [hT.1 n k (by omega), T0_spec.1 n k (by omega)]

lemma T0_formula (n m : ℕ) :
    T0 (n + m) m = ((n : ℤ) + (m : ℤ) + 1) * P (n + 1) (n + 1) m := by
  have hle : m ≤ n + m := by omega
  simp only [T0, hle, ↓reduceIte]
  have hsub : n + m - m + 1 = n + 1 := by omega
  rw [hsub, Pm_eq_P m (n + 1) (n + 1) (by omega) le_rfl]
  push_cast
  ring

end A107667Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a107667.main := by
  exact ⟨⟨_, A107667Proof.T0_spec⟩, fun T hT n m => by
    rw [A107667Proof.T_unique hT]
    exact A107667Proof.T0_formula n m⟩
