import OMAStatements.S_oeis_a128440
import Mathlib

/-!
OEIS A128440: rows 2n - 1 and 2n of the array floor(k φ^n) are disjoint.

Write α = φ^(2n-1), β = φ^(2n) = α φ, a = F(2n) and b = F(2n-1), so that φ a + b = β.
If floor(j α) = floor(k β) = m, then m ≤ j α < m + 1 and m ≤ k β < m + 1, and
  (a j + b k) β = a φ (j α) + b (k β)
lies in [m β, (m + 1) β). Hence the integer a j + b k equals m, which forces k β = m,
contradicting the irrationality of β = φ F(2n) + F(2n-1).
-/

namespace OMA.A128440

lemma core (φ α a b x y M : ℝ) (hφ : 0 < φ) (hα : 0 < α) (ha : 0 < a) (hb : 0 < b)
    (hx1 : M ≤ x * α) (hx2 : x * α < M + 1) (hy1 : M ≤ y * (α * φ)) (hy2 : y * (α * φ) < M + 1)
    (hid : φ * a + b = α * φ) :
    M ≤ a * x + b * y ∧ a * x + b * y < M + 1 ∧ (a * x + b * y = M → y * (α * φ) = M) := by
  have hβpos : 0 < α * φ := mul_pos hα hφ
  have e : (a * x + b * y - M) * (α * φ) = a * φ * (x * α - M) + b * (y * (α * φ) - M) := by
    linear_combination M * hid
  have t1 : 0 ≤ a * φ * (x * α - M) := mul_nonneg (mul_pos ha hφ).le (sub_nonneg.mpr hx1)
  have t2 : 0 ≤ b * (y * (α * φ) - M) := mul_nonneg hb.le (sub_nonneg.mpr hy1)
  have e' : (M + 1 - (a * x + b * y)) * (α * φ) =
      a * φ * (M + 1 - x * α) + b * (M + 1 - y * (α * φ)) := by
    linear_combination (-(M + 1)) * hid
  have t3 : 0 < a * φ * (M + 1 - x * α) := mul_pos (mul_pos ha hφ) (sub_pos.mpr hx2)
  have t4 : 0 < b * (M + 1 - y * (α * φ)) := mul_pos hb (sub_pos.mpr hy2)
  refine ⟨?_, ?_, ?_⟩
  · have h : 0 ≤ (a * x + b * y - M) * (α * φ) := by rw [e]; exact add_nonneg t1 t2
    have h' := nonneg_of_mul_nonneg_left h hβpos
    linarith
  · have h : 0 < (M + 1 - (a * x + b * y)) * (α * φ) := by rw [e']; exact add_pos t3 t4
    have h' := pos_of_mul_pos_left h hβpos.le
    linarith
  · intro heq
    rw [heq, sub_self, zero_mul] at e
    have h2 : b * (y * (α * φ) - M) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hb.ne'
    · linarith

end OMA.A128440

open Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a128440.main := by
  intro n hn j k hj hk heq
  obtain ⟨t, ht⟩ : ∃ t, 2 * n = t + 2 := ⟨2 * n - 2, by omega⟩
  have e1 : 2 * n - 1 = t + 1 := by omega
  unfold OMA.S_oeis_a128440.T at heq
  rw [e1, ht] at heq
  have hφ : (0 : ℝ) < goldenRatio := goldenRatio_pos
  have hfib := goldenRatio_mul_fib_succ_add_fib (t + 1)
  have hpow : goldenRatio ^ (t + 1 + 1) = goldenRatio ^ (t + 1) * goldenRatio := pow_succ _ _
  have hβ : goldenRatio ^ (t + 2) = goldenRatio ^ (t + 1) * goldenRatio := hpow
  have hαpos : (0 : ℝ) < goldenRatio ^ (t + 1) := pow_pos hφ _
  have hapos : (0 : ℝ) < (Nat.fib (t + 1 + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hbpos : (0 : ℝ) < (Nat.fib (t + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have h1 := Int.floor_eq_iff.mp heq
  have h2 := Int.floor_eq_iff.mp (rfl : ⌊(k : ℝ) * goldenRatio ^ (t + 2)⌋ = _)
  rw [hβ] at h1 h2
  rw [hpow] at hfib
  obtain ⟨c1, c2, c3⟩ := OMA.A128440.core goldenRatio (goldenRatio ^ (t + 1))
    (Nat.fib (t + 1 + 1) : ℝ) (Nat.fib (t + 1) : ℝ) (j : ℝ) (k : ℝ)
    ((⌊(k : ℝ) * (goldenRatio ^ (t + 1) * goldenRatio)⌋ : ℤ) : ℝ)
    hφ hαpos hapos hbpos h1.1 h1.2 h2.1 h2.2 hfib
  have hN : (((Nat.fib (t + 1 + 1) * j + Nat.fib (t + 1) * k : ℕ) : ℤ) : ℝ) =
      (Nat.fib (t + 1 + 1) : ℝ) * (j : ℝ) + (Nat.fib (t + 1) : ℝ) * (k : ℝ) := by
    push_cast
    ring
  rw [← hN] at c1 c2 c3
  have d1 : ⌊(k : ℝ) * (goldenRatio ^ (t + 1) * goldenRatio)⌋ ≤
      ((Nat.fib (t + 1 + 1) * j + Nat.fib (t + 1) * k : ℕ) : ℤ) := by exact_mod_cast c1
  have d2 : ((Nat.fib (t + 1 + 1) * j + Nat.fib (t + 1) * k : ℕ) : ℤ) <
      ⌊(k : ℝ) * (goldenRatio ^ (t + 1) * goldenRatio)⌋ + 1 := by exact_mod_cast c2
  have d3 : ((Nat.fib (t + 1 + 1) * j + Nat.fib (t + 1) * k : ℕ) : ℤ) =
      ⌊(k : ℝ) * (goldenRatio ^ (t + 1) * goldenRatio)⌋ := by omega
  have hkβ := c3 (by exact_mod_cast d3)
  have hirr : Irrational (goldenRatio ^ (t + 1) * goldenRatio) := by
    rw [← hfib]
    exact (goldenRatio_irrational.mul_natCast (Nat.fib_pos.mpr (by omega)).ne').add_natCast _
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact this.ne'
  have hne := (irrational_iff_ne_rational _).mp hirr
    ⌊(k : ℝ) * (goldenRatio ^ (t + 1) * goldenRatio)⌋ (k : ℤ) (by exact_mod_cast (by omega : k ≠ 0))
  apply hne
  rw [eq_div_iff (by exact_mod_cast hk0)]
  push_cast
  linarith
