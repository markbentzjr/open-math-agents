import OMAReductions.R_Erdos208_erdos_208_parts_i_R1

namespace Erdos208Bridge

open Erdos208.erdos208

lemma sqf_infinite : (setOf Squarefree : Set ℕ).Infinite :=
  Nat.infinite_setOf_prime.mono (fun _ hp => (Nat.Prime.prime hp).squarefree)

lemma s_strictMono : StrictMono s := Nat.nth_strictMono sqf_infinite

lemma next_le {n y : ℕ} (hy : Squarefree y) (hlt : s n < y) : s (n + 1) ≤ y := by
  have hy' : Nat.nth Squarefree (Nat.count Squarefree y) = y := Nat.nth_count hy
  have h1 : n < Nat.count Squarefree y := by
    have : s n < s (Nat.count Squarefree y) := by
      unfold s
      rw [hy']
      exact hlt
    exact s_strictMono.lt_iff_lt.mp this
  have h2 : s (n + 1) ≤ s (Nat.count Squarefree y) := s_strictMono.monotone h1
  unfold s at h2
  rwa [hy'] at h2

end Erdos208Bridge

open Filter Real Erdos208.erdos208 in
theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1.H1 := by
  intro h ε hε
  set k : ℕ := ⌈1 / ε⌉₊ + 1 with hkdef
  have hk1 : 1 ≤ k := Nat.le_add_left _ _
  have hk0 : k ≠ 0 := by omega
  have hkε : ((k : ℝ))⁻¹ ≤ ε := by
    apply inv_le_of_inv_le₀ hε
    have h1 := Nat.le_ceil (1 / ε)
    have h2 : ((⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by
      rw [hkdef]; push_cast; linarith
    rw [← one_div]
    linarith
  obtain ⟨N, hN⟩ := h k hk1
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hsn : n ≤ s n := Erdos208Bridge.s_strictMono.id_le n
  have hsN : N ≤ s n := le_trans (le_trans (le_max_left _ _) hn) hsn
  have hs1 : 1 ≤ s n := le_trans (le_trans (le_max_right _ _) hn) hsn
  obtain ⟨y, hxy, hy, hpow⟩ := hN (s n) hsN
  have hnext := Erdos208Bridge.next_le hy hxy
  have hmono : s n ≤ s (n + 1) := Erdos208Bridge.s_strictMono.monotone (Nat.le_succ n)
  set g : ℕ := s (n + 1) - s n with hg
  have hgy : g ≤ y - s n := by omega
  have hgk : g ^ k ≤ s n := le_trans (Nat.pow_le_pow_left hgy k) hpow
  have hgap : ((s (n + 1) : ℝ) - (s n : ℝ)) = (g : ℝ) := by
    rw [hg, Nat.cast_sub hmono]
  have hx1 : (1 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hs1
  have hgkr : ((g : ℝ)) ^ k ≤ (s n : ℝ) := by exact_mod_cast hgk
  have hroot : (g : ℝ) ≤ (s n : ℝ) ^ ((k : ℝ)⁻¹) := by
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
    calc (g : ℝ) = ((g : ℝ) ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hg0 hk0).symm
      _ ≤ (s n : ℝ) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hg0 _) hgkr (by positivity)
  have hexp : (s n : ℝ) ^ ((k : ℝ)⁻¹) ≤ (s n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hx1 hkε
  rw [hgap, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact le_trans hroot hexp
