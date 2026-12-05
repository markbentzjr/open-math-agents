import OMAStatements.S_oeis_a260119
import Mathlib

open OMA.S_oeis_a260119 in
theorem OMA.solution : type_of% @OMA.S_oeis_a260119.main := by
  intro n hn
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hne : (2 ^ n - 1) ∈ {k : ℕ | 0 < k ∧ Nat.Coprime (2 ^ n - 1) (k ^ n - 1)} := by
    refine ⟨by omega, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : 1 ≤ (2 ^ n - 1) ^ n := Nat.one_le_pow _ _ (by omega)
    have hd : (2 ^ n - 1) ∣ (2 ^ n - 1) ^ n := by
      rw [hm, pow_succ (2 ^ (m + 1) - 1) m]
      exact dvd_mul_left _ _
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg : Nat.gcd (2 ^ n - 1) ((2 ^ n - 1) ^ n - 1) ∣ 1 := by
      have e1 := Nat.gcd_dvd_left (2 ^ n - 1) ((2 ^ n - 1) ^ n - 1)
      have e2 := Nat.gcd_dvd_right (2 ^ n - 1) ((2 ^ n - 1) ^ n - 1)
      have e3 := (Nat.dvd_sub (e1.trans hd) e2)
      rwa [Nat.sub_sub_self h1] at e3
    exact Nat.dvd_one.mp hg
  have hk := Nat.sInf_mem ⟨_, hne⟩
  have hmin : ∀ j, j ∈ {k : ℕ | 0 < k ∧ Nat.Coprime (2 ^ n - 1) (k ^ n - 1)} → a n ≤ j :=
    fun j hj => Nat.sInf_le hj
  change a n ∈ _ at hk
  generalize a n = k at hk hmin ⊢
  by_contra hodd
  obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp hodd
  obtain ⟨hpos, hco⟩ := hk
  have hj : 0 < j := by omega
  have hmem : j ∈ {k : ℕ | 0 < k ∧ Nat.Coprime (2 ^ n - 1) (k ^ n - 1)} := by
    refine ⟨hj, ?_⟩
    obtain ⟨u, hu⟩ : ∃ u, 2 ^ n = u + 1 := ⟨2 ^ n - 1, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, j ^ n = v + 1 := ⟨j ^ n - 1, by have := Nat.one_le_pow n j hj; omega⟩
    have e : (j + j) ^ n - 1 = v + u * (v + 1) := by
      rw [← two_mul, mul_pow, hu, hv]
      have : (u + 1) * (v + 1) = v + u * (v + 1) + 1 := by ring
      omega
    rw [e, hu] at hco
    rw [hu, hv]
    simp only [Nat.add_sub_cancel] at hco ⊢
    exact Nat.Coprime.coprime_dvd_right (dvd_refl _) ((Nat.coprime_add_mul_left_right u v (v + 1)).mp hco)
  have := hmin j hmem
  omega
