import OMAReductions.R_oeis_a395746_R1

/-!
# Proof of `oeis-a395746.R1.H1`: two-prime even-exponent Diophantine core

We show there are no odd primes `p < q` and positive integers `a, c, k, ℓ` satisfying
`p ^ (2 ^ k) + 1 = 2 * q ^ c` and `q ^ (2 ^ ℓ) + 1 = 2 * p ^ a`.
Letting `K = 2 ^ k` and `L = 2 ^ ℓ`, modular elimination modulo `p ^ min K a` gives
`p ^ (min K a) ∣ (2 ^ L * (-1) ^ c - 1)`, which forces `min K a = K` and `K < L` once
`p, q ≥ 5`. By symmetry `L < K`, contradiction.
-/

-- Credit: @Jakeybakeypants

namespace OMA.P_oeis_a395746_R1_H1

private lemma five_pow_gt (n : ℕ) (hn : 2 ≤ n) : 2 * 2 ^ n + 1 < 5 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h2 : 5 ^ (k + 1) = 5 * 5 ^ k := by ring
    omega

private lemma three_pow_gt (n : ℕ) (hn : 2 ≤ n) : 2 ^ n + 1 < 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h2 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    omega

private lemma key_bound {p q a c K L : ℕ} (hp5 : 5 ≤ p) (hq5 : 5 ≤ q)
    (hL2 : 2 ≤ L)
    (h1 : p ^ K + 1 = 2 * q ^ c) (h2 : q ^ L + 1 = 2 * p ^ a) :
    K < L := by
  set m := min K a
  have hmK : m ≤ K := min_le_left K a
  have hma : m ≤ a := min_le_right K a
  have h1_mod : ((2 : ℤ) * (q : ℤ) ^ c) ≡ 1 [ZMOD (p : ℤ) ^ m] := by
    rw [Int.modEq_iff_dvd]
    have hsub : (1 : ℤ) - (2 : ℤ) * (q : ℤ) ^ c = -((p : ℤ) ^ K) := by
      have hz : (p : ℤ) ^ K + 1 = 2 * (q : ℤ) ^ c := by exact_mod_cast h1
      linarith
    rw [hsub]
    exact dvd_neg.mpr (pow_dvd_pow (p : ℤ) hmK)
  have h1_pow : (2 : ℤ) ^ L * ((q : ℤ) ^ L) ^ c ≡ 1 [ZMOD (p : ℤ) ^ m] := by
    have hp := h1_mod.pow L
    rw [one_pow] at hp
    have hring : ((2 : ℤ) * (q : ℤ) ^ c) ^ L = (2 : ℤ) ^ L * ((q : ℤ) ^ L) ^ c := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm c L]
    rwa [hring] at hp
  have h2_mod : (q : ℤ) ^ L ≡ -1 [ZMOD (p : ℤ) ^ m] := by
    rw [Int.modEq_iff_dvd]
    have hsub : (-1 : ℤ) - (q : ℤ) ^ L = (-2 : ℤ) * (p : ℤ) ^ a := by
      have hz : (q : ℤ) ^ L + 1 = 2 * (p : ℤ) ^ a := by exact_mod_cast h2
      linarith
    rw [hsub]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hma) (-2)
  have h2_pow : (2 : ℤ) ^ L * ((q : ℤ) ^ L) ^ c ≡ (2 : ℤ) ^ L * (-1 : ℤ) ^ c [ZMOD (p : ℤ) ^ m] :=
    (h2_mod.pow c).mul_left ((2 : ℤ) ^ L)
  have hcomb : (2 : ℤ) ^ L * (-1 : ℤ) ^ c ≡ 1 [ZMOD (p : ℤ) ^ m] :=
    h2_pow.symm.trans h1_pow
  have hdvd : (p : ℤ) ^ m ∣ (1 - (2 : ℤ) ^ L * (-1 : ℤ) ^ c) := Int.modEq_iff_dvd.mp hcomb
  have h2L : (4 : ℤ) ≤ (2 : ℤ) ^ L := by
    have : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL2
    exact_mod_cast this
  have hpm_le : p ^ m ≤ 2 ^ L + 1 := by
    have hz : (p : ℤ) ^ m ≤ (2 : ℤ) ^ L + 1 := by
      rcases neg_one_pow_eq_or ℤ c with hc | hc
      · rw [hc, mul_one] at hdvd
        have hdvd' : (p : ℤ) ^ m ∣ ((2 : ℤ) ^ L - 1) := by
          have : (2 : ℤ) ^ L - 1 = -(1 - (2 : ℤ) ^ L) := by ring
          rw [this]; exact dvd_neg.mpr hdvd
        have hle := Int.le_of_dvd (by linarith) hdvd'
        linarith
      · rw [hc] at hdvd
        have hdvd' : (p : ℤ) ^ m ∣ ((2 : ℤ) ^ L + 1) := by
          have : (2 : ℤ) ^ L + 1 = 1 - (2 : ℤ) ^ L * -1 := by ring
          rw [this]; exact hdvd
        exact Int.le_of_dvd (by linarith) hdvd'
    exact_mod_cast hz
  have hm_eq : m = K := by
    by_contra hne
    have hma_eq : m = a := by omega
    rw [hma_eq] at hpm_le
    have hq_le : q ^ L ≤ 2 * 2 ^ L + 1 := by omega
    have hq_ge : 5 ^ L ≤ q ^ L := Nat.pow_le_pow_left hq5 L
    have h5 := five_pow_gt L hL2
    omega
  rw [hm_eq] at hpm_le
  by_contra hge
  have hLK : L ≤ K := by omega
  have h3_lt := three_pow_gt L hL2
  have h3_mono : 3 ^ L ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hLK
  have h3_p : 3 ^ K ≤ p ^ K := Nat.pow_le_pow_left (by omega) K
  omega

theorem H1_proof : OMA.R_oeis_a395746_R1.H1 := by
  intro p q a c k ℓ hp hq hp2 hpq ha hc hk hℓ hE1 hE2 _
  have hK2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simpa using this
  have hL2 : 2 ≤ 2 ^ ℓ := by
    have : 2 ^ 1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
    simpa using this
  have hp_ne3 : p ≠ 3 := by
    intro hp3
    subst hp3
    have h2l : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
      cases ℓ with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    have hsq : q ^ (2 ^ ℓ) = (q ^ (2 ^ (ℓ - 1))) ^ 2 := by
      rw [h2l, mul_comm, pow_mul]
    set x := q ^ (2 ^ (ℓ - 1))
    have h3dvd : 3 ∣ x ^ 2 + 1 := by
      rw [← hsq, hE2]
      exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 2
    have hmod : (x ^ 2 + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
    have hxm : (x ^ 2 + 1) % 3 = ((x % 3) * (x % 3) + 1) % 3 := by
      rw [sq, Nat.add_mod, Nat.mul_mod, ← Nat.add_mod]
    have hlt : x % 3 < 3 := Nat.mod_lt x (by norm_num)
    have hfin : ∀ r : Fin 3, (r.1 * r.1 + 1) % 3 ≠ 0 := by decide
    exact hfin ⟨x % 3, hlt⟩ (hxm.symm.trans hmod)
  have hp_ne4 : p ≠ 4 := by
    intro h4; subst h4; exact absurd hp (by decide)
  have hp5 : 5 ≤ p := by omega
  have hq5 : 5 ≤ q := by omega
  have hKL : 2 ^ k < 2 ^ ℓ := key_bound hp5 hq5 hL2 hE1 hE2
  have hLK : 2 ^ ℓ < 2 ^ k := key_bound hq5 hp5 hK2 hE2 hE1
  omega

end OMA.P_oeis_a395746_R1_H1

theorem OMA.solution : OMA.R_oeis_a395746_R1.H1 :=
  OMA.P_oeis_a395746_R1_H1.H1_proof
