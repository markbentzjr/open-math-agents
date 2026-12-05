import OMAStatements.S_oeis_a260492

open OMA.S_oeis_a260492
open Finset

private lemma r_succ (n d j : ℕ) :
    rPow (n+1) d j = ∑ k ∈ range (d/2+1), R d k * rPow n k j := rfl

private lemma c_succ (n d j : ℕ) :
    cPow (n+1) d j = ∑ k ∈ range (2*d+1), C d k * cPow n k j := rfl

private lemma r_zero_of_lt (n d j : ℕ) (h : d < 2^n * j) : rPow n d j = 0 := by
  induction n generalizing d with
  | zero =>
    have hne : d ≠ j := by simpa using ne_of_lt (show d < j by simpa using h)
    simp [rPow, matrixPow, hne]
  | succ n ih =>
    rw [r_succ]
    apply sum_eq_zero
    intro k hk
    have hk' : k ≤ d/2 := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [pow_succ] at h
    have h' : (2^n * 2) * j = 2 * (2^n * j) := by ring
    have hkj : k < 2^n * j := by omega
    simp [ih k hkj]

private lemma c_zero_of_lt (n d j : ℕ) (h : 2^n * d < j) : cPow n d j = 0 := by
  induction n generalizing d with
  | zero =>
    have hne : d ≠ j := ne_of_lt (by simpa using h)
    simp [cPow, matrixPow, hne]
  | succ n ih =>
    rw [c_succ]
    apply sum_eq_zero
    intro k hk
    have hk' : k ≤ 2*d := Nat.le_of_lt_succ (mem_range.mp hk)
    have hbound := Nat.mul_le_mul_left (2^n) hk'
    rw [pow_succ] at h
    have h' : (2^n * 2) * d = 2^n * (2 * d) := by ring
    simp [ih k (by omega)]

private lemma r_boundary (n j : ℕ) : rPow n (2^n * j) j = 1 := by
  induction n with
  | zero => simp [rPow, matrixPow]
  | succ n ih =>
    rw [r_succ, pow_succ, show (2^n*2)*j = 2*(2^n*j) by ring]
    have hh : 2*(2^n*j)/2 = 2^n*j := by omega
    rw [hh, sum_eq_single (2^n*j)]
    · simp [R, hh, ih, show 2*(2^n*j)%2 = 0 by omega]
    · intro k hk hne
      have hk' : k ≤ 2^n*j := Nat.le_of_lt_succ (mem_range.mp hk)
      simp [r_zero_of_lt n k j (by omega)]
    · simp

private lemma c_boundary (n d : ℕ) : cPow n d (2^n * d) = 1 := by
  induction n generalizing d with
  | zero => simp [cPow, matrixPow]
  | succ n ih =>
    rw [c_succ, pow_succ, show (2^n*2)*d = 2^n*(2*d) by ring,
      sum_eq_single (2*d)]
    · simp [C, ih, show (2*d)%2 = 0 by omega, show (2*d)/2 = d by omega]
    · intro k hk hne
      have hk' : k ≤ 2*d := Nat.le_of_lt_succ (mem_range.mp hk)
      have hpos : 0 < (2:ℕ)^n := by positivity
      have hlt := Nat.mul_lt_mul_of_pos_left (show k < 2*d by omega) hpos
      simp [c_zero_of_lt n k _ hlt]
    · simp

private lemma r_stable (n d : ℕ) (h : d < 2^n) : rPow n d 0 = aer d := by
  induction n generalizing d with
  | zero =>
    have : d = 0 := by simpa using h
    subst d
    simp [rPow, matrixPow, aer, a]
  | succ n ih =>
    rw [r_succ]
    by_cases he : d % 2 = 0
    · rw [aer, if_pos he]
      have hs : ∀ k ∈ range (d/2+1), rPow n k 0 = aer k := by
        intro k hk
        have hk' : k ≤ d/2 := Nat.le_of_lt_succ (mem_range.mp hk)
        rw [pow_succ] at h
        exact ih k (by omega)
      calc
        _ = ∑ k ∈ range (d/2+1), (d/2).choose k * aer k := by
          apply sum_congr rfl
          intro k hk
          rw [hs k hk]
          simp [R, he]
        _ = a (d/2) := by
          generalize d/2 = t
          cases t with
          | zero => simp [aer, a]
          | succ t =>
            rw [a]
            rw [← Fin.sum_univ_eq_sum_range]
            apply sum_congr rfl
            intro k _
            simp only [aer]
            split <;> simp_all
    · simp [R, aer, he]

private lemma entry_stable (n d j : ℕ) (hd : d < 2^n) :
    entry n d j = if j = 0 then aer d else 0 := by
  unfold entry
  rw [sum_eq_single 0]
  · by_cases hj : j = 0
    · subst j
      have hc : cPow n 0 0 = 1 := by simpa using c_boundary n 0
      simp [r_stable n d hd, hc]
    · have hz : cPow n 0 j = 0 := c_zero_of_lt n 0 j (by omega)
      simp [hj, hz]
  · intro k hk hne
    have hp : 2^n * 1 ≤ 2^n * k := Nat.mul_le_mul_left _ (by omega)
    simp [r_zero_of_lt n d k (by omega)]
  · simp

theorem OMA.solution : type_of% @OMA.S_oeis_a260492.main := by
  refine ⟨entry_stable, ?_, ?_⟩
  · intro n
    unfold entry
    rw [sum_eq_single 1]
    · simpa using congrArg₂ (· * ·) (r_boundary n 1) (c_boundary n 1)
    · intro k hk hne
      have hn : 0 < (2:ℕ)^n := by positivity
      by_cases hk0 : k = 0
      · subst k
        have hz : cPow n 0 (2^n) = 0 :=
          c_zero_of_lt n 0 (2^n) (by simpa only [Nat.mul_zero] using hn)
        rw [hz, mul_zero]
      · have hm := Nat.mul_lt_mul_of_pos_left (show 1 < k by omega) hn
        have hz : rPow n (2^n) k = 0 := r_zero_of_lt n (2^n) k (by simpa using hm)
        rw [hz, zero_mul]
    · simp
  · intro d
    refine ⟨d+1, ?_⟩
    intro n hn j
    apply entry_stable
    have hl := n.lt_two_pow_self
    omega
