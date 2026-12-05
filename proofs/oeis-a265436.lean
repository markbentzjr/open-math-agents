import OMAStatements.S_oeis_a265436

namespace SumProdProof

open OMA.S_oeis_a265436

/-- Integer core: if `(n - m + 1)^2 ≤ 4n + 4` then a smaller sum never has a larger product. -/
theorem key (m n x y x' y' : ℤ) (hm : 1 ≤ m)
    (h : (n - m + 1) ^ 2 ≤ 4 * n + 4)
    (hx : m ≤ x) (hxy : x < y) (hy : y ≤ n)
    (hx' : m ≤ x') (hxy' : x' < y') (hy' : y' ≤ n)
    (hs : x + y < x' + y') : x * y ≤ x' * y' := by
  have hmn : m < n := by omega
  have e4 : 4 * (x * y) = (x + y) ^ 2 - (y - x) ^ 2 := by ring
  have hd : 1 ≤ y - x := by omega
  by_cases hc : x + y + 1 ≤ m + n
  · -- lower bound for the larger sum: x' y' ≥ m (s + 1 - m)
    have h1 : 0 ≤ (x' - m) * (y' - m) := mul_nonneg (by omega) (by omega)
    have h2 : m * (x + y + 1 - m) ≤ x' * y' := by nlinarith
    -- u = s - 2m, with 1 ≤ u ≤ L - 1
    have hu1 : 1 ≤ x + y - 2 * m := by omega
    have hu2 : x + y - 2 * m ≤ n - m - 1 := by omega
    have hL : (n - m - 1) ^ 2 ≤ 4 * m + 4 := by nlinarith
    have hgoal : (x + y - 2 * m) ^ 2 ≤ 4 * m + (y - x) ^ 2 := by
      by_cases hu3 : x + y - 2 * m ≤ n - m - 2
      · have : (x + y - 2 * m) ^ 2 ≤ (n - m - 2) ^ 2 := by nlinarith
        have : (n - m - 2) ^ 2 ≤ 4 * m + 1 := by nlinarith
        nlinarith
      · have hu4 : x + y - 2 * m = n - m - 1 := by omega
        by_cases hd2 : 2 ≤ y - x
        · nlinarith
        · have hy1 : y = x + 1 := by omega
          subst hy1
          have hj : n - m - 1 = 2 * (x - m) + 1 := by omega
          rw [hj] at hL
          have hj0 : 0 ≤ x - m := by omega
          have : (x - m) * (x - m) + (x - m) ≤ m := by nlinarith
          nlinarith
    nlinarith
  · have h1 : 0 ≤ (n - x') * (n - y') := mul_nonneg (by omega) (by omega)
    have h1b : 0 ≤ n * (x' + y' - (x + y + 1)) := mul_nonneg (by omega) (by omega)
    have h2 : n * (x + y + 1 - n) ≤ x' * y' := by nlinarith
    have hv1 : 0 ≤ 2 * n - (x + y) := by omega
    have hv2 : 2 * n - (x + y) ≤ n - m := by omega
    have hL : (n - m) ^ 2 ≤ 4 * n + 1 := by nlinarith
    have hv3 : 0 ≤ (n - m - (2 * n - (x + y))) * (n - m + (2 * n - (x + y))) :=
      mul_nonneg (by omega) (by omega)
    have hgoal : (2 * n - (x + y)) ^ 2 ≤ 4 * n + (y - x) ^ 2 := by nlinarith
    have e5 : 4 * (n * (x + y + 1 - n)) = (x + y) ^ 2 - (2 * n - (x + y)) ^ 2 + 4 * n := by ring
    linarith

theorem orderable_of (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (h : (n - m + 1) ^ 2 ≤ 4 * n + 4) : Orderable m n := by
  intro x y x' y' hx hxy hy hx' hxy' hy' hs
  have hz : ((n : ℤ) - m + 1) ^ 2 ≤ 4 * n + 4 := by
    have := h
    zify [hmn] at this
    exact this
  have := key (m : ℤ) n x y x' y' (by exact_mod_cast hm) hz (by exact_mod_cast hx)
    (by exact_mod_cast hxy) (by exact_mod_cast hy) (by exact_mod_cast hx')
    (by exact_mod_cast hxy') (by exact_mod_cast hy') (by exact_mod_cast hs)
  exact_mod_cast this

theorem not_orderable_of (m n : ℕ) (hmn : m ≤ n)
    (h : 4 * n + 4 < (n - m + 1) ^ 2) : ¬ Orderable m n := by
  intro ho
  obtain ⟨L, rfl⟩ : ∃ L, n = m + L := ⟨n - m, by omega⟩
  have hL : 4 * (m + L) + 4 < (L + 1) ^ 2 := by
    have e : m + L - m + 1 = L + 1 := by omega
    rw [e] at h
    exact h
  have hL2 : 2 ≤ L := by
    by_contra hc
    have : L + 1 ≤ 2 := by omega
    have : (L + 1) ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left this 2
    omega
  rcases Nat.even_or_odd' L with ⟨k, hk | hk⟩
  · -- L = 2k, k = j + 1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    subst hk
    have hj : m < j * j + j := by nlinarith
    have := ho (m + j) (m + j + 1) m (m + 2 * (j + 1)) (by omega) (by omega) (by omega)
      (le_refl _) (by omega) (le_refl _) (by omega)
    nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    subst hk
    have hj : m < j * j + 2 * j := by nlinarith
    have := ho (m + j) (m + j + 2) m (m + (2 * (j + 1) + 1)) (by omega) (by omega) (by omega)
      (le_refl _) (by omega) (le_refl _) (by omega)
    nlinarith

/-- Closed form: `a n = n + 1 - sqrt (4n + 4)` for `n ≥ 4`. -/
theorem a_eq (n : ℕ) (hn : 4 ≤ n) : a n = n + 1 - Nat.sqrt (4 * n + 4) := by
  have hr1 : Nat.sqrt (4 * n + 4) ^ 2 ≤ 4 * n + 4 := Nat.sqrt_le' _
  have hr2 : 4 * n + 4 < (Nat.sqrt (4 * n + 4) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  generalize Nat.sqrt (4 * n + 4) = r at hr1 hr2
  have hrn : r ≤ n := by
    by_contra hc
    have : n + 1 ≤ r := by omega
    have : (n + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left this 2
    nlinarith
  have hr0 : 1 ≤ r := by
    by_contra hc
    have : r = 0 := by omega
    subst this
    omega
  have hmem : (n + 1 - r) ∈ {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Orderable m n} := by
    refine ⟨by omega, by omega, orderable_of _ _ (by omega) (by omega) ?_⟩
    have e : n - (n + 1 - r) + 1 = r := by omega
    rw [e]
    exact hr1
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro m ⟨hm1, hmn, ho⟩
    by_contra hc
    have hlt : m < n + 1 - r := by omega
    apply not_orderable_of m n hmn _ ho
    have : r + 1 ≤ n - m + 1 := by omega
    have : (r + 1) ^ 2 ≤ (n - m + 1) ^ 2 := Nat.pow_le_pow_left this 2
    omega

theorem sq_mod4 (t N : ℕ) (h1 : 4 * N + 1 ≤ t ^ 2) (h2 : t ^ 2 ≤ 4 * N + 4) :
    t ^ 2 = 4 * N + 1 ∨ t ^ 2 = 4 * N + 4 := by
  rcases Nat.even_or_odd' t with ⟨w, hw | hw⟩
  · have e : t ^ 2 = 4 * (w * w) := by subst hw; ring
    omega
  · have e : t ^ 2 = 4 * (w * w + w) + 1 := by subst hw; ring
    omega

theorem sqrt_step (n : ℕ) (hn : 1 ≤ n) :
    ((IsSquare (4 * n + 1) ∨ IsSquare (n + 1)) → Nat.sqrt (4 * n + 4) = Nat.sqrt (4 * n) + 1) ∧
    (¬ (IsSquare (4 * n + 1) ∨ IsSquare (n + 1)) → Nat.sqrt (4 * n + 4) = Nat.sqrt (4 * n)) := by
  have hs1 : Nat.sqrt (4 * n) ^ 2 ≤ 4 * n := Nat.sqrt_le' _
  have hs2 : 4 * n < (Nat.sqrt (4 * n) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hr1 : Nat.sqrt (4 * n + 4) ^ 2 ≤ 4 * n + 4 := Nat.sqrt_le' _
  have hr2 : 4 * n + 4 < (Nat.sqrt (4 * n + 4) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  generalize Nat.sqrt (4 * n) = s at hs1 hs2
  generalize Nat.sqrt (4 * n + 4) = r at hr1 hr2
  have hsr : s ≤ r := by
    by_contra hc
    have : r + 1 ≤ s := by omega
    have : (r + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left this 2
    omega
  have hs0 : 1 ≤ s := by
    by_contra hc
    have : s = 0 := by omega
    subst this
    norm_num at hs2
    omega
  have hrs : r ≤ s + 1 := by
    by_contra hc
    have : s + 2 ≤ r := by omega
    have h3 : (s + 2) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left this 2
    have e : (s + 2) ^ 2 = (s + 1) ^ 2 + 2 * s + 3 := by ring
    omega
  constructor
  · intro hsq
    by_contra hne
    have hrs' : r = s := by omega
    subst hrs'
    rcases hsq with ⟨t, ht⟩ | ⟨w, hw⟩
    · have ht2 : t ^ 2 = 4 * n + 1 := by rw [ht]; ring
      have : t < r + 1 := by
        by_contra hc
        have : r + 1 ≤ t := by omega
        have : (r + 1) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left this 2
        omega
      have : t ≤ r := by omega
      have : t ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left this 2
      omega
    · have ht2 : (2 * w) ^ 2 = 4 * n + 4 := by
        have : (2 * w) ^ 2 = 4 * (w * w) := by ring
        omega
      have : 2 * w < r + 1 := by
        by_contra hc
        have : r + 1 ≤ 2 * w := by omega
        have : (r + 1) ^ 2 ≤ (2 * w) ^ 2 := Nat.pow_le_pow_left this 2
        omega
      have : 2 * w ≤ r := by omega
      have : (2 * w) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left this 2
      omega
  · intro hsq
    by_contra hne
    have hrs' : r = s + 1 := by omega
    subst hrs'
    rcases sq_mod4 (s + 1) n (by omega) hr1 with h | h
    · exact hsq (Or.inl ⟨s + 1, by rw [← h]; ring⟩)
    · rcases Nat.even_or_odd' (s + 1) with ⟨w, hw | hw⟩
      · apply hsq
        right
        refine ⟨w, ?_⟩
        have e : (s + 1) ^ 2 = 4 * (w * w) := by rw [hw]; ring
        omega
      · have e : (s + 1) ^ 2 = 4 * (w * w + w) + 1 := by rw [hw]; ring
        omega

end SumProdProof

theorem OMA.solution : type_of% @OMA.S_oeis_a265436.main := by
  intro n hn
  have h1 := SumProdProof.a_eq n (by omega)
  have h2 := SumProdProof.a_eq (n - 1) (by omega)
  have e : 4 * (n - 1) + 4 = 4 * n := by omega
  rw [e] at h2
  have e2 : n - 1 + 1 = n := by omega
  rw [e2] at h2
  obtain ⟨hA, hB⟩ := SumProdProof.sqrt_step n (by omega)
  have hs1 : Nat.sqrt (4 * n) ^ 2 ≤ 4 * n := Nat.sqrt_le' _
  have hsn : Nat.sqrt (4 * n) < n := by
    by_contra hc
    have : n ≤ Nat.sqrt (4 * n) := by omega
    have : n ^ 2 ≤ Nat.sqrt (4 * n) ^ 2 := Nat.pow_le_pow_left this 2
    nlinarith
  constructor
  · intro h
    rw [h1, h2, hA h]
    omega
  · intro h
    rw [h1, h2, hB h]
    omega
