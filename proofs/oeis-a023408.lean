import OMAStatements.S_oeis_a023408

namespace OMA.S_oeis_a023408





lemma Z1 (k : ℕ) : 2 ^ k ∣ x56 k ∧ (1 ≤ k → x56 k + x34 k = 10 ^ k) := by
  induction k with
  | zero => simp [x56]
  | succ k ih =>
    obtain ⟨⟨u, hu⟩, hs⟩ := ih
    have hT : 10 ^ k = 2 ^ k * 5 ^ k := by rw [← mul_pow]; norm_num
    have hP : 5 ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have h0 : 0 < 2 ^ k := by positivity
    have h1 : 2 ^ (k + 1) ∣ 10 * 10 ^ k := ⟨5 ^ (k + 1), by rw [hT]; ring⟩
    have h2 : ¬ 2 ^ (k + 1) ∣ 10 ^ k := by
      rw [hT, pow_succ, Nat.mul_dvd_mul_iff_left h0]; omega
    have hor : 2 ^ (k + 1) ∣ x56 k + 5 * 10 ^ k ∨ 2 ^ (k + 1) ∣ x56 k + 6 * 10 ^ k := by
      rw [hu, hT, pow_succ, show 2 ^ k * u + 5 * (2 ^ k * 5 ^ k) = 2 ^ k * (u + 5 * 5 ^ k) by ring,
        show 2 ^ k * u + 6 * (2 ^ k * 5 ^ k) = 2 ^ k * (u + 6 * 5 ^ k) by ring,
        Nat.mul_dvd_mul_iff_left h0, Nat.mul_dvd_mul_iff_left h0]
      omega
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [x56, x34]
    have hs := hs hk
    simp only [x56, x34]
    split_ifs with ha hb hb
    · have := Nat.dvd_sub h1 (Nat.dvd_add ha hb)
      rw [show 10 * 10 ^ k - (x56 k + 5 * 10 ^ k + (x34 k + 3 * 10 ^ k)) = 10 ^ k by omega] at this
      exact (h2 this).elim
    · exact ⟨ha, fun _ => by rw [pow_succ]; omega⟩
    · exact ⟨hor.resolve_left ha, fun _ => by rw [pow_succ]; omega⟩
    · have := Nat.dvd_sub h1 (hor.resolve_left ha)
      rw [show 10 * 10 ^ k - (x56 k + 6 * 10 ^ k) = x34 k + 3 * 10 ^ k by omega] at this
      exact (hb this).elim

/-- The Z6 added at step k is 5 or 6 (resp. 3 or 4), and the numbers stay below 10^k. -/
lemma Z2 (k : ℕ) : ∃ d, (d = 5 ∨ d = 6) ∧ x56 (k + 1) = x56 k + d * 10 ^ k := by
  simp only [x56]
  split_ifs
  · exact ⟨5, .inl rfl, rfl⟩
  · exact ⟨6, .inr rfl, rfl⟩

lemma Z3 (k : ℕ) : ∃ e, (e = 3 ∨ e = 4) ∧ x34 (k + 1) = x34 k + e * 10 ^ k := by
  simp only [x34]
  split_ifs
  · exact ⟨3, .inl rfl, rfl⟩
  · exact ⟨4, .inr rfl, rfl⟩

lemma Z4 (k : ℕ) : x56 k < 10 ^ k := by
  induction k with
  | zero => simp [x56]
  | succ k ih =>
    obtain ⟨d, hd, h⟩ := Z2 k
    rw [h, pow_succ]
    rcases hd with rfl | rfl <;> omega

lemma Z5 (k : ℕ) : x34 k < 10 ^ k := by
  induction k with
  | zero => simp [x34]
  | succ k ih =>
    obtain ⟨e, he, h⟩ := Z3 k
    rw [h, pow_succ]
    rcases he with rfl | rfl <;> omega

lemma Z6 (x d k : ℕ) (hx : x < 10 ^ k) (hd : d < 10) : (x + d * 10 ^ k) / 10 ^ k % 10 = d := by
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add, Nat.mod_eq_of_lt hd]

/-- Lowell's Z7: a(n) + A023402(n) = 9 for every n > 1. -/
lemma Z7 (n : ℕ) (hn : 1 < n) : a n + b n = 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, hd, hx⟩ := Z2 k
  obtain ⟨e, he, hy⟩ := Z3 k
  have ha : a (k + 1) = d := by
    unfold a
    rw [Nat.add_sub_cancel, hx]
    exact Z6 _ _ _ (Z4 k) (by omega)
  have hb : b (k + 1) = e := by
    unfold b
    rw [Nat.add_sub_cancel, hy]
    exact Z6 _ _ _ (Z5 k) (by omega)
  rw [ha, hb]
  have s1 := (Z1 k).2 (by omega)
  have s2 := (Z1 (k + 1)).2 (by omega)
  rw [hx, hy, pow_succ] at s2
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10 ^ k) (by nlinarith)

end OMA.S_oeis_a023408

theorem OMA.solution : type_of% @OMA.S_oeis_a023408.main :=
  OMA.S_oeis_a023408.Z7
