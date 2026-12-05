import OMAStatements.S_oeis_a118740

open OMA.S_oeis_a118740

private theorem rotate_lt_place_bound (x : ℕ) : rotate x < 10 * 10 ^ Nat.log 10 x := by
  let d : ℕ := 10 ^ Nat.log 10 x
  have hd : 0 < d := by dsimp [d]; positivity
  have hx : x < 10 * d := by
    simpa only [d, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) x
  have hquot : x / d < 10 := (Nat.div_lt_iff_lt_mul hd).2 hx
  have hrem : x % d < d := Nat.mod_lt x hd
  change 10 * (x % d) + x / d < 10 * d
  omega

-- Robert Israel's bound from the companion entry A118739.
private theorem rotate_lt_of_lt_bound (d x : ℕ) (hx : x < 11 * 10 ^ d) :
    rotate x < 10 * 10 ^ d := by
  let b : ℕ := 10 ^ d
  have hb : 0 < b := by dsimp [b]; positivity
  have pow_next : 10 ^ (d + 1) = 10 * b := pow_succ' 10 d
  change x < 11 * b at hx
  change rotate x < 10 * b
  by_cases hsmall : x < 10 * b
  · have hlog : Nat.log 10 x < d + 1 := by
      apply Nat.log_lt_of_lt_pow' (by omega)
      simpa only [pow_next] using hsmall
    have hplace : 10 ^ Nat.log 10 x ≤ b := Nat.pow_le_pow_right (by decide) (by omega)
    have hrot := rotate_lt_place_bound x
    omega
  · have hlog : Nat.log 10 x = d + 1 := by
      apply (Nat.log_eq_iff (Or.inl (by omega))).2
      rw [pow_succ' _ (d + 1), pow_next]
      exact ⟨by omega, by omega⟩
    have hplace : 10 ^ Nat.log 10 x = 10 * b := by rw [hlog, pow_next]
    change 10 * (x % 10 ^ Nat.log 10 x) + x / 10 ^ Nat.log 10 x < 10 * b
    rw [hplace]
    have hden : 0 < 10 * b := by omega
    have hlo : 1 ≤ x / (10 * b) := (Nat.le_div_iff_mul_le hden).2 (by omega)
    have hhi : x / (10 * b) < 2 := (Nat.div_lt_iff_lt_mul hden).2 (by omega)
    have hquot : x / (10 * b) = 1 := by omega
    have hsplit := Nat.mod_add_div x (10 * b)
    rw [hquot, Nat.mul_one] at hsplit
    omega

private theorem orbit_lt_bound (n k : ℕ) : L n k < 11 * 10 ^ (Nat.log 10 n + 1) := by
  have hn : n < 10 ^ (Nat.log 10 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  induction k with
  | zero =>
      change 1 < 11 * 10 ^ (Nat.log 10 n + 1)
      have : 0 < (10 : ℕ) ^ (Nat.log 10 n + 1) := by positivity
      omega
  | succ k ih =>
      have hrot := rotate_lt_of_lt_bound (Nat.log 10 n + 1) (L n k) ih
      change rotate (L n k) + n < 11 * 10 ^ (Nat.log 10 n + 1)
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a118740.main := by
  intro n _
  let orbit (k : ℕ) : Fin (11 * 10 ^ (Nat.log 10 n + 1)) := ⟨L n k, orbit_lt_bound n k⟩
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ L n j = L n i := by
    obtain ⟨a, b, hab, hsame⟩ := Finite.exists_ne_map_eq_of_infinite orbit
    have hvalues : L n a = L n b := congrArg Fin.val hsame
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hvalues.symm⟩
    · exact ⟨b, a, h, hvalues⟩
  refine ⟨i, j - i, by omega, ?_⟩
  have hperiod (t : ℕ) : L n (i + t + (j - i)) = L n (i + t) := by
    induction t with
    | zero =>
        simpa only [Nat.add_zero, Nat.add_sub_of_le hij.le] using heq
    | succ t ih =>
        have hindex : i + (t + 1) + (j - i) = (i + t + (j - i)) + 1 := by omega
        rw [hindex]
        change rotate (L n (i + t + (j - i))) + n = rotate (L n (i + t)) + n
        rw [ih]
  intro t ht
  simpa only [Nat.add_sub_of_le ht] using hperiod (t - i)
