import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_8

/-! The p-adic Littlewood conjecture for quadratic irrationals via Pell's equation. -/

open Polynomial

theorem OMA.solution : type_of% @Bugeaud08.problem_10_8.variants.quadratic := by
  intro ξ p hp hξ
  have := Fact.mk hp
  have q0 : IsIntegral ℚ ξ := by_contra fun hc => by rw [minpoly.eq_zero hc] at hξ; simp at hξ
  have h0 := minpoly.aeval ℚ ξ
  rw [aeval_eq_sum_range, hξ] at h0
  have h2 : (minpoly ℚ ξ).coeff 2 = 1 := by have := (minpoly.monic q0).leadingCoeff; rwa [leadingCoeff, hξ] at this
  let b := (minpoly ℚ ξ).coeff 1; let c := (minpoly ℚ ξ).coeff 0
  have r4 : ξ ^ 2 + (b : ℝ) * ξ + c = 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h2, Algebra.smul_def, eq_ratCast] at h0
    push_cast at h0; linear_combination h0
  have p5 (r : ℚ) : ξ ≠ r := fun h => by
    have := minpoly.eq_X_sub_C ℝ r; rw [eq_ratCast, ← h] at this; rw [this] at hξ; simp at hξ
  set δ : ℚ := b ^ 2 - 4 * c with hδ
  set d : ℕ := δ.den with hd
  have r0 : (0 : ℝ) < d := by exact_mod_cast δ.pos
  set D : ℤ := δ.num * d with hD
  set θ : ℝ := (d : ℝ) * (2 * ξ + b) with hθ
  have p6 : θ ^ 2 = D := by
    have q8 : (δ : ℝ) * d = δ.num := by exact_mod_cast Rat.mul_den_eq_num δ
    have : θ ^ 2 = (d : ℝ) * ((δ : ℝ) * d) := by
      simp only [hθ, hδ]; push_cast; linear_combination (4 * (d : ℝ) ^ 2) * r4
    rw [this, q8, hD]; push_cast; ring
  have a1 : ξ = (θ / d - b) / 2 := by simp only [hθ]; field_simp; ring
  have p4 (r : ℚ) : θ ≠ r := fun hr => p5 ((r / d - b) / 2) (by rw [a1, hr]; push_cast; ring)
  have p3 : 0 < |θ| := abs_pos.2 (by simpa using p4 0)
  clear_value θ D d δ
  have p2 : (0 : ℝ) < b.den := by exact_mod_cast b.pos
  set S := {x : ℝ | ∃ q : ℕ, 1 ≤ q ∧ x = q * padicNorm p q * distToNearestInt (q * ξ)}
  have r1 : ∀ x ∈ S, 0 ≤ x := by
    rintro _ ⟨q, -, rfl⟩
    have : (0 : ℝ) ≤ (padicNorm p (q : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    have : 0 ≤ distToNearestInt (q * ξ) := abs_nonneg _
    positivity
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_csInf ⟨_, 1, le_rfl, rfl⟩ r1)
  rw [zero_add]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * d * (b.den : ℝ) ^ 2 / (|θ| * ε))
    (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
  have p1 : 0 < D := by exact_mod_cast (show (0 : ℝ) < D by rw [← p6, ← sq_abs]; positivity)
  have q3 : ¬ IsSquare (D * (p : ℤ) ^ (2 * k)) := by
    rw [← irrational_sqrt_intCast_iff_of_nonneg (by positivity), show √((D * (p : ℤ) ^ (2 * k) : ℤ) : ℝ) = |θ * p ^ k| by
      rw [← Real.sqrt_sq_eq_abs, mul_pow, p6, ← pow_mul, mul_comm k 2]; push_cast; rfl]
    have := (show Irrational θ from fun ⟨r, hr⟩ => p4 r hr.symm).mul_natCast (pow_ne_zero k hp.ne_zero)
    push_cast at this
    rcases abs_choice (θ * p ^ k) with h | h <;> rw [h]
    exacts [this, this.neg]
  obtain ⟨x, y, r7, hy⟩ := Pell.exists_of_not_isSquare (mul_pos p1 (pow_pos (by exact_mod_cast hp.pos) _)) q3
  set N : ℕ := p ^ k * y.natAbs with hN
  have a3 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Int.natAbs_ne_zero.2 hy))
  have r6 : (0 : ℝ) < N := by exact_mod_cast a3
  have r3 : (x : ℝ) ^ 2 - θ ^ 2 * (N : ℝ) ^ 2 = 1 := by
    have q5 : (N : ℝ) = (p : ℝ) ^ k * |(y : ℝ)| := by simp only [hN]; push_cast; simp [Nat.cast_natAbs]
    rw [q5, mul_pow, sq_abs, p6]
    have : ((x ^ 2 - D * (p : ℤ) ^ (2 * k) * y ^ 2 : ℤ) : ℝ) = 1 := by rw [r7]; simp
    push_cast at this; rw [← this, pow_mul]; ring
  have ⟨n, hn⟩ : ∃ n : ℤ, |θ * N - n| ≤ 1 / (|θ| * N) := by
    have p8 : 0 < |θ| * N := mul_pos p3 r6
    set u := (x : ℝ) - θ * N; set v := (x : ℝ) + θ * N
    have q7 : u * v = 1 := by dsimp [u, v]; linear_combination r3
    have p7 : |u| * |v| = 1 := by rw [← abs_mul, q7]; simp
    have p9 : 2 * (|θ| * N) ≤ |u| + |v| := by
      have h1 : |v - u| ≤ |u| + |v| := (abs_sub _ _).trans_eq (add_comm _ _)
      rw [show v - u = 2 * (θ * N) by dsimp [u, v]; ring, abs_mul, abs_mul, abs_of_pos r6] at h1
      simpa using h1
    rcases le_total (|θ| * N) |v| with hv | hv
    · refine ⟨x, ?_⟩; rw [abs_sub_comm, le_div_iff₀ p8]; nlinarith [abs_nonneg u]
    · refine ⟨-x, ?_⟩
      have : |θ * N - ((-x : ℤ) : ℝ)| = |v| := by push_cast; dsimp [v]; ring_nf
      rw [this, le_div_iff₀ p8]; nlinarith [abs_nonneg u, abs_nonneg v]
  set q : ℕ := 2 * d * b.den * N with hq
  have r8 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (by have : 0 < d := hd ▸ δ.pos; have := b.pos; positivity)
  refine csInf_le_of_le ⟨0, r1⟩ ⟨q, r8, rfl⟩ ?_
  have q2 : (padicNorm p (q : ℚ) : ℝ) ≤ ((p : ℝ) ^ k)⁻¹ := by
    have q1 : ((p ^ k : ℕ) : ℤ) ∣ ((q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (by simp only [hq, hN]; exact Dvd.dvd.mul_left (dvd_mul_right _ _) _)
    have h' : (padicNorm p (q : ℚ) : ℝ) ≤ (((p : ℚ) ^ (-(k : ℤ)) : ℚ) : ℝ) := by
      exact_mod_cast padicNorm.dvd_iff_norm_le.1 q1
    simpa [zpow_neg] using h'
  have p0 : distToNearestInt (q * ξ) ≤ b.den / (|θ| * N) := by
    set m : ℤ := b.den * n - d * N * b.num
    have q4 : (q : ℝ) * ξ - m = b.den * (θ * N - n) := by
      have hb : (b : ℝ) * b.den = b.num := by exact_mod_cast Rat.mul_den_eq_num b
      have h1 : (q : ℝ) * ξ = b.den * (θ * N) - d * N * ((b : ℝ) * b.den) := by
        rw [a1]; simp only [hq]; push_cast; field_simp
      rw [h1, hb]; simp only [m]; push_cast; ring
    calc distToNearestInt (q * ξ) ≤ |(q : ℝ) * ξ - m| := round_le _ _
      _ = b.den * |θ * N - n| := by rw [q4, abs_mul, abs_of_pos p2]
      _ ≤ b.den * (1 / (|θ| * N)) := by gcongr
      _ = b.den / (|θ| * N) := by ring
  have q9 : (0 : ℝ) ≤ (padicNorm p (q : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
  have r9 : 0 ≤ distToNearestInt (q * ξ) := abs_nonneg _
  have q6 : (q : ℝ) = 2 * d * b.den * N := by simp only [hq]; push_cast; ring
  have a2 : (0 : ℝ) < (p : ℝ) ^ k := by exact_mod_cast pow_pos hp.pos k
  calc (q : ℝ) * (padicNorm p (q : ℚ) : ℝ) * distToNearestInt (q * ξ)
      ≤ (q : ℝ) * ((p : ℝ) ^ k)⁻¹ * (b.den / (|θ| * N)) := by gcongr
    _ = 2 * d * (b.den : ℝ) ^ 2 / (|θ| * (p : ℝ) ^ k) := by rw [q6]; field_simp
    _ ≤ ε := by rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ (by positivity)] at hk; nlinarith
