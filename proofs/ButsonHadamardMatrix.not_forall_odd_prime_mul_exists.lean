import FormalConjectures.Wikipedia.ButsonHadamardMatrix

theorem OMA.solution : type_of% @ButsonHadamardMatrix.not_forall_odd_prime_mul_exists := by
  intro hall
  obtain ⟨M, -, hpow, hMM⟩ := hall 3 5 (by norm_num) (by norm_num) (by norm_num)
  let w : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hw2 : w ^ 2 = -1 - w := Complex.ext
    (by simp only [w, pow_two, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.one_re]; linear_combination (-1 / 4 : ℝ) * h3)
    (by simp only [w, pow_two, Complex.mul_im, Complex.sub_im, Complex.neg_im, Complex.one_im]; ring)
  let S := Subring.closure ({w} : Set ℂ)
  have hmem : M.det ∈ S := by
    rw [Matrix.det_apply']
    refine Subring.sum_mem S fun σ _ => Subring.mul_mem S (intCast_mem S _) (Subring.prod_mem S fun i _ => ?_)
    have hfac : (M (σ i) i - 1) * ((M (σ i) i - w) * (M (σ i) i - (-1 - w))) = 0 := by
      linear_combination hpow (σ i) i - (M (σ i) i - 1) * hw2
    rcases mul_eq_zero.1 hfac with h | h
    · exact sub_eq_zero.1 h ▸ S.one_mem
    · rcases mul_eq_zero.1 h with h | h
      · exact sub_eq_zero.1 h ▸ Subring.subset_closure rfl
      · exact sub_eq_zero.1 h ▸ S.sub_mem (S.neg_mem S.one_mem) (Subring.subset_closure rfl)
  have hform : ∀ z ∈ S, ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * w := fun z hz => by
    induction hz using Subring.closure_induction with
    | mem x hx => exact ⟨0, 1, by simp [Set.mem_singleton_iff.mp hx]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨1, 0, by simp⟩
    | add _ _ _ _ hx hy => obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy; exact ⟨a + c, b + d, by push_cast; ring⟩
    | neg _ _ hx => obtain ⟨a, b, rfl⟩ := hx; exact ⟨-a, -b, by push_cast; ring⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a * c - b * d, a * d + b * c - b * d, by push_cast; linear_combination ((b : ℂ) * d) * hw2⟩
  obtain ⟨a, b, hab⟩ := hform _ hmem
  have hdet : M.det * star M.det = (15 : ℂ) ^ 15 := by
    have h := congrArg Matrix.det hMM
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one] at h; simpa using h
  have hns : Complex.normSq M.det = (15 : ℝ) ^ 15 := by
    have h1 : M.det * star M.det = ((Complex.normSq M.det : ℝ) : ℂ) := Complex.mul_conj M.det
    rw [h1] at hdet; exact_mod_cast hdet
  have hnw : Complex.normSq ((a : ℂ) + (b : ℂ) * w) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
    simp only [Complex.normSq_apply, w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im]; push_cast; linear_combination ((b : ℝ) ^ 2 / 4) * h3
  rw [hab, hnw] at hns
  have hint : a ^ 2 - a * b + b ^ 2 = 5 ^ (2 * 7 + 1) * 3 ^ 15 := by
    exact_mod_cast (show ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) = ((5 ^ (2 * 7 + 1) * 3 ^ 15 : ℤ) : ℝ) by rw [hns]; norm_num)
  have five_dvd : ∀ a b : ℤ, (5 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 → (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b := fun a b h => by
    have key : ∀ x y : ZMod 5, x ^ 2 - x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 h; push_cast at h1
    obtain ⟨ha, hb⟩ := key _ _ h1
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 5).1 ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).1 hb⟩
  have norep : ∀ e : ℕ, ∀ a b c : ℤ, ¬ (5 : ℤ) ∣ c → a ^ 2 - a * b + b ^ 2 ≠ 5 ^ (2 * e + 1) * c := fun e => by
    induction e with
    | zero => intro a b c hc h
              obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := five_dvd a b ⟨c, by rw [h]; ring⟩
              exact hc ⟨a' ^ 2 - a' * b' + b' ^ 2, mul_left_cancel₀ (by norm_num) (by linear_combination -h : (5 : ℤ) * c = 5 * (5 * _))⟩
    | succ e ih => intro a b c hc h
                   obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := five_dvd a b ⟨5 ^ (2 * e + 2) * c, by rw [h]; ring⟩
                   exact ih a' b' c hc (mul_left_cancel₀ (by norm_num) (by linear_combination h : (25 : ℤ) * _ = 25 * _))
  exact norep 7 a b (3 ^ 15) (by norm_num) hint
