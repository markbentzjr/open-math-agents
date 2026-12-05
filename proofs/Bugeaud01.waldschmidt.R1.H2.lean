import OMAReductions.R_Bugeaud01_waldschmidt_R1
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart

open Polynomial Filter in
theorem OMA.solution : OMA.R_Bugeaud01_waldschmidt_R1.H2 := by
  intro k hk
  refine abs_pos.2 (sub_ne_zero.2 fun hN => ?_)
  set N := round (Real.exp k)
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx (X - C (k : ℤ)) (by simp; omega)
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop 1 c 1).eventually (gt_mem_nhds one_pos))
  obtain ⟨p, _, hp⟩ := Nat.exists_infinite_primes (K + k + N.natAbs + 1)
  obtain ⟨n, hn, g, -, h⟩ := hc p (by simp; omega) hp
  have e : Complex.exp ((k : ℤ) : ℂ) = N := by
    rw [show ((k : ℤ) : ℂ) = ((k : ℝ) : ℂ) by simp, ← Complex.ofReal_exp, hN]; simp
  have h1 := h (r := ((k : ℤ) : ℂ)) (by rw [aroots_X_sub_C]; simp)
  rw [e, show aeval ((k : ℤ) : ℂ) g = ((g.eval (k : ℤ) : ℤ) : ℂ) by
    simpa using aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (k : ℤ) g] at h1
  have h2 : ‖((n * N - p * g.eval (k : ℤ) : ℤ) : ℂ)‖ < 1 := by
    push_cast; simp only [zsmul_eq_mul, nsmul_eq_mul] at h1; exact h1.trans_lt (by simpa using hK p (by omega))
  rw [Complex.norm_intCast] at h2
  have hz := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd ⟨_, sub_eq_zero.1 hz⟩ with h | h
  · exact hn h
  · have : (0 : ℝ) < N := hN ▸ Real.exp_pos _
    have := Int.le_of_dvd (by exact_mod_cast this) h; omega
