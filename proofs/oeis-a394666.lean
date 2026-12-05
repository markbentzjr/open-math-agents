import OMAStatements.S_oeis_a394666

-- Problem: A394666: a(n) = n! mod (2*n - 1).
-- Proof idea: a prime 2n-1 > n cannot divide n!; n = 2..5 by computation; an odd composite
-- 2n-1 = d*e with 3 ≤ d ≤ e has d*e | n!, using d*(2d) | n! when d = e (then d ≥ 5).

open OMA.S_oeis_a394666 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a394666.main := by
  have key : ∀ d e n, 0 < d → d < e → e ≤ n → d * e ∣ n ! := fun d e n hd hde hen =>
    (mul_dvd_mul_right (dvd_factorial hd (by omega : d ≤ e - 1)) e).trans
      (by rw [mul_comm, mul_factorial_pred (by omega)]; exact factorial_dvd_factorial hen)
  intro n hn
  unfold a
  refine ⟨fun h0 => ⟨by_contra fun h => ?_, fun hp => ?_⟩, fun ⟨h5, hnp⟩ => ?_⟩
  · interval_cases n <;> simp_all [factorial]
  · have := hp.dvd_factorial.mp (dvd_of_mod_eq_zero h0)
    omega
  apply mod_eq_zero_of_dvd
  obtain ⟨d, ⟨e, he⟩, hd2, hdm⟩ := exists_dvd_of_not_prime2 (by omega : 2 ≤ 2 * n - 1) hnp
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := odd_mul.mp (he ▸ ⟨n - 1, by omega⟩ : Odd (d * e))
  have h2 : 2 * n = (2 * x + 1) * (2 * y + 1) + 1 := by omega
  have hy : 0 < y := pos_of_ne_zero (by rintro rfl; omega)
  rw [he]
  rcases lt_trichotomy x y with h | rfl | h
  · exact key _ _ _ (by omega) (by omega) (by nlinarith)
  · have : 2 ≤ x := by nlinarith
    exact (mul_dvd_mul_left _ (dvd_mul_left _ 2)).trans (key _ _ _ (by omega) (by omega) (by nlinarith))
  · exact mul_comm (2 * y + 1) _ ▸ key _ _ _ (by omega) (by omega) (by nlinarith)
