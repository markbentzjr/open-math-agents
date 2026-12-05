import OMAStatements.S_mo_449981
import Mathlib

open OMA.S_mo_449981 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_449981.main := by
  have L : ∀ K, 0 < K → ∀ (A : PowerSeries ℕ) c, coeff ((c + 1) * K - 1) (A * geometric K) =
      ∑ j ∈ Finset.range (c + 1), coeff ((j + 1) * K - 1) A := by
    intro K hK A c
    have h : ∀ n, coeff n (A * geometric K) = coeff n A + if K ≤ n then coeff (n - K) (A * geometric K) else 0 := by
      intro n
      conv_lhs => rw [show geometric K = 1 + X ^ K * geometric K by
        ext d
        simp only [geometric, map_add, coeff_X_pow_mul', coeff_one, coeff_mk]
        rcases Nat.lt_or_ge d K with h | h
        · rcases d.eq_zero_or_pos with rfl | h0 <;> simp [*, Nat.not_le.2, Nat.not_dvd_of_pos_of_lt] <;> omega
        · rcases h.eq_or_lt with rfl | h <;> simp [*, Nat.not_le.2] <;> omega]
      rw [mul_add, mul_one, mul_left_comm, map_add, coeff_X_pow_mul']
    induction c with
    | zero => rw [h]; simp; omega
    | succ c ih =>
      have : K ≤ (c + 1) * K := Nat.le_mul_of_pos_left K (by omega)
      rw [Finset.sum_range_succ, ← ih, h, add_one_mul (c + 1), if_pos (by omega), add_comm,
        show (c + 1) * K + K - 1 - K = (c + 1) * K - 1 by omega]
  intro m n hm
  suffices ∀ n q, R m n q = coeff ((q + 1) * m ^ (n + 1) - 1) (series m n) by simpa using this n 0
  intro n
  induction n with
  | zero => simp [R, series, geometric]
  | succ n ih =>
    intro q
    have : 1 ≤ m * (q + 1) := Nat.mul_pos hm (by omega)
    rw [R, series, show (q + 1) * m ^ (n + 1 + 1) = (m * (q + 1) - 1 + 1) * m ^ (n + 1) by
      rw [Nat.sub_add_cancel this]; ring, L _ (by positivity), Nat.sub_add_cancel this]
    exact Finset.sum_congr rfl fun j _ => ih j
