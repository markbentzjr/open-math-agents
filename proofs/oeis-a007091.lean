import OMAStatements.S_oeis_a007091
import Mathlib

open Nat OMA.S_oeis_a007091

theorem key (n : ℕ) : ∀ c ≤ 1, (digits 10 (2 * n + c)).sum ≤ 2 * (digits 10 n).sum + c ∧
    ((digits 10 (2 * n + c)).sum = 2 * (digits 10 n).sum + c ↔ ∀ d ∈ digits 10 n, d ≤ 4) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc
  rcases n.eq_zero_or_pos with rfl | hn
  · interval_cases c <;> simp
  rw [digits_def' (by norm_num) hn, digits_def' (by norm_num) (by omega : 0 < 2 * n + c)]
  simp only [List.sum_cons, List.forall_mem_cons]
  have h0 := ih (n / 10) (by omega) 0 (by omega)
  have h1 := ih (n / 10) (by omega) 1 (by omega)
  by_cases hr : n % 10 ≤ 4
  · rw [show (2 * n + c) / 10 = 2 * (n / 10) + 0 by omega, ← h0.2]
    omega
  · rw [show (2 * n + c) / 10 = 2 * (n / 10) + 1 by omega]
    simp only [hr, false_and, iff_false]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a007091.main := by
  intro n
  have := (key n 0 (by omega)).2
  simp only [add_zero] at this
  rw [eq_comm, this]
  constructor
  · rintro ⟨m, rfl⟩
    rw [a, digits_ofDigits _ (by norm_num) _ (fun l hl => (digits_lt_base (by norm_num) hl).trans (by norm_num))
      fun h => getLast_digit_ne_zero _ (digits_ne_nil_iff_ne_zero.1 h)]
    exact fun d hd => le_of_lt_succ (digits_lt_base (by norm_num) hd)
  · exact fun h => ⟨_, by rw [a, digits_ofDigits _ (by norm_num) _ (fun l hl => by have := h l hl; omega)
      fun h => getLast_digit_ne_zero _ (digits_ne_nil_iff_ne_zero.1 h), ofDigits_digits]⟩
