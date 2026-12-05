import OMAStatements.S_mo_258111
import Mathlib

-- Problem mo-258111: for n > 0, skew-symmetric real matrices A and N and a positive definite Q, the equation
-- X A - A X + N^T X N + Q = 0 has no positive definite solution X.
-- Upstream: statements/mo-258111.lean (declaration OMA.S_mo_258111.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof: take the trace. trace (X A - A X) = 0; N^T X N is positive semidefinite because X is, so its trace is
-- nonnegative; and trace Q > 0 because Q is positive definite and n > 0. So the trace of the left side is
-- positive, and the left side cannot be 0.

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_258111.main := by
  intro n hn A N Q _ _ hQ
  rintro ⟨X, hX, hEq⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnonneg := (hX.posSemidef.conjTranspose_mul_mul_same N).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial] at hnonneg
  have htrace := congrArg trace hEq
  simp only [trace_add, trace_sub, trace_mul_comm X A, sub_self, zero_add, trace_zero] at htrace
  exact (add_pos_of_nonneg_of_pos hnonneg hQ.trace_pos).ne' htrace
