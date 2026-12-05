import OMAReductions.R_oeis_a354074_R1
import Mathlib

-- Step oeis-a354074.R1.H2: hypothesis H2 of reduction oeis-a354074.R1
-- Credit: @ehsanmok
theorem OMA.solution : OMA.R_oeis_a354074_R1.H2 := by
  unfold OMA.R_oeis_a354074_R1.H2
  intro d p hd hp hN
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 := hpp.two_le
  have hN0 : (p - 1) * d + 1 ≠ 0 := by omega
  have hNpow : (p - 1) * d + 1 = p ^ (((p - 1) * d + 1).factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
    rw [Finsupp.prod, Nat.support_factorization, hN, Finset.prod_singleton]
  have hgeom : ∀ n, (p - 1) * (∑ j ∈ Finset.range n, p ^ j) + 1 = p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      have h1 : p - 1 + 1 = p := by omega
      calc (p - 1) * ∑ j ∈ Finset.range n, p ^ j + (p - 1) * p ^ n + 1
          = ((p - 1) * ∑ j ∈ Finset.range n, p ^ j + 1) + (p - 1) * p ^ n := by ring
        _ = p ^ n + (p - 1) * p ^ n := by rw [ih]
        _ = (p - 1 + 1) * p ^ n := by ring
        _ = p ^ n * p := by rw [h1]; ring
  set m := ((p - 1) * d + 1).factorization p with hm
  have heq : (p - 1) * d = (p - 1) * (∑ j ∈ Finset.range m, p ^ j) := by
    have := hgeom m
    omega
  have hd' : d = ∑ j ∈ Finset.range m, p ^ j :=
    Nat.eq_of_mul_eq_mul_left (by omega) heq
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m <;> simp at hd' <;> omega
    · exact h
  refine ⟨m - 1, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact hd'.symm
