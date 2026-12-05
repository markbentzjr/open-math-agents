import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2

/-!
# Step Erdos396.erdos_396.R2.H2.R2.H1

Kummer: `v_p (centralBinom n)` counts the indices `i ≥ 1` (below any bound past `log_p (2n)`) with
`p ^ i ≤ n % p ^ i + n % p ^ i`. The hypothesis says exactly that `i = j` is such an index, so the
valuation is positive and `p ∣ centralBinom n`.
-/

-- Step Erdos396.erdos_396.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2.H1 := by
  intro n p j hp hj hc
  have hne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hcb : n.centralBinom = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hp.dvd_iff_one_le_factorization hne, hcb,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨hj, by omega⟩, ?_⟩
  omega
