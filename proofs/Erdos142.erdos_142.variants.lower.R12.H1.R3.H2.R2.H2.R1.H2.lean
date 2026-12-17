import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R12.H1.R3.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R12.H1.R3.H2.R2.H2.R1
-- Credit: @MatEE404
-- H2: every N > 0 has a power of two 2^j in [N, 2N] with r k N <= r k (2^j).
-- Proof: j = log2 N if N is a power of two, else log2 N + 1; r k is monotone in N because a
-- k-AP-free subset of [1, N] is also one of [1, M] for N <= M.

open Erdos142 Finset

namespace OMA.X0k

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

end OMA.X0k

namespace OMA.X0k

lemma mono {k N M : ℕ} (h : N ≤ M) : r k N ≤ r k M := by
  show sSup _ ≤ _
  apply csSup_le'
  rintro _ ⟨S, hS, hf, rfl⟩
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right h)) hf

end OMA.X0k

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R1.H2 := by
  intro k N hN
  have h1 := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hN)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  by_cases h : 2 ^ Nat.log 2 N = N
  · exact ⟨Nat.log 2 N, h.ge, by omega, OMA.X0k.mono h.ge⟩
  · refine ⟨Nat.log 2 N + 1, h2.le, ?_, OMA.X0k.mono h2.le⟩
    rw [pow_succ]
    omega
