import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H1`

For a prime `p > L`, at most one element of `{n - i : i < L}` is divisible by `p`, so
`(n.descFactorial L).factorization p` is either `0` or equals `(n - i).factorization p`
for that unique `i < L`.
-/

namespace Erdos396R1H2R1H3R2H1R1H1

private lemma desc_hit {n L p : ℕ} (hp : p.Prime)
    (h : p ∣ n.descFactorial L) : ∃ i < L, p ∣ n - i := by
  induction L with
  | zero => simp [hp.not_dvd_one] at h
  | succ L ih =>
    rw [Nat.descFactorial_succ] at h
    obtain hd | hd := hp.dvd_mul.mp h
    · exact ⟨L, by omega, hd⟩
    · obtain ⟨i, hi, hdi⟩ := ih hd
      exact ⟨i, by omega, hdi⟩

end Erdos396R1H2R1H3R2H1R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1.H1 := by
  intro n L p hLn hp hLp hcond
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.add_apply]
    by_cases hdiv : p ∣ n - L
    · have hnot : ¬ p ∣ n.descFactorial L := by
        intro hhit
        obtain ⟨i, hi, hdi⟩ := Erdos396R1H2R1H3R2H1R1H1.desc_hit hp hhit
        have hsub : p ∣ (n - i) - (n - L) := Nat.dvd_sub hdi hdiv
        have hpos : 0 < (n - i) - (n - L) := by omega
        have hle := Nat.le_of_dvd hpos hsub
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnot, Nat.add_zero]
      exact hcond L (by omega) hdiv
    · rw [Nat.factorization_eq_zero_of_not_dvd hdiv, Nat.zero_add]
      exact ih (by omega) (by omega) (fun i hi hd => hcond i (by omega) hd)
