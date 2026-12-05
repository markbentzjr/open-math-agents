import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1: for Q empty the sum b is 0, so b + 7 = 7.

namespace OMA.P_Erdos1052_emptyQ

theorem step : ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) →
    let b := ∑ p ∈ Q, (p + 1).factorization 2
    Odd (b + 7) → (b + 7).factorization 3 = 1 →
    (∑ p ∈ Q, (p + 1).factorization 3) = 3 →
    (2 ^ (b + 7) + 1) * (∏ p ∈ Q, (p + 1)) = 2 ^ b * 243 * (∏ p ∈ Q, p) →
    Q = ∅ → b + 7 ≤ 7 := by
  intro Q _ b _ _ _ _ he
  have hb : b = 0 := by
    simp [b, he]
  omega

end OMA.P_Erdos1052_emptyQ

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_emptyQ.step
