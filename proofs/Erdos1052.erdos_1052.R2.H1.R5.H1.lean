import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5

-- Credit: @ptc-prover-bot

/-!
2-adic conservation and harmonic ceiling. From the balance equation
∏_{p^e ∥ n} (1 + p^e) = 2n, every odd prime power contributes a factor 2, so the number of odd
prime factors is at most v₂(n) + 1 (Subbarao–Warren; the counting argument follows the lemma
`card_odd_primeFactors_le` of @adammcarter's reduction Erdos1052.erdos_1052.R1). The odd primes
split as simple primes, repeated primes ≡ 1 mod 4 and repeated primes ≡ 3 mod 4, which gives the
count inequality, and four simple primes force v₂(n) ≥ 3. Dividing the balance equation by
n = ∏ p^e gives ∏_{p | n} (1 + 1/p^e) = 2; the factors outside the repeated odd part are ≥ 1
and one of them (a simple odd prime) is > 1, so the repeated part has product < 2, and
1 + ∑ x ≤ ∏ (1 + x) gives the sum bound. The mod 4 law is the reduction's own lemma.
-/

namespace E10R2H1R5H1

open Finset

lemma one_add_sum_le_prod (x : ℕ → ℚ) (s : Finset ℕ) :
    (∀ i ∈ s, 0 ≤ x i) → 1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih hx
  rw [sum_insert ha, prod_insert ha]
  have hxa : 0 ≤ x a := hx a (mem_insert_self a s)
  have ih' := ih (fun i hi => hx i (mem_insert_of_mem hi))
  have hs : 0 ≤ ∑ i ∈ s, x i := sum_nonneg (fun i hi => hx i (mem_insert_of_mem hi))
  nlinarith

lemma card_odd_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ n.factorization 2 + 1 := by
  have hpos : 0 < n := hn.2
  have h1 := OMA.R_Erdos1052_erdos_1052_R2_H1_R5.balance_eq hn
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  rw [Nat.factorization_def n Nat.prime_two]
  omega

lemma card_split (n : ℕ) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)).card =
      (n.primeFactors.filter (fun p => p ≠ 2)).card := by
  set O := n.primeFactors.filter (fun p => p ≠ 2) with hO
  have hA := Finset.card_filter_add_card_filter_not (s := O) (fun p => n.factorization p = 1)
  set Q := O.filter (fun p => ¬ n.factorization p = 1) with hQ
  have hB := Finset.card_filter_add_card_filter_not (s := Q) (fun p => p % 4 = 1)
  have e1 : O.filter (fun p => n.factorization p = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    ext p; simp only [hO, Finset.mem_filter]; tauto
  have e2 : Q.filter (fun p => p % 4 = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1) := by
    ext p; simp only [hQ, hO, Finset.mem_filter]; tauto
  have e3 : Q.filter (fun p => ¬ p % 4 = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3) := by
    ext p
    simp only [hQ, hO, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hp, hp2⟩, hf⟩, h4⟩
      have hodd : p % 2 = 1 := by
        rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with h | h
        · exact absurd h hp2
        · exact h
      exact ⟨hp, hp2, hf, by omega⟩
    · rintro ⟨hp, hp2, hf, h3⟩
      exact ⟨⟨⟨hp, hp2⟩, hf⟩, by omega⟩
  rw [e1] at hA
  rw [e2, e3] at hB
  omega

lemma prod_all_eq_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p ^ n.factorization p : ℚ)) = 2 := by
  have hpos : 0 < n := hn.2
  have h1 := OMA.R_Erdos1052_erdos_1052_R2_H1_R5.balance_eq hn
  have h2 := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  have c1 : ∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
    exact_mod_cast h1
  have c2 : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast h2
  have hne : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have hstep : ∀ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p ^ n.factorization p : ℚ)) =
      ((1 : ℚ) + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have := hne p hp
    field_simp
    ring
  rw [Finset.prod_congr rfl hstep, Finset.prod_div_distrib, c1, c2]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

theorem main_proof : OMA.R_Erdos1052_erdos_1052_R2_H1_R5.H1 := by
  intro n hn h4
  have hcard := card_odd_le hn
  have hsplit := card_split n
  set f : ℕ → ℚ := fun p => (1 + (1 : ℚ) / (p ^ n.factorization p : ℚ)) with hf
  have hall : ∏ p ∈ n.primeFactors, f p = 2 := prod_all_eq_two hn
  have hfac := Finset.prod_filter_mul_prod_filter_not n.primeFactors
    (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) f
  rw [hall] at hfac
  set P := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f p with hP
  set C := ∏ p ∈ n.primeFactors.filter (fun p => ¬ (p ≠ 2 ∧ n.factorization p ≠ 1)), f p
    with hC
  have hf1 : ∀ p, 1 ≤ f p := by
    intro p
    simp only [hf]
    have : (0 : ℚ) ≤ 1 / ((p : ℚ) ^ n.factorization p) := by positivity
    linarith
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun p _ => le_trans zero_le_one (hf1 p))
  -- a simple odd prime lies outside the repeated part and its factor is > 1
  obtain ⟨p0, hp0⟩ : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨hp0m, hp02, hp0f⟩ := Finset.mem_filter.mp hp0
  have hp0C : p0 ∈ n.primeFactors.filter (fun p => ¬ (p ≠ 2 ∧ n.factorization p ≠ 1)) := by
    rw [Finset.mem_filter]
    exact ⟨hp0m, fun h => h.2 hp0f⟩
  have hfp0 : 1 < f p0 := by
    simp only [hf, hp0f, pow_one]
    have : (0 : ℚ) < (p0 : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp0m).pos
    have : (0 : ℚ) < 1 / (p0 : ℚ) := by positivity
    linarith
  have hrest : 1 ≤ ∏ p ∈ (n.primeFactors.filter
      (fun p => ¬ (p ≠ 2 ∧ n.factorization p ≠ 1))).erase p0, f p := by
    have := Finset.prod_le_prod (s := (n.primeFactors.filter
      (fun p => ¬ (p ≠ 2 ∧ n.factorization p ≠ 1))).erase p0) (f := fun _ => (1 : ℚ)) (g := f)
      (fun _ _ => zero_le_one) (fun p _ => hf1 p)
    simpa using this
  have hC1 : 1 < C := by
    rw [hC, ← Finset.mul_prod_erase _ _ hp0C]
    nlinarith
  have hPlt : P < 2 := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have hsum : 1 + ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (1 : ℚ) / (p ^ n.factorization p : ℚ) ≤ P :=
    one_add_sum_le_prod (fun p => (1 : ℚ) / (p ^ n.factorization p : ℚ)) _
      (fun p _ => by positivity)
  refine ⟨by omega, by omega, hPlt, by linarith, ?_⟩
  intro p hp
  obtain ⟨_, _, _, h41⟩ := Finset.mem_filter.mp hp
  exact OMA.R_Erdos1052_erdos_1052_R2_H1_R5.mod4_one_unitary_factor_mod4 h41 _

end E10R2H1R5H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5.H1 := E10R2H1R5H1.main_proof

