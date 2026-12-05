import OMAStatements.S_oeis_a376929
import Mathlib

open OMA.S_oeis_a376929

namespace OMA.P_oeis_a376929

lemma dpp_mul (a p : ℕ) (ha : Squarefree a) (hp : p.Prime) (hnd : ¬ p ∣ a) :
    DistinctPrimeProduct (a.primeFactors.card + 1) (a * p) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hcop : a.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm
  refine ⟨Nat.squarefree_mul_iff.2 ⟨hcop, ha, hp.squarefree⟩, ?_⟩
  rw [Nat.primeFactors_mul ha0 hp.ne_zero, hp.primeFactors, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_singleton_right]
    intro h
    exact hnd (Nat.dvd_of_mem_primeFactors h)

lemma dpp_step (j a p : ℕ) (ha : DistinctPrimeProduct j a) (hp : p.Prime) (hpa : ¬ p ∣ a) :
    DistinctPrimeProduct (j + 1) (a * p) := by
  have := dpp_mul a p ha.1 hp hpa
  rwa [ha.2] at this

lemma dpp1 : DistinctPrimeProduct 0 1 := ⟨squarefree_one, by simp⟩

lemma d210 : DistinctPrimeProduct 4 210 := by
  have h2 := dpp_step 0 1 2 dpp1 (by norm_num) (by norm_num)
  have h3 := dpp_step 1 _ 3 h2 (by norm_num) (by norm_num)
  have h5 := dpp_step 2 _ 5 h3 (by norm_num) (by norm_num)
  have h7 := dpp_step 3 _ 7 h5 (by norm_num) (by norm_num)
  simpa using h7

lemma d221 : DistinctPrimeProduct 2 221 := by
  have h2 := dpp_step 0 1 13 dpp1 (by norm_num) (by norm_num)
  have h3 := dpp_step 1 _ 17 h2 (by norm_num) (by norm_num)
  simpa using h3

lemma d473 : DistinctPrimeProduct 2 473 := by
  have h2 := dpp_step 0 1 11 dpp1 (by norm_num) (by norm_num)
  have h3 := dpp_step 1 _ 43 h2 (by norm_num) (by norm_num)
  simpa using h3

lemma term_of (n : ℕ) (hp : (104533 * n + 241).Prime) (hq : (99330 * n + 229).Prime)
    (hr : (46410 * n + 107).Prime) : IsTerm (210 * (104533 * n + 241)) := by
  have e1 : 210 * (104533 * n + 241) - 1 = 221 * (99330 * n + 229) := by omega
  have e2 : 210 * (104533 * n + 241) + 1 = 473 * (46410 * n + 107) := by omega
  refine ⟨dpp_step 4 210 _ d210 hp ?_, ?_, ?_⟩
  · intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  · rw [e1]; refine dpp_step 2 221 _ d221 hq ?_
    intro h; have := Nat.le_of_dvd (by norm_num) h
    have hn : n = 0 := by omega
    subst hn; norm_num at h
  · rw [e2]; refine dpp_step 2 473 _ d473 hr ?_
    intro h; have := Nat.le_of_dvd (by norm_num) h
    have hn : n = 0 := by omega
    subst hn; norm_num at h

lemma adm (p : ℕ) (hp : p.Prime) : ∃ n : ℤ, ¬ (p : ℤ) ∣ ∏ i,
    ((![104533, 99330, 46410] : Fin 3 → ℤ) i * n + (![241, 229, 107] : Fin 3 → ℤ) i) := by
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  by_cases h1 : p = 241
  · subst h1; exact ⟨1, by norm_num⟩
  by_cases h2 : p = 229
  · subst h2; exact ⟨1, by norm_num⟩
  by_cases h3 : p = 107
  · subst h3; exact ⟨1, by norm_num⟩
  refine ⟨0, ?_⟩
  intro hd
  have hd' : p ∣ 241 * 229 * 107 := by
    have : ((p : ℤ) ∣ ((241 * 229 * 107 : ℕ) : ℤ)) := by simpa using hd
    exact Int.natCast_dvd_natCast.1 this
  rcases (Nat.Prime.dvd_mul hp).1 hd' with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact h1 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h)
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h)

end OMA.P_oeis_a376929

open OMA.P_oeis_a376929 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376929.main := by
  intro hD
  have hS := hD 3 ![104533, 99330, 46410] ![241, 229, 107]
    (by intro i; fin_cases i <;> norm_num) adm
  have hinj : Set.InjOn (fun n : ℕ => 210 * (104533 * n + 241)) {n : ℕ | ∀ i,
      0 < (![104533, 99330, 46410] : Fin 3 → ℤ) i * n + (![241, 229, 107] : Fin 3 → ℤ) i ∧
      ((![104533, 99330, 46410] : Fin 3 → ℤ) i * n +
        (![241, 229, 107] : Fin 3 → ℤ) i).natAbs.Prime} := by
    intro a _ b _ h
    simp only at h
    omega
  refine (hS.image hinj).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  have h0 := (hn 0).2
  have h1 := (hn 1).2
  have h2 := (hn 2).2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have e0 : ((104533 : ℤ) * n + 241).natAbs = 104533 * n + 241 := by omega
  have e1 : ((99330 : ℤ) * n + 229).natAbs = 99330 * n + 229 := by omega
  have e2 : ((46410 : ℤ) * n + 107).natAbs = 46410 * n + 107 := by omega
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  exact term_of n h0 h1 h2
