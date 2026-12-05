import FormalConjectures.ErdosProblems.«1189»

-- Problem: Erdős Problem 1189 — simpson
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1189.lean:172 (declaration Erdos1189.erdos_1189.variants.simpson)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Simpson's bound for irreducible covering sets, through the theorem of Crittenden and
Vanden Eynden: arithmetic progressions with moduli in `N` that cover `2 ^ N.card` consecutive
integers cover every integer. -/

namespace SimpsonBound

open Polynomial Finset

theorem expsum_vanish {ι : Type*} (s : Finset ι) (b ω : ι → ℂ) (hω : ∀ i ∈ s, ω i ≠ 0) (x : ℤ)
    (h : ∀ z : ℤ, x ≤ z → z < x + s.card → ∑ i ∈ s, b i * ω i ^ z = 0) :
    ∀ z : ℤ, ∑ i ∈ s, b i * ω i ^ z = 0 := by
  classical
  set P := ∏ i ∈ s, (X - C (ω i)) with hP
  have hdeg : P.natDegree = s.card := natDegree_finsetProd_X_sub_C_eq_card s ω
  have hc0 : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_zero_eq_eval_zero, eval_prod]
    exact prod_ne_zero_iff.2 fun i hi => by simpa using hω i hi
  have hroot : ∀ i ∈ s, P.eval (ω i) = 0 := fun i hi => by
    rw [hP, eval_prod]; exact prod_eq_zero hi (by simp)
  have hlead : P.coeff s.card = 1 := by
    rw [← hdeg]; exact (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).coeff_natDegree
  have hrec : ∀ z : ℤ, ∑ t ∈ range (s.card + 1),
      P.coeff t * ∑ i ∈ s, b i * ω i ^ (z + (t : ℤ)) = 0 := by
    intro z
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    have := hroot i hi
    rw [eval_eq_sum_range, hdeg] at this
    calc _ = b i * ω i ^ z * ∑ t ∈ range (s.card + 1), P.coeff t * ω i ^ t := by
          rw [mul_sum]
          exact sum_congr rfl fun t _ => by rw [zpow_add₀ (hω i hi), zpow_natCast]; ring
      _ = 0 := by rw [this, mul_zero]
  have hfwd : ∀ j : ℕ, ∑ i ∈ s, b i * ω i ^ (x + (j : ℤ)) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < s.card
      · exact h _ (by omega) (by omega)
      · rw [not_lt] at hj
        have hr := hrec (x + ((j - s.card : ℕ) : ℤ))
        rw [sum_range_succ, sum_eq_zero, zero_add, hlead, one_mul] at hr
        · rwa [show x + ((j - s.card : ℕ) : ℤ) + (s.card : ℤ) = x + (j : ℤ) by
            rw [Nat.cast_sub hj]; ring] at hr
        · intro t ht
          rw [mem_range] at ht
          rw [show x + ((j - s.card : ℕ) : ℤ) + (t : ℤ) = x + ((j - s.card + t : ℕ) : ℤ) by
            push_cast; ring, ih _ (by omega), mul_zero]
  have hall : ∀ j : ℕ, ∀ z : ℤ, x - j ≤ z → ∑ i ∈ s, b i * ω i ^ z = 0 := by
    intro j
    induction j with
    | zero =>
      intro z hz
      rw [show z = x + ((z - x).toNat : ℤ) by rw [Int.toNat_of_nonneg (by simpa using hz)]; ring]
      exact hfwd _
    | succ j ih =>
      intro z hz
      by_cases hz' : x - j ≤ z
      · exact ih z hz'
      · have hr := hrec z
        rw [sum_range_succ', sum_eq_zero, zero_add] at hr
        · simpa [hc0] using hr
        · intro t _
          rw [ih _ (by push_cast at hz ⊢; omega), mul_zero]
  intro z
  refine hall (x - z).toNat z ?_
  have := Int.self_le_toNat (x - z)
  omega

/-- Crittenden--Vanden Eynden: residue classes with moduli in `N` that cover `2 ^ N.card`
consecutive integers cover all the integers. -/
theorem covers_of_covers_window (N : Finset ℕ) (hpos : ∀ m ∈ N, 0 < m) (a : ℕ → ℤ) (x : ℤ)
    (hcov : ∀ z : ℤ, x ≤ z → z < x + 2 ^ N.card → ∃ m ∈ N, z ≡ a m [ZMOD m]) :
    ∀ z : ℤ, ∃ m ∈ N, z ≡ a m [ZMOD m] := by
  classical
  obtain ⟨ζ, hζ, hne⟩ : ∃ ζ : ℕ → ℂ, (∀ m ∈ N, IsPrimitiveRoot (ζ m) m) ∧ ∀ m, ζ m ≠ 0 :=
    ⟨fun m => Complex.exp (2 * Real.pi * Complex.I / m),
      fun m hm => Complex.isPrimitiveRoot_exp m (hpos m hm).ne', fun m => Complex.exp_ne_zero _⟩
  have hiff : ∀ z : ℤ, (∃ m ∈ N, z ≡ a m [ZMOD m]) ↔ ∏ m ∈ N, (1 - ζ m ^ (z - a m)) = 0 := by
    intro z
    rw [prod_eq_zero_iff]
    refine exists_congr fun m => and_congr_right fun hm => ?_
    rw [sub_eq_zero, eq_comm, (hζ m hm).zpow_eq_one_iff_dvd, Int.modEq_iff_dvd, dvd_sub_comm]
  have hexp : ∀ z : ℤ, ∏ m ∈ N, (1 - ζ m ^ (z - a m))
      = ∑ t ∈ N.powerset, (∏ m ∈ t, (-(ζ m ^ (-a m)))) * (∏ m ∈ t, ζ m) ^ z := by
    intro z
    rw [prod_congr rfl fun m _ => show 1 - ζ m ^ (z - a m) = -(ζ m ^ (-a m)) * ζ m ^ z + 1 by
      rw [sub_eq_add_neg z, zpow_add₀ (hne m)]; ring, prod_add]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_const_one, mul_one, prod_mul_distrib, prod_zpow]
  have key := expsum_vanish N.powerset (fun t => ∏ m ∈ t, (-(ζ m ^ (-a m)))) (fun t => ∏ m ∈ t, ζ m)
    (fun t _ => prod_ne_zero_iff.2 fun m _ => hne m) x (by
      intro z hz1 hz2
      rw [← hexp, ← hiff]
      apply hcov z hz1
      simpa [card_powerset] using hz2)
  intro z
  rw [hiff, hexp]
  exact key z

end SimpsonBound

theorem OMA.solution : type_of% @Erdos1189.erdos_1189.variants.simpson := by
  intro M hM n hn
  obtain ⟨⟨hgt, a, ha⟩, hirr⟩ := hM
  by_contra hlt
  rw [not_le] at hlt
  apply hirr (M.erase n) (Finset.erase_ssubset hn)
  refine ⟨fun m hm => hgt m (Finset.mem_of_mem_erase hm), a, ?_⟩
  apply SimpsonBound.covers_of_covers_window (M.erase n)
    (fun m hm => by have := hgt m (Finset.mem_of_mem_erase hm); omega) a (a n + 1)
  intro z hz1 hz2
  obtain ⟨m, hm, hmz⟩ := ha z
  refine ⟨m, Finset.mem_erase.mpr ⟨?_, hm⟩, hmz⟩
  rintro rfl
  rw [Finset.card_erase_of_mem hn] at hz2
  have hd : (m : ℤ) ∣ z - a m := Int.modEq_iff_dvd.mp hmz.symm
  have h1 := Int.le_of_dvd (by omega) hd
  have h2 : ((2 : ℤ) ^ (M.card - 1)) < m := by exact_mod_cast hlt
  omega

