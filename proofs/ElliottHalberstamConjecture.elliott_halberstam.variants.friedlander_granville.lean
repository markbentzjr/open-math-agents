import FormalConjectures.Wikipedia.ElliottHalberstamConjecture

open Nat Finset Real

-- Problem: Elliott–Halberstam conjecture — friedlander granville
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean:73 (declaration ElliottHalberstamConjecture.elliott_halberstam.variants.friedlander_granville)
-- Credit: @senamakel (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open ElliottHalberstamConjecture in
theorem OMA.eh_key (x q : ℕ) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) (hqx : q ≤ x) (hx : x < 2 * q + 1) :
    (1 / 2 : ℝ) ≤ E x q := by
  have : NeZero q := ⟨by omega⟩
  have hb : BddAbove (Set.range fun a : (ZMod q)ˣ => |(x.primeCountingMod q a : ℝ) - x.primeCounting / q.totient|) :=
    (Set.finite_range _).bddAbove
  have h1 : _ ≤ E x q := le_ciSup hb 1
  have h2 : _ ≤ E x q := le_ciSup hb (ZMod.unitOfCoprime 2 (Nat.odd_iff.2 hodd).coprime_two_left)
  rw [ZMod.coe_unitOfCoprime, Nat.primeCountingMod_natCast_eq_card_filter_mod] at h2
  have hn1 : x.primeCountingMod q ((1 : (ZMod q)ˣ) : ZMod q) = 0 := by
    rw [Units.val_one, ← Nat.cast_one, Nat.primeCountingMod_natCast_eq_card_filter_mod,
      Finset.card_eq_zero, filter_eq_empty_iff]
    rintro p hp ⟨hpp, hpm⟩
    rw [mem_Icc] at hp
    rw [mod_eq_of_lt (by omega : 1 < q)] at hpm
    have hp' : p = 1 ∨ p = q + 1 := by
      have h0 := div_add_mod p q
      rw [hpm] at h0
      have hdiv : p / q ≤ 2 := Nat.div_le_of_le_mul (by omega)
      interval_cases h : p / q <;> omega
    rcases hp' with rfl | rfl
    · exact Nat.not_prime_one hpp
    · have := hpp.eq_one_or_self_of_dvd 2 (by omega)
      omega
  rw [hn1] at h1
  have hn2 : 1 ≤ (filter (fun p => p.Prime ∧ p % q = 2 % q) (Icc 1 x)).card :=
    Finset.card_pos.2 ⟨2, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, prime_two, rfl⟩⟩
  have := (abs_le.1 h1).1
  have := (abs_le.1 h2).2
  have : (1 : ℝ) ≤ (filter (fun p => p.Prime ∧ p % q = 2 % q) (Icc 1 x)).card := by exact_mod_cast hn2
  push_cast at *
  linarith

open ElliottHalberstamConjecture in
theorem OMA.solution : type_of% @ElliottHalberstamConjecture.elliott_halberstam.variants.friedlander_granville := by
  intro h
  obtain ⟨C, hC, hb⟩ := h 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (8 * C + 1))
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hN1 := Nat.cast_pos.1 hNp
  have hx := hb (4 * N) (by omega)
  have hlow := sum_le_sum_of_subset_of_nonneg (f := E (4 * N)) (s := (range N).image (fun i => 2 * N + 1 + 2 * i))
    (t := Icc 1 (4 * N)) (fun q hq => by
      simp only [mem_image, mem_range] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      simp only [mem_Icc]; omega) (fun q _ _ => iSup_nonneg fun _ => abs_nonneg _)
  rw [sum_image (by intro a _ b _ hab; simp only at hab; omega)] at hlow
  have hlow2 := sum_le_sum (s := range N) (f := fun _ => (1 / 2 : ℝ)) (g := fun i => E (4 * N) (2 * N + 1 + 2 * i))
    fun i hi => OMA.eh_key _ _ (by simp at hi; omega) (by omega) (by simp at hi; omega) (by simp at hi; omega)
  simp only [sum_const, card_range, nsmul_eq_mul] at hlow2
  have hsum := hlow2.trans (hlow.trans hx)
  rw [rpow_one] at hsum
  have hlog : 8 * C + 1 < Real.log ((4 * N : ℕ) : ℝ) := by
    rw [lt_log_iff_exp_lt (by positivity)]; push_cast; linarith
  have hlpos : 0 < Real.log ((4 * N : ℕ) : ℝ) := by linarith
  rw [le_div_iff₀ hlpos] at hsum
  push_cast at hsum hlog
  nlinarith [mul_lt_mul_of_pos_left hlog hNp]
