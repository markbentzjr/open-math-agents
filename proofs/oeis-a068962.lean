import OMAStatements.S_oeis_a068962

-- Problem: A068962: Number of successive terms of A028356 that add to n; or length of n-th term of A028355.
-- Upstream: formal-conjectures statements/oeis-a068962.lean:0 (declaration OMA.S_oeis_a068962.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: S is strictly increasing with S(m+6) = S(m) + 15. Every triangular number
-- T(n) = n(n+1)/2 is a value S(p(n)) (checked for n < 15, and T(n+15) = T(n) + 15(n+8) gives
-- S(p(n) + 6(n+8)) = T(n+15)), so p(n+15) = p(n) + 6(n+8) by injectivity. The set counted by
-- a(n) is the interval (p(n-1), p(n)], so a(n) = p(n) - p(n-1) and a(n+15) = a(n) + 6 for
-- n >= 1. The recurrence follows, and the g.f. by comparing coefficients with a(0..16).

open OMA.S_oeis_a068962 in
theorem OMA.solution : type_of% @OMA.S_oeis_a068962.main := by
  have hS1 : ∀ m, S (m + 1) = S m + c m := by
    intro m
    unfold S
    exact Finset.sum_range_succ c m
  have hc6 : ∀ i, c (i + 6) = c i := by
    intro i
    unfold c
    rw [Nat.add_mod_right]
  have hcmod : ∀ i, c i = c (i % 6) := by
    intro i
    unfold c
    rw [Nat.mod_mod]
  have hcpos : ∀ i, 1 ≤ c i := by
    intro i
    rw [hcmod i]
    obtain ⟨r, hr, hri⟩ : ∃ r, r < 6 ∧ i % 6 = r := ⟨i % 6, Nat.mod_lt i (by norm_num), rfl⟩
    rw [hri]
    interval_cases r <;> decide
  have hblock : ∀ m, c m + c (m + 1) + c (m + 2) + c (m + 3) + c (m + 4) + c (m + 5) = 15 := by
    intro m
    induction m with
    | zero => decide
    | succ k ih =>
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega,
        show k + 1 + 3 = k + 4 by omega, show k + 1 + 4 = k + 5 by omega,
        show k + 1 + 5 = k + 6 by omega, hc6 k]
      omega
  have hS6 : ∀ m, S (m + 6) = S m + 15 := by grind
  have hS6j : ∀ j m, S (m + 6 * j) = S m + 15 * j := by
    intro j
    induction j with
    | zero =>
      intro m
      simp
    | succ k ih =>
      intro m
      rw [show m + 6 * (k + 1) = m + 6 * k + 6 by ring, hS6, ih]
      omega
  have hSmono : StrictMono S := by
    apply strictMono_nat_of_lt_succ
    intro m
    rw [hS1]
    have := hcpos m
    omega
  have hSge : ∀ m, m ≤ S m := by
    intro m
    induction m with
    | zero => omega
    | succ k ih =>
      rw [hS1]
      have := hcpos k
      omega
  have hT : ∀ n, (n + 15) * (n + 15 + 1) / 2 = n * (n + 1) / 2 + 15 * (n + 8) := by grind
  have hpos : ∀ n, ∃ m, S m = n * (n + 1) / 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n 15 with hn | hn
      · interval_cases n
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩
        · exact ⟨4, by decide⟩
        · exact ⟨6, by decide⟩
        · exact ⟨9, by decide⟩
        · exact ⟨11, by decide⟩
        · exact ⟨15, by decide⟩
        · exact ⟨18, by decide⟩
        · exact ⟨22, by decide⟩
        · exact ⟨27, by decide⟩
        · exact ⟨32, by decide⟩
        · exact ⟨37, by decide⟩
        · exact ⟨42, by decide⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 15 ≤ n)
        obtain ⟨m, hm⟩ := ih k (by omega)
        exact ⟨m + 6 * (k + 8), by rw [hS6j, hm, hT]⟩
  choose p hp using hpos
  have hpv : ∀ n w, S w = n * (n + 1) / 2 → p n = w :=
    fun n w h => hSmono.injective ((hp n).trans h.symm)
  have hpstep : ∀ n, p (n + 15) = p n + 6 * (n + 8) := by aesop
  have hpmono : ∀ n, p n ≤ p (n + 1) := by
    intro n
    rw [← hSmono.le_iff_le, hp, hp]
    have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega
  have ha : ∀ n, 1 ≤ n → a n = p n - p (n - 1) := by
    intro n hn
    have e1 : (n - 1) * n / 2 = S (p (n - 1)) := by grind
    have e2 : n * (n + 1) / 2 = S (p n) := (hp n).symm
    have h1 : p n ≤ S (p n) := hSge (p n)
    rw [← Nat.card_Ioc (p (n - 1)) (p n)]
    unfold a
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    rw [e1, e2, hSmono.lt_iff_lt, hSmono.le_iff_le]
    constructor
    · omega
    · omega
  have hshift : ∀ n, 1 ≤ n → a (n + 15) = a n + 6 := by grind
  have p0 : p 0 = 0 := hpv 0 0 (by decide)
  have p1 : p 1 = 1 := hpv 1 1 (by decide)
  have p2 : p 2 = 2 := hpv 2 2 (by decide)
  have p3 : p 3 = 3 := hpv 3 3 (by decide)
  have p4 : p 4 = 4 := hpv 4 4 (by decide)
  have p5 : p 5 = 6 := hpv 5 6 (by decide)
  have p6 : p 6 = 9 := hpv 6 9 (by decide)
  have p7 : p 7 = 11 := hpv 7 11 (by decide)
  have p8 : p 8 = 15 := hpv 8 15 (by decide)
  have p9 : p 9 = 18 := hpv 9 18 (by decide)
  have p10 : p 10 = 22 := hpv 10 22 (by decide)
  have p11 : p 11 = 27 := hpv 11 27 (by decide)
  have p12 : p 12 = 32 := hpv 12 32 (by decide)
  have p13 : p 13 = 37 := hpv 13 37 (by decide)
  have p14 : p 14 = 42 := hpv 14 42 (by decide)
  have p15 : p 15 = 48 := hpv 15 48 (by decide)
  have p16 : p 16 = 55 := hpv 16 55 (by decide)
  have a0 : a 0 = 0 := by decide
  have a1 : a 1 = 1 := by grind
  have a2 : a 2 = 1 := by grind
  have a3 : a 3 = 1 := by grind
  have a4 : a 4 = 1 := by grind
  have a5 : a 5 = 2 := by grind
  have a6 : a 6 = 3 := by grind
  have a7 : a 7 = 2 := by grind
  have a8 : a 8 = 4 := by grind
  have a9 : a 9 = 3 := by grind
  have a10 : a 10 = 4 := by grind
  have a11 : a 11 = 5 := by grind
  have a12 : a 12 = 5 := by grind
  have a13 : a 13 = 5 := by grind
  have a14 : a 14 = 5 := by grind
  have a15 : a 15 = 6 := by grind
  have a16 : a 16 = 7 := by grind
  refine ⟨fun n hn => ?_, ?_⟩
  · grind
  · have e : PowerSeries.mk (fun n => (a n : ℚ)) *
        (PowerSeries.X ^ 16 - PowerSeries.X ^ 15 - PowerSeries.X + 1) =
        PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X ^ 16
          - PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X ^ 15
          - PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X ^ 1
          + PowerSeries.mk (fun n => (a n : ℚ)) := by
      ring
    have e2 : (PowerSeries.X * (PowerSeries.X ^ 14 + PowerSeries.X ^ 10 + PowerSeries.X ^ 9 -
        PowerSeries.X ^ 8 + 2 * PowerSeries.X ^ 7 - PowerSeries.X ^ 6 + PowerSeries.X ^ 5 +
        PowerSeries.X ^ 4 + 1) : PowerSeries ℚ) =
        PowerSeries.X ^ 15 + PowerSeries.X ^ 11 + PowerSeries.X ^ 10 - PowerSeries.X ^ 9 +
          PowerSeries.X ^ 8 + PowerSeries.X ^ 8 - PowerSeries.X ^ 7 +
          PowerSeries.X ^ 6 + PowerSeries.X ^ 5 + PowerSeries.X ^ 1 := by
      ring
    rw [e, e2]
    ext m
    simp only [map_add, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow]
    rcases Nat.lt_or_ge m 17 with hm | hm
    · interval_cases m <;>
        norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 17 ≤ m)
      simp (disch := omega) only [if_pos, if_neg, show k + 17 - 1 = k + 1 + 15 by omega, show k + 17 = k + 2 + 15 by omega, hshift (k + 1) (by omega), hshift (k + 2) (by omega), Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
      push_cast
      ring
