import OMAStatements.S_oeis_a293559
import Mathlib

open OMA.S_oeis_a293559

open Polynomial

theorem a293559_nt (n d a b : ℕ) (hd0 : 0 < d) (hdn : d < n)
    (hab : Nat.Coprime a b) (h : a ^ n * n ^ d = (n + 1) ^ d * b ^ n) : False := by
  have hn0 : 0 < n := by omega
  have hcop : Nat.Coprime (n ^ d) ((n + 1) ^ d) := by
    apply Nat.Coprime.pow
    simp
  have hab' : Nat.Coprime (a ^ n) (b ^ n) := Nat.Coprime.pow _ _ hab
  have h1 : b ^ n ∣ n ^ d := by
    have : b ^ n ∣ a ^ n * n ^ d := ⟨(n + 1) ^ d, by rw [h]; ring⟩
    exact hab'.symm.dvd_of_dvd_mul_left this
  have h2 : n ^ d ∣ b ^ n := by
    have : n ^ d ∣ (n + 1) ^ d * b ^ n := ⟨a ^ n, by rw [← h]; ring⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hB : b ^ n = n ^ d := Nat.dvd_antisymm h1 h2
  have hA : a ^ n = (n + 1) ^ d := by
    rw [hB] at h
    have : 0 < n ^ d := by positivity
    exact Nat.eq_of_mul_eq_mul_right this (by rw [h, mul_comm])
  -- b < n
  have hbn : b < n := by
    have : b ^ n < n ^ n := by
      rw [hB]; exact Nat.pow_lt_pow_right (by omega) hdn
    exact lt_of_pow_lt_pow_left₀ n (by omega) this
  have hba : b < a := by
    have : b ^ n < a ^ n := by
      rw [hA, hB]; exact Nat.pow_lt_pow_left (by omega) (by omega)
    exact lt_of_pow_lt_pow_left₀ n (by omega) this
  have hkey : a * n < b * (n + 1) := by
    have : (a * n) ^ n < (b * (n + 1)) ^ n := by
      rw [mul_pow, mul_pow, hA, hB]
      have e1 : n ^ n = n ^ d * n ^ (n - d) := by rw [← pow_add]; congr 1; omega
      have e2 : (n + 1) ^ n = (n + 1) ^ d * (n + 1) ^ (n - d) := by rw [← pow_add]; congr 1; omega
      rw [e1, e2]
      have : n ^ (n - d) < (n + 1) ^ (n - d) := Nat.pow_lt_pow_left (by omega) (by omega)
      have hp : 0 < (n + 1) ^ d * n ^ d := by positivity
      nlinarith
    exact lt_of_pow_lt_pow_left₀ n (by omega) this
  nlinarith

theorem a293559_irrQ (n : ℕ) (hn : 1 ≤ n) :
    Irreducible (X ^ n - C (((n : ℚ) + 1) / n)) := by
  set c : ℚ := ((n : ℚ) + 1) / n with hc
  have hmon : (X ^ n - C c).Monic := monic_X_pow_sub_C c (by omega)
  have hdeg : (X ^ n - C c).natDegree = n := natDegree_X_pow_sub_C
  rw [hmon.irreducible_iff_natDegree]
  refine ⟨fun h1 => by rw [h1] at hdeg; simp at hdeg; omega, ?_⟩
  intro f g hf hg hfg
  by_contra hne
  push Not at hne
  have hsum : f.natDegree + g.natDegree = n := by
    rw [← hdeg, ← hfg, hf.natDegree_mul hg]
  set d := f.natDegree with hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero hne.1
  have hdn : d < n := by have := Nat.pos_of_ne_zero hne.2; omega
  -- go to ℂ
  set F : ℂ[X] := f.map (algebraMap ℚ ℂ) with hF
  have hFm : F.Monic := hf.map _
  have hFd : F.natDegree = d := by rw [hF, natDegree_map]
  have hspl : F.Splits := IsAlgClosed.splits F
  have hroot : ∀ z ∈ F.roots, z ^ n = (c : ℂ) := by
    intro z hz
    have hz0 : F.eval z = 0 := (mem_roots hFm.ne_zero).mp hz
    have : ((X ^ n - C c).map (algebraMap ℚ ℂ)).eval z = 0 := by
      rw [← hfg, Polynomial.map_mul, eval_mul, ← hF, hz0, zero_mul]
    simp at this
    rw [sub_eq_zero] at this
    simpa using this
  have hcard : F.roots.card = d := by rw [← hspl.natDegree_eq_card_roots, hFd]
  have hprod : F.roots.prod ^ n = (c : ℂ) ^ d := by
    have e : F.roots.prod ^ n = (F.roots.map (fun z => z ^ n)).prod := by
      rw [Multiset.prod_map_pow, Multiset.map_id']
    rw [e, Multiset.map_congr rfl hroot]
    simp [hcard]
  have h0 : F.coeff 0 = (-1) ^ d * F.roots.prod := by
    rw [hspl.coeff_zero_eq_prod_roots_of_monic hFm, hFd]
  set t : ℚ := (-1) ^ d * f.coeff 0 with ht
  have htC : (t : ℂ) = F.roots.prod := by
    have : F.coeff 0 = ((f.coeff 0 : ℚ) : ℂ) := by rw [hF, coeff_map]; rfl
    rw [ht]
    push_cast
    rw [← this, h0, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have htq : t ^ n = c ^ d := by
    have : ((t ^ n : ℚ) : ℂ) = ((c ^ d : ℚ) : ℂ) := by push_cast; rw [htC, hprod]
    exact_mod_cast this
  -- number theory
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have key : t ^ n * (n : ℚ) ^ d = ((n : ℚ) + 1) ^ d := by
    rw [htq, hc, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn0)]
  have hnum := Rat.num_div_den t
  set a := t.num with ha
  set b := t.den with hb
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  rw [← hnum, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hb0)] at key
  have keyZ : a ^ n * ((n : ℕ) : ℤ) ^ d = (((n + 1 : ℕ)) : ℤ) ^ d * (b : ℤ) ^ n := by
    push_cast; exact_mod_cast key
  have keyN : a.natAbs ^ n * n ^ d = (n + 1) ^ d * b ^ n := by
    have := congrArg Int.natAbs keyZ
    have e1 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    simpa [Int.natAbs_mul, Int.natAbs_pow, e1] using this
  exact a293559_nt n d a.natAbs b hd0 hdn t.reduced keyN

theorem a293559_irr (n : ℕ) (hn : 1 ≤ n) :
    Irreducible (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)) := by
  have hprim : (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)).IsPrimitive := by
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h0 := hr 0
    have h1 := hr n
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C] at h0 h1
    have hn0 : n ≠ 0 := by omega
    have hn0' : (0 : ℕ) ≠ n := by omega
    simp [hn0, hn0'] at h0 h1
    apply isUnit_of_dvd_one
    have : r ∣ -(-1 + -(n : ℤ)) - n := dvd_sub (dvd_neg.mpr h0) h1
    have e : -(-1 + -(n : ℤ)) - n = 1 := by ring
    rw [e] at this
    exact this
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm : (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)).map (Int.castRingHom ℚ) =
      C (n : ℚ) * (X ^ n - C (((n : ℚ) + 1) / n)) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hn0]
    simp
  rw [hm, irreducible_isUnit_mul (isUnit_C.mpr (Ne.isUnit hn0))]
  exact a293559_irrQ n hn

theorem OMA.solution : type_of% @OMA.S_oeis_a293559.main := by
  intro H n hn
  let f : Fin 2 → Polynomial ℤ := ![X, C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)]
  have hirr : ∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff := by
    intro i
    fin_cases i
    · simp [f, irreducible_X]
    · refine ⟨a293559_irr n hn, ?_⟩
      have hn0 : n ≠ 0 := by omega
      have : (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)).leadingCoeff = (n : ℤ) := by
        rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_C_mul_X_pow]
        rw [degree_C_mul_X_pow n (by exact_mod_cast hn0)]
        exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.pos_of_ne_zero hn0)
      change 0 < (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)).leadingCoeff
      rw [this]
      omega
  have hloc : ∀ q : ℕ, q.Prime → ∃ m : ℤ, ¬ (q : ℤ) ∣ ∏ i, (f i).eval m := by
    intro q hq
    refine ⟨1, ?_⟩
    simp [f, Fin.prod_univ_two]
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    exact hq.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨m, hm⟩ := (H 2 f hirr hloc).nonempty
  have h0 := hm 0
  have h1 := hm 1
  simp [f] at h0 h1
  refine ⟨m, h0.2, ?_⟩
  obtain ⟨hpos, hpr⟩ := h1
  have hm1 : 1 ≤ m ^ n := Nat.one_le_pow _ _ h0.2.pos
  have hN : n + 1 < n * m ^ n := by exact_mod_cast hpos
  have e2 : n * (m ^ n - 1) - 1 = n * m ^ n - (n + 1) := by rw [Nat.mul_sub, mul_one]; omega
  have e : (n * (m ^ n - 1) - 1 : ℕ) = ((n : ℤ) * m ^ n - (n + 1)).natAbs := by
    rw [e2, ← Int.natCast_inj, Int.natCast_natAbs, abs_of_pos (by linarith), Nat.cast_sub hN.le]
    push_cast
    ring
  rw [e]
  exact hpr
