import OMAStatements.S_oeis_a147306

namespace OMA.S_oeis_a147306

private theorem witness_admissible : Admissible 1 2303 2304 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, 8, 2, ?_⟩
  decide

private theorem witness_radical : radical (1 * 2303 * 2304) = 1974 := by
  rw [radical, one_mul, show (2303 : ℕ) = 7 ^ 2 * 47 by decide,
    show (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 by decide,
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) (show Nat.Prime 7 by decide),
    (show Nat.Prime 47 by decide).primeFactors,
    Nat.primeFactors_prime_pow (by decide) (show Nat.Prime 2 by decide),
    Nat.primeFactors_prime_pow (by decide) (show Nat.Prime 3 by decide)]
  rfl

private theorem witness_merit : 1 < merit 1 2303 2304 := by
  rw [merit, witness_radical, lt_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private theorem one_lt_radical {n : ℕ} (hn : 1 < n) : 1 < radical n := by
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hmem : p ∈ n.primeFactors := hp.mem_primeFactors hdiv (by omega)
  have hpos : 0 < radical n :=
    Finset.prod_pos (fun _ hq => Nat.pos_of_mem_primeFactors hq)
  have hle : p ≤ radical n := Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hmem)
  exact hp.one_lt.trans_le hle

private theorem exceptional_of_merit {a b c : ℕ} {ε : ℝ}
    (h : IsABCTriple a b c) (hmerit : 1 + ε < merit a b c) :
    (radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ) := by
  obtain ⟨ha, hb, hadd, _⟩ := h
  have hc : 1 < c := by omega
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hprod : 1 < a * b * c :=
    hc.trans_le (Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb))
  have hrad : (1 : ℝ) < (radical (a * b * c) : ℝ) := by
    exact_mod_cast one_lt_radical hprod
  have hradpos := zero_lt_one.trans hrad
  refine (Real.log_lt_log_iff (Real.rpow_pos_of_pos hradpos _) hcpos).mp ?_
  rw [Real.log_rpow hradpos]
  exact (lt_div_iff₀ (Real.log_pos hrad)).mp hmerit

end OMA.S_oeis_a147306

open OMA.S_oeis_a147306 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147306.main := by
  intro habc
  let ε : ℝ := (merit 1 2303 2304 - 1) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith [witness_merit]
  have hthreshold : 1 + ε < merit 1 2303 2304 := by
    dsimp [ε]
    linarith [witness_merit]
  have hfinite := (habc ε hε).image (fun t : ℕ × ℕ × ℕ => t.2.2)
  refine ((Set.finite_Iic (2304 : ℕ)).union hfinite).subset ?_
  intro c hc
  by_cases hsmall : c ≤ 2304
  · exact Or.inl hsmall
  · obtain ⟨a, b, hadm, hrecord⟩ := hc
    have habove := hrecord 1 2303 2304 (lt_of_not_ge hsmall) witness_admissible
    exact Or.inr ⟨(a, b, c), ⟨hadm.1, exceptional_of_merit hadm.1
      (hthreshold.trans habove)⟩, rfl⟩
