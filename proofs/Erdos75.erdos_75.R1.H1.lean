import OMAReductions.R_Erdos75_erdos_75_R1

/-! Same graph: a subgraph with `n` vertices has a finite vertex set of size `n`, and
`n ^ (1 - ε) ≤ n ^ (1 - 1/k)` once `1/k ≤ ε`. -/

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R1.H1 := by
  rintro ⟨V, G, h1, h2, h3⟩
  refine ⟨V, G, h1, h2, fun ε hε => ?_⟩
  set k : ℕ := ⌈1 / ε⌉₊ + 1 with hk
  have hk1 : 1 ≤ k := by omega
  have hkε : 1 / (k : ℝ) ≤ ε := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have : 1 / ε < k := by
      calc 1 / ε ≤ ⌈1 / ε⌉₊ := Nat.le_ceil _
        _ < k := by rw [hk]; push_cast; linarith
    rw [div_le_iff₀ hkpos]
    rw [div_lt_iff₀ hε] at this
    linarith
  filter_upwards [h3 k hk1, Filter.eventually_ge_atTop 1] with n hn hn1
  intro H hH
  have hfin : H.verts.Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨I, hIS, hI, hcard⟩ := hn hfin.toFinset (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hH)
  refine ⟨I, fun x hx => hfin.mem_toFinset.mp (hIS hx), hI, lt_of_le_of_lt ?_ hcard⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
