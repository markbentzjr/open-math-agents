import OMAStatements.S_oeis_a338196

open OMA.S_oeis_a338196

private theorem start_le_maximum (h : Collatz) (x : ℕ+) : (x : ℕ) ≤ orbitMaximum h x := by
  have hzero : 0 ∈ Finset.range (Nat.find (h x) + 1) :=
    Finset.mem_range.mpr (Nat.succ_pos _)
  change orbit x 0 ≤ (Finset.range (Nat.find (h x) + 1)).sup (orbit x)
  exact Finset.le_sup hzero

private theorem key_lt_of_max_lt (h : Collatz) (x y : ℕ+)
    (hmax : orbitMaximum h x < orbitMaximum h y) : key h x < key h y := by
  have hstart := start_le_maximum h x
  have hnext : (orbitMaximum h x + 1) ^ 2 ≤ orbitMaximum h y ^ 2 :=
    Nat.pow_le_pow_left (Nat.succ_le_of_lt hmax) 2
  have hsquare : (orbitMaximum h x + 1) ^ 2 =
      orbitMaximum h x ^ 2 + 2 * orbitMaximum h x + 1 := by ring
  unfold key
  omega

private theorem key_lt_key_iff (h : Collatz) (x y : ℕ+) :
    key h x < key h y ↔
      orbitMaximum h x < orbitMaximum h y ∨
        (orbitMaximum h x = orbitMaximum h y ∧ (x : ℕ) < (y : ℕ)) := by
  rcases lt_trichotomy (orbitMaximum h x) (orbitMaximum h y) with hlt | heq | hgt
  · simp [hlt, key_lt_of_max_lt h x y hlt]
  · simp [key, heq]
  · simp [not_lt_of_ge hgt.le, ne_of_gt hgt, not_lt_of_ge (key_lt_of_max_lt h y x hgt).le]

private theorem key_injective (h : Collatz) : Function.Injective (key h) := by
  intro x y hxy
  have hforward := mt (key_lt_key_iff h x y).mpr (not_lt_of_ge hxy.ge)
  have hbackward := mt (key_lt_key_iff h y x).mpr (not_lt_of_ge hxy.le)
  exact Subtype.ext (by change (x : ℕ) = (y : ℕ); omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a338196.main := by
  intro h
  have hinjective := key_injective h
  have hinfinite : (Set.ofPred (· ∈ Set.range (key h))).Infinite :=
    Set.infinite_range_of_injective hinjective
  have key_a (n : ℕ+) : key h (a h n) = Nat.nth (· ∈ Set.range (key h)) n.natPred :=
    Function.invFun_eq (Nat.nth_mem_of_infinite hinfinite n.natPred)
  constructor
  · intro m n hmn
    apply PNat.natPred_injective
    apply Nat.nth_injective hinfinite
    rw [← key_a m, ← key_a n, hmn]
  · intro x
    have hx : key h x ∈ Set.range (Nat.nth (· ∈ Set.range (key h))) := by
      rw [Nat.range_nth_of_infinite hinfinite]
      exact ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := hx
    refine ⟨i.succPNat, hinjective ?_⟩
    rw [key_a, Nat.natPred_succPNat, hi]
