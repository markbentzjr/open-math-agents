import OMAStatements.S_oeis_a276270

open OMA.S_oeis_a276270 Polynomial

private theorem prod_residue (l : List ℕ) (h : ∀ q ∈ l, q % 4 = 1) :
    l.prod % 4 = 1 := by
  induction l with
  | nil => decide
  | cons q l ih =>
    have hq := h q (by simp)
    have hl := ih (fun r hr => h r (by simp [hr]))
    rw [List.prod_cons, Nat.mul_mod, hq, hl]

private theorem prime_residue (N : ℕ) : ∃ p, p.Prime ∧ N < p ∧ p % 4 = 3 := by
  let w := 4 * N.factorial - 1
  have hn := Nat.factorial_pos N
  have hw : w % 4 = 3 := by dsimp [w]; omega
  have hpositive : w ≠ 0 := by omega
  have hprod := Nat.prod_primeFactorsList hpositive
  by_contra! hall
  have hu (p : ℕ) (hp : p ∈ w.primeFactorsList) : p % 4 = 1 := by
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have dvd_list : ∀ l : List ℕ, p ∈ l → p ∣ l.prod := by
      intro l
      induction l with
      | nil => simp
      | cons q l ih =>
        simp only [List.mem_cons, List.prod_cons]
        rintro (rfl | hq)
        · exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right (ih hq) _
    have hd : p ∣ w := hprod ▸ dvd_list _ hp
    have hgt : N < p := by
      by_contra! hle
      have hd' : p ∣ 4 * N.factorial := dvd_mul_of_dvd_right
        (Nat.dvd_factorial hprime.pos hle) 4
      have h1 := Nat.dvd_sub hd' hd
      rw [show 4 * N.factorial - w = 1 by dsimp [w]; omega] at h1
      have := Nat.dvd_one.mp h1
      exact hprime.ne_one this
    have htwo : p ≠ 2 := by
      intro hp2
      rw [hp2, Nat.dvd_iff_mod_eq_zero] at hd
      omega
    have hodd := hprime.odd_of_ne_two htwo
    obtain ⟨j, hj⟩ := hodd
    have hnot := hall p hprime hgt
    omega
  have hp := prod_residue w.primeFactorsList hu
  rw [hprod, hw] at hp
  omega

private theorem nonsquare {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) :
    ∀ x : ZMod p, x ^ 2 ≠ -1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  intro x hx
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hsign : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply htwo
    linear_combination -h
  have hne : x ≠ 0 := by
    intro h
    subst x
    norm_num at hx
  have hf := ZMod.pow_card_sub_one_eq_one hne
  have he : p-1 = 2*(p/2) := by omega
  have ho : p/2 = 2*(p/4)+1 := by omega
  rw [he, pow_mul, hx, ho, pow_succ, pow_mul] at hf
  simp at hf
  exact hsign hf

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276270.main) := by
  intro h
  let P : ℤ[X] := (X^2+1)^2
  have hP : 1 ≤ P.natDegree := by
    have hd : (X^2+1 : ℤ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
      simp
    simp [P, natDegree_pow, hd]
  obtain ⟨N, _, hc⟩ := h.2.1 P P hP hP
  obtain ⟨p, hp, hnp, hm⟩ := prime_residue N
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨x, _, y, _, hs⟩ := hc p hp hnp 0
  let A : ZMod p := (x : ZMod p)^2+1
  let B : ZMod p := (y : ZMod p)^2+1
  have he : A^2+B^2 = 0 := by
    simpa [P,A,B] using hs
  by_cases hb : B = 0
  · apply nonsquare hp hm (y : ZMod p)
    change (y : ZMod p)^2+1=0 at hb
    linear_combination hb
  · apply nonsquare hp hm (A/B)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
    linear_combination he