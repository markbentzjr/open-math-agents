import OMAStatements.S_oeis_a344083

open OMA.S_oeis_a344083

private theorem polygonal_two {k : ℕ} (hk : 3 ≤ k) : polygonal k 2 = k := by
  have hchoose : Nat.choose 2 2 = 1 := by decide
  simp only [polygonal, hchoose, Nat.mul_one]
  omega

private theorem polygonal_order_exists {m : ℕ} (hm : 3 ≤ m) :
    ∃ k : ℕ, 3 ≤ k ∧ ∃ i : ℕ, 1 ≤ i ∧ polygonal k i = m :=
  ⟨m, hm, 2, by decide, polygonal_two hm⟩

private theorem index_spec {m : ℕ} (hm : 3 ≤ m) :
    3 ≤ leastOrder m ∧ 1 ≤ f m ∧ polygonal (leastOrder m) (f m) = m := by
  classical
  have hex := polygonal_order_exists hm
  have hk : 3 ≤ leastOrder m ∧ ∃ i : ℕ, 1 ≤ i ∧ polygonal (leastOrder m) i = m := by
    simpa only [leastOrder, dif_pos hex] using Nat.find_spec hex
  obtain ⟨i, hi, hvalue⟩ := hk.2
  have hw : ∃ j : ℕ, 3 ≤ leastOrder m ∧ 1 ≤ j ∧ polygonal (leastOrder m) j = m :=
    ⟨i, hk.1, hi, hvalue⟩
  simpa only [f, dif_pos hw] using Nat.find_spec hw

private theorem leastOrder_le {m k i : ℕ} (hk : 3 ≤ k) (hi : 1 ≤ i)
    (hki : polygonal k i = m) : leastOrder m ≤ k := by
  classical
  have hw : 3 ≤ k ∧ ∃ j : ℕ, 1 ≤ j ∧ polygonal k j = m := ⟨hk, i, hi, hki⟩
  have hex : ∃ k : ℕ, 3 ≤ k ∧ ∃ j : ℕ, 1 ≤ j ∧ polygonal k j = m := ⟨k, hw⟩
  simpa only [leastOrder, dif_pos hex] using Nat.find_min' hex hw

private theorem two_le_index {m : ℕ} (hm : 3 ≤ m) : 2 ≤ f m := by
  obtain ⟨_, hi, he⟩ := index_spec hm
  by_contra! h
  have hone : f m = 1 := by omega
  rw [hone] at he
  have hpoly : polygonal (leastOrder m) 1 = 1 := by simp [polygonal, Nat.choose]
  omega

private theorem polygonal_ge_order_add_three {k i : ℕ} (hk : 3 ≤ k) (hi : 3 ≤ i) :
    k + 3 ≤ polygonal k i := by
  have hchoose : 3 ≤ Nat.choose i 2 :=
    (show Nat.choose 3 2 = 3 from by decide) ▸ Nat.choose_le_choose 2 hi
  have hmul := Nat.mul_le_mul_left (k - 2) hchoose
  unfold polygonal
  omega

private theorem index_two_iff {m : ℕ} (hm : 3 ≤ m) : f m = 2 ↔ inA090467 m := by
  obtain ⟨hk, _, hvalue⟩ := index_spec hm
  constructor
  · intro hf
    refine ⟨by omega, ?_⟩
    rintro ⟨k, i, hk', hi, hki⟩
    have hlt := polygonal_ge_order_add_three hk' hi
    have hmin := leastOrder_le hk' (by omega) hki
    rw [hf, polygonal_two hk] at hvalue
    omega
  · intro hterm
    have hmin := two_le_index hm
    by_contra hne
    exact hterm.2 ⟨leastOrder m, f m, hk, by omega, hvalue⟩

private theorem small_members {m : ℕ} (hm : 0 < m) (hm' : m < 6) : inA090467 m := by
  refine ⟨hm, ?_⟩
  rintro ⟨k, i, hk, hi, he⟩
  have hbound := polygonal_ge_order_add_three hk hi
  omega

private theorem square_mod_three (n : ℕ) :
    n ^ 2 % 3 = if n % 3 = 0 then 0 else 1 := by
  rw [Nat.pow_mod n 2 3]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  generalize n % 3 = r at hlt ⊢
  interval_cases r <;> decide

private theorem leg_divisible_by_three {x y z : ℕ} (he : x ^ 2 + y ^ 2 = z ^ 2) :
    3 ∣ x ∨ 3 ∣ y := by
  have hmod : (x ^ 2 + y ^ 2) % 3 = z ^ 2 % 3 := congrArg (· % 3) he
  rw [Nat.add_mod, square_mod_three x, square_mod_three y, square_mod_three z] at hmod
  simp only [Nat.dvd_iff_mod_eq_zero]
  by_contra! h
  rw [if_neg h.1, if_neg h.2] at hmod
  split at hmod <;> norm_num at hmod

private theorem three_of_member_of_dvd {m : ℕ} (hm : inA090467 m) (hdiv : 3 ∣ m) :
    m = 3 := by
  obtain ⟨t, ht⟩ := hdiv
  have hpos := hm.1
  by_contra hne
  have ht' : 2 ≤ t := by omega
  apply hm.2
  refine ⟨t + 1, 3, by omega, by decide, ?_⟩
  have hchoose : Nat.choose 3 2 = 3 := by decide
  simp only [polygonal, hchoose]
  omega

private theorem other_leg_of_three {b z : ℕ} (hb : 0 < b)
    (he : 3 ^ 2 + b ^ 2 = z ^ 2) : b = 4 ∧ z = 5 := by
  have hlt : b < z := by
    by_contra! hle
    have hsq := Nat.pow_le_pow_left hle 2
    omega
  have hsq := Nat.pow_le_pow_left (show b + 1 ≤ z by omega) 2
  have hb' : b ≤ 4 := by nlinarith
  have hz : z ≤ 5 := by
    by_contra! h
    have hb2 := Nat.pow_le_pow_left hb' 2
    have hz2 := Nat.pow_le_pow_left h 2
    norm_num at hb2 hz2 he
    omega
  interval_cases b <;> interval_cases z <;> norm_num at *

private theorem triple_unique {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (he : x ^ 2 + y ^ 2 = z ^ 2)
    (hm : inA090467 x ∧ inA090467 y ∧ inA090467 z) :
    x = 3 ∧ y = 4 ∧ z = 5 := by
  rcases leg_divisible_by_three he with hdiv | hdiv
  · have hx3 := three_of_member_of_dvd hm.1 hdiv
    rw [hx3] at he
    exact ⟨hx3, other_leg_of_three (by omega) he⟩
  · have hy3 := three_of_member_of_dvd hm.2.1 hdiv
    rw [hy3, add_comm] at he
    obtain ⟨hx4, _⟩ := other_leg_of_three hx he
    omega

private theorem triple_side_bounds {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (he : x ^ 2 + y ^ 2 = z ^ 2) : 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z := by
  have hlt : y < z := by
    by_contra! hle
    have hsq := Nat.pow_le_pow_left hle 2
    have hpos : 0 < x ^ 2 := by positivity
    omega
  have hsq := Nat.pow_le_pow_left (show y + 1 ≤ z by omega) 2
  have hx' : 3 ≤ x := by
    by_contra! h
    interval_cases x <;> norm_num at he <;> nlinarith
  omega

private theorem triple_equation {x y z : ℕ} (ht : listedTriple x y z) :
    x ^ 2 + y ^ 2 = z ^ 2 := by
  have he := ht.2.2.2
  unfold PythagoreanTriple at he
  rw [pow_two, pow_two, pow_two]
  exact_mod_cast he

private theorem score_six_iff {x y z : ℕ} (ht : listedTriple x y z) :
    score x y z = 6 ↔ inA090467 x ∧ inA090467 y ∧ inA090467 z := by
  have he := triple_equation ht
  obtain ⟨hx, hxy, _, _⟩ := ht
  obtain ⟨hx3, hy3, hz3⟩ := triple_side_bounds hx hxy he
  have hix := two_le_index hx3
  have hiy := two_le_index hy3
  have hiz := two_le_index hz3
  unfold score
  rw [← index_two_iff hx3, ← index_two_iff hy3, ← index_two_iff hz3]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a344083.main := by
  intro x y z
  have hmembers : (listedTriple x y z ∧ inA090467 x ∧ inA090467 y ∧ inA090467 z) ↔
      x = 3 ∧ y = 4 ∧ z = 5 := by
    constructor
    · rintro ⟨ht, hm⟩
      exact triple_unique ht.1 ht.2.1 (triple_equation ht) hm
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨?_, small_members (by decide) (by decide), small_members (by decide) (by decide),
        small_members (by decide) (by decide)⟩
      norm_num [listedTriple, PythagoreanTriple]
  exact ⟨(and_congr_right score_six_iff).trans hmembers, hmembers⟩
