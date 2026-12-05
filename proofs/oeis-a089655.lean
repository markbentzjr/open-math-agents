import OMAStatements.S_oeis_a089655

/-! Counterexample to the Bernoulli integrality conjecture, OEIS A089655.
At n = 419 the least admissible rational above 1 is 5/4. All 200 tests
in the definition pass, but the test at k = 209 fails. -/

namespace OMA.A089655
open OMA.S_oeis_a089655
section
private theorem value0 : bernoulli 0 = (1 / 1 : ℚ) := by
  norm_num

private theorem value1 : bernoulli 1 = (-1 / 2 : ℚ) := by
  norm_num [bernoulli_one]

private theorem value2 : bernoulli 2 = (1 / 6 : ℚ) := by
  norm_num [bernoulli_two]

private theorem value3 : bernoulli 3 = (0 / 1 : ℚ) := by
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide)]
  norm_num

private theorem value4 : bernoulli 4 = (-1 / 30 : ℚ) := by
  have h := sum_bernoulli 5
  norm_num [Finset.sum_range_succ, Nat.choose, value0, value1, value2, value3] at h ⊢
  linarith

private theorem value5 : bernoulli 5 = (0 / 1 : ℚ) := by
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide)]
  norm_num

private theorem value6 : bernoulli 6 = (1 / 42 : ℚ) := by
  have h := sum_bernoulli 7
  norm_num [Finset.sum_range_succ, Nat.choose, value0, value1, value2, value3, value4, value5] at h ⊢
  linarith

private theorem value7 : bernoulli 7 = (0 / 1 : ℚ) := by
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide)]
  norm_num

private theorem value8 : bernoulli 8 = (-1 / 30 : ℚ) := by
  have h := sum_bernoulli 9
  norm_num [Finset.sum_range_succ, Nat.choose, value0, value1, value2, value3, value4, value5, value6, value7] at h ⊢
  linarith

private theorem value9 : bernoulli 9 = (0 / 1 : ℚ) := by
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide)]
  norm_num

private theorem value10 : bernoulli 10 = (5 / 66 : ℚ) := by
  have h := sum_bernoulli 11
  norm_num [Finset.sum_range_succ, Nat.choose, value0, value1, value2, value3, value4, value5, value6, value7, value8, value9] at h ⊢
  linarith

private theorem value11 : bernoulli 11 = (0 / 1 : ℚ) := by
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide)]
  norm_num

private theorem value12 : bernoulli 12 = (-691 / 2730 : ℚ) := by
  have h := sum_bernoulli 13
  norm_num [Finset.sum_range_succ, Nat.choose, value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11] at h ⊢
  linarith

private theorem value13 : bernoulli 13 = (0 / 1 : ℚ) := by
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide)]
  norm_num

private theorem value14 : bernoulli 14 = (7 / 6 : ℚ) := by
  have h := sum_bernoulli 15
  norm_num [Finset.sum_range_succ, Nat.choose, value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12, value13] at h ⊢
  linarith

private theorem value15 : bernoulli 15 = (0 / 1 : ℚ) := by
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide)]
  norm_num

private theorem value16 : bernoulli 16 = (-3617 / 510 : ℚ) := by
  have h := sum_bernoulli 17
  norm_num [Finset.sum_range_succ, Nat.choose, value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12, value13, value14, value15] at h ⊢
  linarith

private theorem value17 : bernoulli 17 = (0 / 1 : ℚ) := by
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide)]
  norm_num

private theorem value18 : bernoulli 18 = (43867 / 798 : ℚ) := by
  have h := sum_bernoulli 19
  norm_num [Finset.sum_range_succ, Nat.choose, value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12, value13, value14, value15, value16, value17] at h ⊢
  linarith

end

theorem minimal {r : ℚ} (hr : 1 < r)
    (h : ∀ k ∈ Finset.Icc 1 200, isIntTerm 419 k r) : 5 / 4 ≤ r := by
  obtain ⟨z1, hz1⟩ := h 1 (by decide)
  norm_num [value2] at hz1
  obtain ⟨z2, hz2⟩ := h 2 (by decide)
  norm_num [value4] at hz2
  obtain ⟨z3, hz3⟩ := h 3 (by decide)
  norm_num [value6] at hz3
  obtain ⟨z5, hz5⟩ := h 5 (by decide)
  norm_num [value10] at hz5
  obtain ⟨z9, hz9⟩ := h 9 (by decide)
  norm_num [value18] at hz9
  let t : ℤ := (26776645149461514496316049604839896542718122982372373486106493390179602544926244883700) * z1 + (762595803473450039054924873046348068144339565179704478066400666149650481877571944) * z2 + (-17319441588609795718866789972205275335975588433782562156340175943154386) * z3 + (1145971625173787953031963244172178243613010972508) * z5 + (-5) * z9
  have ht : (t : ℚ) = 4*r := by
    dsimp [t]
    push_cast
    linear_combination (-26776645149461514496316049604839896542718122982372373486106493390179602544926244883700) * hz1 + (-762595803473450039054924873046348068144339565179704478066400666149650481877571944) * hz2 + (17319441588609795718866789972205275335975588433782562156340175943154386) * hz3 + (-1145971625173787953031963244172178243613010972508) * hz5 + (5) * hz9
  have lt : (4 : ℚ) < (t : ℚ) := by linarith
  have lt' : (4 : ℤ) < t := by exact_mod_cast lt
  have lb : (5 : ℤ) ≤ t := by omega
  have lb' : (5 : ℚ) ≤ (t : ℚ) := by exact_mod_cast lb
  linarith

end OMA.A089655

namespace OMA.A089655
open Finset OMA.S_oeis_a089655

private def primesAt (k : ℕ) : Finset ℕ :=
  (range (2*k+2)).filter (fun p => p.Prime ∧ (p-1)∣2*k)

private def scale (k : ℕ) := 5*((419^(2*k)-1)/4)

private theorem base_le (k : ℕ) : 1 ≤ 419^(2*k) := pow_pos (by decide : 0<(419:ℕ)) _

private theorem eight (k : ℕ) : 8∣419^(2*k)-1 := by
  apply (Nat.modEq_iff_dvd' (base_le k)).mp
  simpa [pow_mul] using (show 1 ≡ 419^2 [MOD 8] by decide).pow k

private theorem scale_eq (k : ℕ) :
    (5/4:ℚ)*((419:ℚ)^(2*k)-1)=(scale k:ℕ) := by
  have hd := Nat.div_mul_cancel ((by decide : 4∣8).trans (eight k))
  have hc := congrArg (fun x : ℕ => (x:ℚ)) hd
  simp only [Nat.cast_mul,Nat.cast_sub (base_le k),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hc
  dsimp [scale]
  push_cast
  linarith

private theorem divides_scale {k p : ℕ} (hp : p∈primesAt k) (hne : p≠419) : p∣scale k := by
  obtain ⟨_,pr,period⟩ := mem_filter.mp hp
  apply dvd_mul_of_dvd_right _ _
  apply Nat.dvd_div_of_mul_dvd
  by_cases two : p=2
  · simpa [two] using eight k
  have hp4 : p.Coprime 4 := pr.coprime_iff_not_dvd.mpr (fun h =>
    two ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow (show p∣2^2 from h))))
  apply hp4.symm.mul_dvd_of_dvd_of_dvd ((by decide : 4∣8).trans (eight k))
  apply (Nat.modEq_iff_dvd' (base_le k)).mp
  apply (ZMod.natCast_eq_natCast_iff 1 (419^(2*k)) p).mp
  have : Fact p.Prime := ⟨pr⟩
  have nz : (419:ZMod p)≠0 := fun h => hne
    ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 419)).mp
      ((ZMod.natCast_eq_zero_iff 419 p).mp (by exact_mod_cast h)))
  obtain ⟨t,ht⟩ := period
  push_cast
  rw [ht,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]

private theorem mul_sum_int (M : ℕ) (s : Finset ℕ) (pos : ∀ p∈s,0<p)
    (hd : ∀ p∈s,p∣M) : ∃ z : ℤ, (M:ℚ)*(∑ p ∈ s,(1:ℚ)/p)=z := by
  refine ⟨∑ p ∈ s,((M/p:ℕ):ℤ),?_⟩
  rw [mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro p h
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos _ h).ne'
  push_cast
  field_simp [nz]
  exact_mod_cast (Nat.mul_div_cancel' (hd p h)).symm

theorem test_ok (k : ℕ) (bounds : k∈Icc 1 200) : isIntTerm 419 k (5/4) := by
  obtain ⟨z,order⟩ := Bernoulli.vonStaudt_clausen k
  change (z:ℚ)=bernoulli (2*k)+∑ p ∈ primesAt k,(1:ℚ)/p at order
  have div (p : ℕ) (h : p∈primesAt k) : p∣scale k := by
    have h1 := mem_range.mp (mem_filter.mp h).1
    have h2 := (mem_Icc.mp bounds).2
    exact divides_scale h (by omega)
  obtain ⟨u,hu⟩ := mul_sum_int (scale k) (primesAt k) (fun p h => (mem_filter.mp h).2.1.pos) div
  refine ⟨(scale k:ℕ)*z-u,?_⟩
  rw [Nat.cast_ofNat,scale_eq]
  push_cast
  linear_combination -hu - (scale k:ℚ)*order

theorem fails : ¬isIntTerm 419 209 (5/4) := by
  rintro ⟨v,hv⟩
  rw [Nat.cast_ofNat,scale_eq] at hv
  obtain ⟨z,order⟩ := Bernoulli.vonStaudt_clausen 209
  change (z:ℚ)=bernoulli (2*209)+∑ p ∈ primesAt 209,(1:ℚ)/p at order
  have incl : 419∈primesAt 209 := mem_filter.mpr ⟨mem_range.mpr (by decide),by norm_num,by decide⟩
  have split := sum_erase_add (primesAt 209) (fun p : ℕ => (1:ℚ)/p) incl
  rw [←split] at order
  obtain ⟨u,hu⟩ := mul_sum_int (scale 209) ((primesAt 209).erase 419)
    (fun _ h => (mem_filter.mp (mem_of_mem_erase h)).2.1.pos)
    (fun _ h => divides_scale (mem_of_mem_erase h) (ne_of_mem_erase h))
  let j : ℤ := (scale 209:ℕ)*z-v-u
  have eq : (scale 209:ℚ) = (419:ℚ)*j := by
    dsimp [j]
    push_cast
    norm_num only [Nat.cast_ofNat] at order
    linear_combination -(419*hv) - 419*hu - (419*(scale 209:ℚ))*order
  have dint : (419:ℤ)∣(scale 209:ℕ) := ⟨j,by exact_mod_cast eq⟩
  exact (by decide +kernel : ¬419∣scale 209) (by exact_mod_cast dint)

end OMA.A089655

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089655.main) := by
  intro conjecture
  have least : IsLeast {r : ℚ | 1 < r ∧ ∀ k ∈ Finset.Icc 1 200,
      OMA.S_oeis_a089655.isIntTerm 419 k r} (5/4) := by
    refine ⟨⟨by norm_num, OMA.A089655.test_ok⟩, ?_⟩
    intro r hr
    exact OMA.A089655.minimal hr.1 hr.2
  exact OMA.A089655.fails (conjecture 419 (by decide) (5/4) least 209 (by decide))
