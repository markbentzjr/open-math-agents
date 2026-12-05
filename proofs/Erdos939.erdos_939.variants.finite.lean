import FormalConjectures.ErdosProblems.«939»

/-!
The binomial construction in the [Erdős Problem 939 discussion](https://www.erdosproblems.com/forum/thread/939)
gives an unbounded family at exponent six. For `x = u^6` and `y = 120^6`,
the odd terms in `(x + y)^6 - (x - y)^6` and the term `(x - y)^6`
give four distinct six-powerful summands.
-/

lemma F {k a b : ℕ} (h : a ∣ b) : k.Full (a * b ^ k) := fun p hp => by
  obtain ⟨hq, hd, -⟩ := Nat.mem_primeFactors.1 hp
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
    ((hq.dvd_mul.1 hd).elim (·.trans h) hq.dvd_of_dvd_pow) k) a

lemma S6 (u v : ℕ) (hv : 0 < v) (hu : 2 * v ≤ u) (h120 : 120 ∣ v)
    (cop_u : u.Coprime v) : ∃ s ∈ Erdos939.Erdos939Sums 6, u ≤ s.sup id := by
  let x := u ^ 6
  let y := v ^ 6
  let z := x - y
  let a := z ^ 6
  let b := 12 * x ^ 5 * y
  let c := 40 * x ^ 3 * y ^ 3
  let d := 12 * x * y ^ 5
  let s : Finset ℕ := {a, b, c, d}
  have h12 : 12 ∣ y := ((by decide : 12 ∣ 120).trans h120).trans (dvd_pow_self v (by decide))
  have h40 : 40 ∣ v := (by decide : 40 ∣ 120).trans h120
  have hy : 0 < y := pow_pos hv _
  have hdouble : 2 * y ≤ x := by
    have := Nat.pow_le_pow_left hu 6
    simp only [x, y]; nlinarith [pow_pos hv 6]
  have hyx : y < x := by omega
  have hx := hy.trans hyx
  have heq : x = z + y := (Nat.sub_add_cancel hyx.le).symm
  have cop_xy : x.Coprime y := (cop_u.pow_left 6).pow_right 6
  have cop_zy : z.Coprime y := (Nat.coprime_sub_self_left hyx.le).mpr cop_xy
  have cop_zx : z.Coprime x := (Nat.coprime_self_sub_left hyx.le).mpr cop_xy.symm
  have cop_ad : a.Coprime d := (((Nat.Coprime.of_dvd_right h12 cop_zy).mul_right cop_zx).mul_right
    (cop_zy.pow_right 5)).pow_left 6
  have hd_even : 2 ∣ d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 12) _) _
  have h' : 4 * y ^ 2 ≤ x ^ 2 := by nlinarith
  have hcb : c < b := by
    have p := mul_pos (pow_pos hx 3) hy
    simp only [b, c]; nlinarith [Nat.mul_le_mul_right (x ^ 3 * y) h', mul_pos p (pow_pos hy 2)]
  have hdc : d < c := by
    simp only [c, d]; nlinarith [Nat.mul_le_mul_right (x * y ^ 3) h', mul_pos hx (pow_pos hy 5)]
  have ha_odd : ¬ 2 ∣ a := fun h => by
    have := Nat.dvd_one.1 (cop_ad.gcd_eq_one ▸ Nat.dvd_gcd h hd_even)
    omega
  have hb_even : 2 ∣ b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 12) _) _
  have hc_even : 2 ∣ c := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 40) _) _
  have ha : a ∉ ({b, c, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hb : b ∉ ({c, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hc : c ∉ ({d} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hmd : d ∈ s := by simp [s]
  have hdpos : 0 < d := by positivity
  have hs : s ∈ Erdos939.Erdos939Sums 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [s, Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
        Finset.card_insert_of_notMem hc, Finset.card_singleton]
    · exact Nat.dvd_one.mp (cop_ad.gcd_eq_one ▸ Nat.dvd_gcd (Finset.gcd_dvd (f := id)
        (Finset.mem_insert_self _ _)) (Finset.gcd_dvd (f := id) hmd))
    · have : (∑ n ∈ s, n) = (x + y) ^ 6 := by
        simp only [s, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc,
          Finset.sum_singleton, a, b, c, d]
        rw [heq]; ring
      rw [this]
      simpa using F (k := 6) (one_dvd (x + y))
    · simp only [s, Finset.mem_insert, Finset.mem_singleton]
      rintro n (rfl | rfl | rfl | rfl)
      · exact ⟨pow_pos (by omega) 6, by simpa using F (k := 6) (one_dvd z)⟩
      · refine ⟨by positivity, ?_⟩
        rw [show b = 12 * (u ^ 5 * v) ^ 6 by dsimp [b, x, y]; ring]
        exact F (dvd_mul_of_dvd_right ((by decide : 12 ∣ 120).trans h120) _)
      · refine ⟨by positivity, ?_⟩
        rw [show c = 40 * (u ^ 3 * v ^ 3) ^ 6 by dsimp [c, x, y]; ring]
        exact F (dvd_mul_of_dvd_right (h40.trans (dvd_pow_self v (by decide))) _)
      · refine ⟨hdpos, ?_⟩
        rw [show d = 12 * (u * v ^ 5) ^ 6 by dsimp [d, x, y]; ring]
        exact F (dvd_mul_of_dvd_right (((by decide : 12 ∣ 120).trans h120).trans
          (dvd_pow_self v (by decide))) _)
  exact ⟨s, hs, (Nat.le_of_dvd hdpos (((dvd_pow_self u (by decide : 6 ≠ 0)).mul_left 12).mul_right _)).trans
    (Finset.le_sup (f := id) hmd)⟩

theorem OMA.solution : type_of% @Erdos939.erdos_939.variants.finite := by
  intro hfinite
  obtain ⟨M, hM⟩ := ((hfinite 6 (by decide)).image (fun s : Finset ℕ ↦ s.sup id)).bddAbove
  obtain ⟨s, hs, hus⟩ := S6 (1 + (M + 2) * 120) 120 (by decide) (by omega) dvd_rfl
    (by rw [Nat.coprime_add_mul_right_left]; simp)
  have := hM (Set.mem_image_of_mem _ hs)
  omega
