import OMAStatements.S_oeis_a316676

/-!
# Proof of OEIS A316676 Conjecture

We prove that for every odd integer `d >= 17`, `d ∉ ExcludedSet ↔ Nat.Prime d`:
- Every element of `ExcludedSet` is composite:
  * `2 * P_s(k) = k * ((s - 2) * (k - 1) + 2)` yields a nontrivial factorization for `s >= 3, k >= 5`;
  * `2 * (P_s(k) - 1) = (k - 1) * ((s - 2) * k + 2)` yields a nontrivial factorization for `s >= 3, k >= 4`;
  * `(P_s(k) + 1) * (P_s'(k') + 1)` has both factors `>= 7` for `s, s' >= 3, k, k' in {3, 4}`.
- Conversely, every odd composite `d >= 17` lies in `ExcludedSet`:
  * if `3 ∣ d`, then `d = P_s(4) - 1 = 3 * (2*s - 3)` for `s = (d/3 + 3) / 2 >= 3`;
  * if `5 ∣ d`, then `d = P_s(5) = 5 * (2*s - 3)` for `s = (d/5 + 3) / 2 >= 3`;
  * if `3 ∤ d` and `5 ∤ d`, then `d = u * v` with `u, v >= 7` congruent to `1` or `5 (mod 6)`,
    and every `w >= 7` with `w ≡ 1 (mod 6)` is `P_s(3) + 1`, while `w ≡ 5 (mod 6)` is `P_s(4) + 1`.
-/

namespace OMA.A316676Proof

open OMA.S_oeis_a316676

private lemma two_dvd_mul_pred (k : ℕ) : 2 ∣ k * (k - 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m - 1), by ring⟩
  · refine ⟨(2 * m + 1) * m, ?_⟩
    have h : 2 * m + 1 - 1 = 2 * m := by omega
    rw [h]; ring

private lemma two_mul_polygonal (s k : ℕ) :
    2 * polygonal s k = k * ((s - 2) * (k - 1) + 2) := by
  unfold polygonal
  have hd := two_dvd_mul_pred k
  have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hd
  calc
    2 * (k + (s - 2) * (k * (k - 1) / 2))
      = 2 * k + (s - 2) * (2 * (k * (k - 1) / 2)) := by ring
    _ = 2 * k + (s - 2) * (k * (k - 1)) := by rw [hmul]
    _ = k * ((s - 2) * (k - 1) + 2) := by ring

private lemma two_mul_polygonal_sub_one {s k : ℕ} (hk : 1 ≤ k) :
    2 * (polygonal s k - 1) = (k - 1) * ((s - 2) * k + 2) := by
  have hge : 1 ≤ polygonal s k := by
    unfold polygonal; omega
  have h2 := two_mul_polygonal s k
  have hk1 : k = (k - 1) + 1 := by omega
  zify [hge, hk] at h2 ⊢
  linarith

private lemma not_prime_of_mul_ge_two {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : n = a * b) :
    ¬ Nat.Prime n := by
  intro hp
  have hdvd : a ∣ n := ⟨b, h⟩
  rcases hp.eq_one_or_self_of_dvd a hdvd with h1 | hself
  · omega
  · have : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
    omega

private lemma polygonal_not_prime {s k : ℕ} (hs : 3 ≤ s) (hk : 5 ≤ k) :
    ¬ Nat.Prime (polygonal s k) := by
  have h2 := two_mul_polygonal s k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 3 ≤ m := by omega
    have hfac : polygonal s (m + m) = m * ((s - 2) * (m + m - 1) + 2) := by
      have : 2 * polygonal s (m + m) = 2 * (m * ((s - 2) * (m + m - 1) + 2)) := by
        rw [h2]; ring
      omega
    have hb : 2 ≤ (s - 2) * (m + m - 1) + 2 := by
      have h1 : 1 ≤ s - 2 := by omega
      have h2' : 1 ≤ m + m - 1 := by omega
      nlinarith
    exact not_prime_of_mul_ge_two (by omega) hb hfac
  · have hodd_even : 2 ∣ ((s - 2) * (2 * m + 1 - 1) + 2) := by
      refine ⟨(s - 2) * m + 1, ?_⟩
      have h : 2 * m + 1 - 1 = 2 * m := by omega
      rw [h]; ring
    rcases hodd_even with ⟨q, hq⟩
    have hfac : polygonal s (2 * m + 1) = (2 * m + 1) * q := by
      rw [hq] at h2
      have : 2 * polygonal s (2 * m + 1) = 2 * ((2 * m + 1) * q) := by linarith
      omega
    have hq2 : 2 ≤ q := by
      have h1 : 1 ≤ s - 2 := by omega
      have h2' : 4 ≤ 2 * m + 1 - 1 := by omega
      nlinarith
    exact not_prime_of_mul_ge_two (by omega) hq2 hfac

private lemma polygonal_sub_one_not_prime {s k : ℕ} (hs : 3 ≤ s) (hk : 4 ≤ k) :
    ¬ Nat.Prime (polygonal s k - 1) := by
  have h2 := two_mul_polygonal_sub_one (s := s) (by omega : 1 ≤ k)
  rcases Nat.even_or_odd (k - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm2 : 2 ≤ m := by omega
    have hfac : polygonal s k - 1 = m * ((s - 2) * k + 2) := by
      rw [hm] at h2
      have : 2 * (polygonal s k - 1) = 2 * (m * ((s - 2) * k + 2)) := by linarith
      omega
    have hb : 2 ≤ (s - 2) * k + 2 := by
      have h1 : 1 ≤ s - 2 := by omega
      nlinarith
    exact not_prime_of_mul_ge_two hm2 hb hfac
  · have heven : 2 ∣ ((s - 2) * k + 2) := by
      have hkeven : ∃ t, k = 2 * t := ⟨m + 1, by omega⟩
      rcases hkeven with ⟨t, rfl⟩
      exact ⟨(s - 2) * t + 1, by ring⟩
    rcases heven with ⟨q, hq⟩
    have hfac : polygonal s k - 1 = (k - 1) * q := by
      rw [hq] at h2
      have : 2 * (polygonal s k - 1) = 2 * ((k - 1) * q) := by linarith
      omega
    have hq2 : 2 ≤ q := by
      have h1 : 1 ≤ s - 2 := by omega
      nlinarith
    exact not_prime_of_mul_ge_two (by omega) hq2 hfac

private lemma polygonal_3 (s : ℕ) (hs : 3 ≤ s) : polygonal s 3 = 3 * (s - 1) := by
  unfold polygonal
  have h : 3 * (3 - 1) / 2 = 3 := by decide
  rw [h]; omega

private lemma polygonal_4 (s : ℕ) (hs : 3 ≤ s) : polygonal s 4 = 6 * s - 8 := by
  unfold polygonal
  have h : 4 * (4 - 1) / 2 = 6 := by decide
  rw [h]; omega

private lemma polygonal_5 (s : ℕ) (hs : 3 ≤ s) : polygonal s 5 = 5 * (2 * s - 3) := by
  unfold polygonal
  have h : 5 * (5 - 1) / 2 = 10 := by decide
  rw [h]; omega

private lemma excluded_not_prime {d : ℕ} (hd : d ∈ ExcludedSet) : ¬ Nat.Prime d := by
  rcases hd with ⟨s, k, hs, hk, rfl⟩ | ⟨s, k, hs, hk, rfl⟩ |
      ⟨s, s', k, k', hs, hs', hk, hk', rfl⟩
  · exact polygonal_not_prime hs hk
  · exact polygonal_sub_one_not_prime hs hk
  · have hfa : 2 ≤ polygonal s k + 1 := by
      rcases hk with rfl | rfl
      · rw [polygonal_3 s hs]; omega
      · rw [polygonal_4 s hs]; omega
    have hfb : 2 ≤ polygonal s' k' + 1 := by
      rcases hk' with rfl | rfl
      · rw [polygonal_3 s' hs']; omega
      · rw [polygonal_4 s' hs']; omega
    exact not_prime_of_mul_ge_two hfa hfb rfl

private lemma repr_factor {w : ℕ} (hw : 7 ≤ w) (hmod : w % 6 = 1 ∨ w % 6 = 5) :
    ∃ s k, 3 ≤ s ∧ (k = 3 ∨ k = 4) ∧ w = polygonal s k + 1 := by
  rcases hmod with h1 | h5
  · refine ⟨(w + 2) / 3, 3, by omega, Or.inl rfl, ?_⟩
    rw [polygonal_3 _ (by omega)]
    omega
  · refine ⟨(w + 7) / 6, 4, by omega, Or.inr rfl, ?_⟩
    rw [polygonal_4 _ (by omega)]
    omega

private lemma composite_odd_mem_excluded {d : ℕ} (hd17 : 17 ≤ d) (hodd : Odd d)
    (hnp : ¬ Nat.Prime d) : d ∈ ExcludedSet := by
  by_cases h3 : 3 ∣ d
  · rcases h3 with ⟨q, rfl⟩
    have hq_odd : Odd q := by
      rcases hodd with ⟨t, ht⟩
      refine ⟨(q - 1) / 2, by omega⟩
    have hq7 : 7 ≤ q := by rcases hq_odd with ⟨t, rfl⟩; omega
    refine Or.inr (Or.inl ⟨(q + 3) / 2, 4, by omega, le_rfl, ?_⟩)
    rw [polygonal_4 _ (by omega)]
    rcases hq_odd with ⟨t, rfl⟩
    omega
  · by_cases h5 : 5 ∣ d
    · rcases h5 with ⟨q, rfl⟩
      have hq_odd : Odd q := by
        rcases hodd with ⟨t, ht⟩
        refine ⟨(q - 1) / 2, by omega⟩
      have hq5 : 5 ≤ q := by rcases hq_odd with ⟨t, rfl⟩; omega
      refine Or.inl ⟨(q + 3) / 2, 5, by omega, le_rfl, ?_⟩
      rw [polygonal_5 _ (by omega)]
      rcases hq_odd with ⟨t, rfl⟩
      omega
    · have h2 : ¬ 2 ∣ d := by rcases hodd with ⟨t, rfl⟩; omega
      -- Since d >= 17 is composite, it factors as u * v with 2 <= u, 2 <= v.
      have hfac : ∃ u v, 2 ≤ u ∧ 2 ≤ v ∧ d = u * v := by
        have hmin := Nat.minFac_dvd d
        have hmin_ge : 2 ≤ d.minFac := Nat.Prime.two_le (Nat.minFac_prime (by omega))
        have hmin_lt : d.minFac < d := by
          by_contra hge
          have heq : d.minFac = d := le_antisymm (Nat.minFac_le (by omega)) (by omega)
          exact hnp (heq ▸ Nat.minFac_prime (by omega))
        rcases hmin with ⟨v, hv⟩
        refine ⟨d.minFac, v, hmin_ge, ?_, hv⟩
        by_contra hv1
        have hv_eq : v = 0 ∨ v = 1 := by omega
        rcases hv_eq with rfl | rfl <;> omega
      rcases hfac with ⟨u, v, hu2, hv2, rfl⟩
      have hu_ndvd2 : ¬ 2 ∣ u := fun h => h2 (dvd_mul_of_dvd_left h v)
      have hu_ndvd3 : ¬ 3 ∣ u := fun h => h3 (dvd_mul_of_dvd_left h v)
      have hu_ndvd5 : ¬ 5 ∣ u := fun h => h5 (dvd_mul_of_dvd_left h v)
      have hv_ndvd2 : ¬ 2 ∣ v := fun h => h2 (dvd_mul_of_dvd_right h u)
      have hv_ndvd3 : ¬ 3 ∣ v := fun h => h3 (dvd_mul_of_dvd_right h u)
      have hv_ndvd5 : ¬ 5 ∣ v := fun h => h5 (dvd_mul_of_dvd_right h u)
      have hu2m : u % 2 ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hu_ndvd2
      have hu3m : u % 3 ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hu_ndvd3
      have hu5m : u % 5 ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hu_ndvd5
      have hv2m : v % 2 ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hv_ndvd2
      have hv3m : v % 3 ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hv_ndvd3
      have hv5m : v % 5 ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hv_ndvd5
      have hu7 : 7 ≤ u := by
        by_contra hlt
        have : u < 7 := by omega
        interval_cases u <;> omega
      have hv7 : 7 ≤ v := by
        by_contra hlt
        have : v < 7 := by omega
        interval_cases v <;> omega
      have hu_mod : u % 6 = 1 ∨ u % 6 = 5 := by omega
      have hv_mod : v % 6 = 1 ∨ v % 6 = 5 := by omega
      rcases repr_factor hu7 hu_mod with ⟨s, k, hs, hk, hu_eq⟩
      rcases repr_factor hv7 hv_mod with ⟨s', k', hs', hk', hv_eq⟩
      exact Or.inr (Or.inr ⟨s, s', k, k', hs, hs', hk, hk', by rw [hu_eq, hv_eq]⟩)

theorem main_proof :
    ∀ d : ℕ, 17 ≤ d → Odd d → (d ∉ ExcludedSet ↔ Nat.Prime d) := by
  intro d hd17 hodd
  constructor
  · intro hnot
    by_contra hnp
    exact hnot (composite_odd_mem_excluded hd17 hodd hnp)
  · intro hp hmem
    exact excluded_not_prime hmem hp

end OMA.A316676Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a316676.main :=
  OMA.A316676Proof.main_proof
