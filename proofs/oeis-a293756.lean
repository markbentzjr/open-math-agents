import OMAStatements.S_oeis_a293756

namespace OMA.A293756Proof

open OMA.S_oeis_a293756

/-- Coefficients of the linear forms used in the induction step. Index `j ≤ k` gives the form
`(k/j) m + j`, index `k + 1 + e` gives `e m + k/e` (for divisors `j`, `e` of `k`), every other
index gives the form `m`. -/
def cf (k j : ℕ) : ℤ :=
  if j ≤ k then (if 0 < j ∧ j ∣ k then ((k / j : ℕ) : ℤ) else 1)
  else if j ≤ 2 * k + 1 then
    (if 0 < j - (k + 1) ∧ (j - (k + 1)) ∣ k then ((j - (k + 1) : ℕ) : ℤ) else 1)
  else 1

def bf (k j : ℕ) : ℤ :=
  if j ≤ k then (if 0 < j ∧ j ∣ k then (j : ℤ) else 0)
  else if j ≤ 2 * k + 1 then
    (if 0 < j - (k + 1) ∧ (j - (k + 1)) ∣ k then ((k / (j - (k + 1)) : ℕ) : ℤ) else 0)
  else 0

theorem forms (k j : ℕ) :
    (cf k j = 1 ∧ bf k j = 0) ∨
    (∃ d, 0 < d ∧ d ∣ k ∧ cf k j = ((k / d : ℕ) : ℤ) ∧ bf k j = (d : ℤ)) ∨
    (∃ d, 0 < d ∧ d ∣ k ∧ cf k j = (d : ℤ) ∧ bf k j = ((k / d : ℕ) : ℤ)) := by
  unfold cf bf
  split_ifs with h1 h2 h3 h4
  · exact Or.inr (Or.inl ⟨j, h2.1, h2.2, rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨_, h4.1, h4.2, rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem cf_pos (k j : ℕ) (hk : 0 < k) : 1 ≤ cf k j := by
  rcases forms k j with ⟨h, _⟩ | ⟨d, hd, hdk, h, _⟩ | ⟨d, hd, hdk, h, _⟩ <;> rw [h]
  · have : 1 ≤ k / d := (Nat.one_le_div_iff hd).mpr (Nat.le_of_dvd hk hdk)
    exact_mod_cast this
  · exact_mod_cast hd

/-- Admissibility: for every prime there is a residue avoiding all forms. -/
theorem admissible (k : ℕ) (hk : 0 < k) (hsq : Squarefree k) (h2 : 2 ∣ k) (q : ℕ)
    (hq : q.Prime) :
    ∃ m : ℤ, ¬ (q : ℤ) ∣ ∏ i : Fin (2 * k + 3), (cf k i * m + bf k i) := by
  have hqi : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  suffices H : ∃ m : ℤ, ¬ (q : ℤ) ∣ m ∧
      (∀ d, 0 < d → d ∣ k → ¬ (q : ℤ) ∣ ((k / d : ℕ) : ℤ) * m + d) ∧
      (∀ d, 0 < d → d ∣ k → ¬ (q : ℤ) ∣ (d : ℤ) * m + ((k / d : ℕ) : ℤ)) by
    obtain ⟨m, h0, h1, h2⟩ := H
    refine ⟨m, fun hdvd => ?_⟩
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hqi _).mp hdvd
    rcases forms k i with ⟨hc, hb⟩ | ⟨d, hd, hdk, hc, hb⟩ | ⟨d, hd, hdk, hc, hb⟩
    · rw [hc, hb] at hi; exact h0 (by simpa using hi)
    · rw [hc, hb] at hi; exact h1 d hd hdk hi
    · rw [hc, hb] at hi; exact h2 d hd hdk hi
  by_cases hqk : q ∣ k
  · refine ⟨1, ?_, ?_, ?_⟩
    · intro h
      have := Int.eq_one_of_dvd_one (by positivity) h
      have := hq.one_lt; omega
    · intro d hd hdk h
      have e : ((k / d + d : ℕ) : ℤ) = ((k / d : ℕ) : ℤ) * 1 + d := by push_cast; ring
      have hsum : q ∣ k / d + d := Int.natCast_dvd_natCast.mp (e ▸ h)
      have hkd : d * (k / d) = k := Nat.mul_div_cancel' hdk
      have hqd : q ∣ d * (k / d) := by rw [hkd]; exact hqk
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h1 | h1
      · have h3 : q ∣ k / d := (Nat.dvd_add_left h1).mp hsum
        have : q * q ∣ k := hkd ▸ Nat.mul_dvd_mul h1 h3
        exact hq.one_lt.ne' (Nat.isUnit_iff.mp (hsq q this))
      · have h3 : q ∣ d := (Nat.dvd_add_right h1).mp hsum
        have : q * q ∣ k := hkd ▸ Nat.mul_dvd_mul h3 h1
        exact hq.one_lt.ne' (Nat.isUnit_iff.mp (hsq q this))
    · intro d hd hdk h
      have e : ((k / d + d : ℕ) : ℤ) = (d : ℤ) * 1 + ((k / d : ℕ) : ℤ) := by push_cast; ring
      have hsum : q ∣ k / d + d := Int.natCast_dvd_natCast.mp (e ▸ h)
      have hkd : d * (k / d) = k := Nat.mul_div_cancel' hdk
      have hqd : q ∣ d * (k / d) := by rw [hkd]; exact hqk
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h1 | h1
      · have h3 : q ∣ k / d := (Nat.dvd_add_left h1).mp hsum
        have : q * q ∣ k := hkd ▸ Nat.mul_dvd_mul h1 h3
        exact hq.one_lt.ne' (Nat.isUnit_iff.mp (hsq q this))
      · have h3 : q ∣ d := (Nat.dvd_add_right h1).mp hsum
        have : q * q ∣ k := hkd ▸ Nat.mul_dvd_mul h3 h1
        exact hq.one_lt.ne' (Nat.isUnit_iff.mp (hsq q this))
  · haveI := Fact.mk hq
    have hq2 : q ≠ 2 := by rintro rfl; exact hqk h2
    have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq2
    obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare hchar
    have hk0 : (k : ZMod q) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hr0 : r ≠ 0 := by rintro rfl; exact hr ⟨0, by ring⟩
    set m0 : ZMod q := -r / (k : ZMod q) with hm0
    have hkm : (k : ZMod q) * m0 = -r := by rw [hm0]; field_simp
    refine ⟨(m0.val : ℤ), ?_, ?_, ?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      intro h; rw [h, mul_zero] at hkm; exact hr0 (neg_eq_zero.mp hkm.symm)
    · intro d hd hdk h
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
      rw [ZMod.natCast_zmod_val] at h
      have hkd : ((k / d : ℕ) : ZMod q) * (d : ZMod q) = (k : ZMod q) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdk]
      have : (k : ZMod q) * m0 + (d : ZMod q) ^ 2 = 0 := by
        rw [← hkd]; linear_combination (d : ZMod q) * h
      rw [hkm] at this
      exact hr ⟨(d : ZMod q), by linear_combination -this⟩
    · intro d hd hdk h
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
      rw [ZMod.natCast_zmod_val] at h
      have hkd : (d : ZMod q) * ((k / d : ℕ) : ZMod q) = (k : ZMod q) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdk]
      have : (k : ZMod q) * m0 + ((k / d : ℕ) : ZMod q) ^ 2 = 0 := by
        rw [← hkd]; linear_combination ((k / d : ℕ) : ZMod q) * h
      rw [hkm] at this
      exact hr ⟨((k / d : ℕ) : ZMod q), by linear_combination -this⟩

theorem good_two : Good 2 := by
  intro d hd
  rw [Nat.mem_divisors] at hd
  have : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd.1
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · simp at hd
  · norm_num
  · norm_num

theorem step (hK : KTuple) (k n : ℕ) (hk : 0 < k) (hsq : Squarefree k) (h2 : 2 ∣ k)
    (hn : k.primeFactors.card = n) (hg : Good k) :
    ∃ k' : ℕ, 0 < k' ∧ Squarefree k' ∧ 2 ∣ k' ∧ k'.primeFactors.card = n + 1 ∧ Good k' := by
  have hinf := hK (2 * k + 3) (fun i => cf k i) (fun i => bf k i) (fun i => cf_pos k i hk)
    (fun q hq => admissible k hk hsq h2 q hq)
  obtain ⟨p, hpS, hpk⟩ := hinf.exists_gt k
  have hval : ∀ j, j < 2 * k + 3 → (cf k j * p + bf k j).natAbs.Prime := fun j hj =>
    (hpS ⟨j, hj⟩).2
  have hp : p.Prime := by
    have := hval 0 (by omega)
    simpa [cf, bf] using this
  have hpk' : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd hk h; omega
  have hcop : Nat.Coprime k p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk'))
  refine ⟨k * p, Nat.mul_pos hk hp.pos, ?_, dvd_mul_of_dvd_left h2 p, ?_, ?_⟩
  · exact Nat.squarefree_mul_iff.mpr ⟨hcop, hsq, hp.squarefree⟩
  · rw [Nat.primeFactors_mul hk.ne' hp.ne_zero, hp.primeFactors,
      Finset.card_union_of_disjoint, hn, Finset.card_singleton]
    rw [Finset.disjoint_singleton_right, Nat.mem_primeFactors]
    exact fun h => hpk' h.2.1
  · intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdvd, -⟩ := hd
    by_cases hpd : p ∣ d
    · obtain ⟨e, rfl⟩ := hpd
      have hek : e ∣ k := by
        rw [mul_comm k p] at hdvd; exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
      have he0 : 0 < e := Nat.pos_of_ne_zero (fun h => by subst h; simp at hek; omega)
      have hdiv : k * p / (p * e) = k / e := by
        rw [mul_comm p e, Nat.mul_div_mul_right _ _ hp.pos]
      rw [hdiv]
      have hj : e + k + 1 < 2 * k + 3 := by have := Nat.le_of_dvd hk hek; omega
      have := hval (e + k + 1) hj
      have hc : cf k (e + k + 1) = (e : ℤ) := by
        unfold cf; rw [if_neg (by omega), if_pos (by have := Nat.le_of_dvd hk hek; omega),
          show e + k + 1 - (k + 1) = e by omega, if_pos ⟨he0, hek⟩]
      have hb : bf k (e + k + 1) = ((k / e : ℕ) : ℤ) := by
        unfold bf; rw [if_neg (by omega), if_pos (by have := Nat.le_of_dvd hk hek; omega),
          show e + k + 1 - (k + 1) = e by omega, if_pos ⟨he0, hek⟩]
      rw [hc, hb] at this
      have e2 : (e : ℤ) * (p : ℤ) + ((k / e : ℕ) : ℤ) = ((p * e + k / e : ℕ) : ℤ) := by
        push_cast; ring
      rw [e2, Int.natAbs_natCast] at this
      exact this
    · have hdk : d ∣ k :=
        (Nat.Coprime.dvd_of_dvd_mul_right
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm hdvd)
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by subst h; simp at hdk; omega)
      have hdiv : k * p / d = k / d * p := (Nat.div_mul_right_comm hdk p).symm
      rw [hdiv]
      have hj : d < 2 * k + 3 := by have := Nat.le_of_dvd hk hdk; omega
      have := hval d hj
      have hc : cf k d = ((k / d : ℕ) : ℤ) := by
        unfold cf; rw [if_pos (Nat.le_of_dvd hk hdk), if_pos ⟨hd0, hdk⟩]
      have hb : bf k d = (d : ℤ) := by
        unfold bf; rw [if_pos (Nat.le_of_dvd hk hdk), if_pos ⟨hd0, hdk⟩]
      rw [hc, hb] at this
      have e2 : ((k / d : ℕ) : ℤ) * (p : ℤ) + (d : ℤ) = ((d + k / d * p : ℕ) : ℤ) := by
        push_cast; ring
      rw [e2, Int.natAbs_natCast] at this
      exact this

end OMA.A293756Proof

open OMA.S_oeis_a293756 OMA.A293756Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a293756.main := by
  intro hK n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, by simp, ?_⟩
    intro d hd
    rw [Nat.divisors_one, Finset.mem_singleton] at hd
    subst hd; norm_num
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have key : ∀ t : ℕ, ∃ k : ℕ, 0 < k ∧ Squarefree k ∧ 2 ∣ k ∧
        k.primeFactors.card = t + 1 ∧ Good k := by
      intro t
      induction t with
      | zero =>
        refine ⟨2, by norm_num, Nat.prime_two.squarefree, dvd_refl 2, ?_, good_two⟩
        rw [Nat.prime_two.primeFactors, Finset.card_singleton]
      | succ t ih =>
        obtain ⟨k, hk, hsq, h2, hn, hg⟩ := ih
        exact step hK k (t + 1) hk hsq h2 hn hg
    obtain ⟨k, -, -, -, hk, hg⟩ := key n'
    exact ⟨k, hk, hg⟩

-- The statement statements/oeis-a293756.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
