import FormalConjectures.ErdosProblems.«770»
open Finset

theorem OMA.solution : type_of% @Erdos770.Nat.Prime.h_eq_add_one := by
  intro n hn
  have cast_pow : ∀ {q i : ℕ}, 1 ≤ i → q ∣ i ^ n - 1 → ((i : ℕ) : ZMod q) ^ n = 1 := fun {q i} hi h => by
    have h1 := (ZMod.natCast_eq_zero_iff (i ^ n - 1) q).mpr h
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hi), sub_eq_zero] at h1
    exact_mod_cast h1
  have roots : ∀ {q : ℕ} [Fact q.Prime], n + 1 < q →
      (∀ i ∈ Icc 1 (n + 1), ((i : ℕ) : ZMod q) ^ n = 1) → False := by
    intro q _ hq h
    have hinj : Set.InjOn (fun i : ℕ => (i : ZMod q)) (Icc 1 (n + 1) : Finset ℕ) := by
      intro a ha b hb hab
      simp only [coe_Icc, Set.mem_Icc] at ha hb
      have h1 := (ZMod.natCast_eq_natCast_iff' a b q).mp hab
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    have hsub : (Icc 1 (n + 1)).image (fun i : ℕ => (i : ZMod q)) ⊆
        (Polynomial.nthRoots n (1 : ZMod q)).toFinset := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by omega)).mpr (h i hi))
    have h1 := card_le_card hsub
    rw [card_image_of_injOn hinj, Nat.card_Icc] at h1
    have h2 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n (1 : ZMod q))
    omega
  have pgt : ∀ {q k : ℕ}, q.Prime → (∀ i ∈ Icc 2 k, q ∣ i ^ n - 1) → k < q := fun {q k} hq h => by
    by_contra hc
    refine hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (h q (mem_Icc.mpr ⟨hq.two_le, by omega⟩))).mp ?_))
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hq.pos)]
    exact dvd_pow_self q (by omega)
  have hall_of : ∀ {q k : ℕ}, q ∣ ((Icc 2 k).image fun i => i ^ n - 1).gcd id →
      ∀ i ∈ Icc 2 k, q ∣ i ^ n - 1 := fun h i hi => h.trans (Finset.gcd_dvd (f := id) (mem_image_of_mem _ hi))
  unfold Erdos770.h
  constructor
  · intro h; by_contra hnp
    have hg : ((Icc 2 n).image fun i => i ^ n - 1).gcd id = 1 := by
      rw [Nat.eq_one_iff_not_exists_prime_dvd]
      intro q hq hd
      have hall := hall_of hd; have hlt := pgt hq hall; haveI := Fact.mk hq
      have hne : q ≠ n + 1 := fun e => hnp (e ▸ hq)
      refine roots (q := q) (by omega) fun i hi => ?_
      rw [mem_Icc] at hi
      rcases Nat.eq_or_lt_of_le hi.1 with h1 | h1
      · rw [← h1]; simp
      rcases Nat.eq_or_lt_of_le hi.2 with h2 | h2
      · obtain ⟨a, ⟨b, hab⟩, ha2, halt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
        have hb2 : 2 ≤ b := by rcases b with _ | _ | b <;> simp at hab ⊢ <;> omega
        rw [h2, hab, Nat.cast_mul, mul_pow,
          cast_pow (by omega) (hall a (mem_Icc.mpr ⟨ha2, by omega⟩)),
          cast_pow (by omega) (hall b (mem_Icc.mpr ⟨hb2, by nlinarith⟩)), one_mul]
      · exact cast_pow (by omega) (hall i (mem_Icc.mpr ⟨by omega, by omega⟩))
    have : n + 1 ≤ n := by
      exact_mod_cast h.symm.le.trans (sInf_le ⟨(by exact_mod_cast hn : (2 : ℕ∞) < (n : ℕ)), by
        rw [ENat.toNat_natCast]; exact hg⟩)
    omega
  · intro hp
    apply le_antisymm
    · refine sInf_le ⟨(by exact_mod_cast (by omega : 2 < n + 1) : (2 : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)), ?_⟩
      change ((Icc 2 ((n + 1 : ℕ) : ℕ∞).toNat).image fun i => i ^ n - 1).gcd id = 1
      rw [ENat.toNat_natCast, Nat.eq_one_iff_not_exists_prime_dvd]
      intro q hq hd
      have hall := hall_of hd; have hlt := pgt hq hall; haveI := Fact.mk hq
      refine roots hlt fun i hi => ?_
      rw [mem_Icc] at hi
      rcases Nat.eq_or_lt_of_le hi.1 with h1 | h1
      · rw [← h1]; simp
      · exact cast_pow (by omega) (hall i (mem_Icc.mpr ⟨by omega, hi.2⟩))
    · refine le_sInf fun m ⟨hm2, hmg⟩ => ?_
      cases m with
      | top => exact le_top
      | coe k =>
        rw [ENat.toNat_natCast] at hmg
        have hk2 : 2 < k := by exact_mod_cast hm2
        by_contra hc
        have hkn : k ≤ n := by by_contra h4; exact hc (by exact_mod_cast (by omega : n + 1 ≤ k))
        haveI := Fact.mk hp
        have hd : n + 1 ∣ ((Icc 2 k).image fun i => i ^ n - 1).gcd id := Finset.dvd_gcd fun b hb => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hb; rw [mem_Icc] at hi
          have hi0 : ((i : ℕ) : ZMod (n + 1)) ≠ 0 := fun h0 => by
            have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0); omega
          have h1 := ZMod.pow_card_sub_one_eq_one hi0
          rw [Nat.add_sub_cancel] at h1
          dsimp only [id_eq]
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), sub_eq_zero]
          exact_mod_cast h1
        rw [hmg] at hd; have := Nat.dvd_one.mp hd; omega
