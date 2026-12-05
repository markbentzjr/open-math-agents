import OMAStatements.S_oeis_a121878

open Finset

namespace OMA.A121878Proof

private def bad (x R : ℕ) : Finset ℕ :=
  (Ioc 0 R).filter fun t => ¬ Squarefree (x + t)

private def multiples (x R d : ℕ) : Finset ℕ :=
  (Ioc 0 R).filter fun t => d ∣ x + t

private theorem multiples_bound (x R d : ℕ) (hd : 0 < d) :
    ((multiples x R d).card : ℚ) ≤ (R : ℚ) / d + 1 := by
  let s := (Ioc (x : ℤ) (x + (R : ℤ))).filter fun z => (d : ℤ) ∣ z
  have hc : (multiples x R d).card ≤ s.card := by
    apply card_le_card_of_injOn (fun t : ℕ => (x : ℤ) + (t : ℤ))
    · intro t ht
      change t ∈ multiples x R d at ht
      obtain ⟨ht, hdiv⟩ := mem_filter.mp ht
      obtain ⟨hl, hu⟩ := mem_Ioc.mp ht
      change ((x : ℤ) + (t : ℤ)) ∈ s
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨by exact_mod_cast Nat.lt_add_of_pos_right hl,
        by exact_mod_cast Nat.add_le_add_left hu x⟩, ?_⟩
      exact_mod_cast hdiv
    · intro a _ b _ h
      exact_mod_cast add_left_cancel h
  apply (show ((multiples x R d).card : ℚ) ≤ (s.card : ℚ) by exact_mod_cast hc).trans
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have hs := Int.Ioc_filter_dvd_card (x : ℤ) (x + (R : ℤ)) hdZ
  change (s.card : ℤ) = _ at hs
  have hle : (x : ℚ) / d ≤ ((x : ℚ) + R) / d := by
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd'.le
  have hf := Int.floor_mono hle
  push_cast at hs
  rw [max_eq_left (sub_nonneg.mpr hf)] at hs
  have hsQ : (s.card : ℚ) = _ := congrArg (fun z : ℤ => (z : ℚ)) hs
  push_cast at hsQ
  rw [hsQ]
  have h1 := Int.floor_le (((x : ℚ) + R) / d)
  have h2 := Int.lt_floor_add_one ((x : ℚ) / d)
  have he : ((x : ℚ) + R) / d = (x : ℚ) / d + (R : ℚ) / d := add_div ..
  have h3 := h1.trans_eq he
  linarith

private def oddSquare (i : ℕ) : ℕ := (2 * (i + 2) + 1)^2

-- For k ≥ 2, the reciprocal of (2k+1)² is bounded by a telescoping difference.
private theorem odd_bound (x R i : ℕ) :
    ((multiples x R (oddSquare i)).card : ℚ) ≤
      (R : ℚ) / (4 * (i + 2)) - (R : ℚ) / (4 * (i + 3)) + 1 := by
  refine (multiples_bound x R _ (by unfold oddSquare; positivity)).trans ?_
  push_cast [oddSquare]
  have h1 : (0 : ℚ) < 4 * ((i : ℚ) + 2) := by positivity
  have h2 : (0 : ℚ) < 4 * ((i : ℚ) + 3) := by positivity
  have h3 : (0 : ℚ) < (2 * ((i : ℚ) + 2) + 1)^2 := by positivity
  have hR : 0 ≤ (R : ℚ) := by positivity
  field_simp
  ring_nf
  linarith

private theorem tail_bound (x R K : ℕ) :
    (∑ i ∈ range K, ((multiples x R (oddSquare i)).card : ℚ)) ≤
      (R : ℚ) / 8 - (R : ℚ) / (4 * ((K : ℚ) + 2)) + K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h := odd_bound x R K
    have he : 4 * ((K : ℚ) + 1 + 2) = 4 * ((K : ℚ) + 3) := by ring
    rw [he]
    linarith

private theorem bad_bound (x K : ℕ) (hx : x ≤ K^2) :
    ((bad x (K^2)).card : ℚ) ≤ (35/72 : ℚ) * (K^2 : ℕ) + K + 2 := by
  let R := K^2
  let T := (range K).biUnion fun i => multiples x R (oddSquare i)
  have hcover : bad x R ⊆ multiples x R 4 ∪ multiples x R 9 ∪ T := by
    intro t ht
    obtain ⟨ht, hb⟩ := mem_filter.mp ht
    rw [Nat.squarefree_iff_prime_squarefree] at hb
    push Not at hb
    obtain ⟨p, hp, hd⟩ := hb
    by_cases h2 : p = 2
    · subst p
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, hd⟩))
    by_cases h3 : p = 3
    · subst p
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, hd⟩))
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
    have hp2 := hp.two_le
    have hkp : 2 * k + 1 = p := by omega
    have hk2 : 2 ≤ k := by omega
    have hlt : k < K := by
      have hsum : x + t ≤ 2 * K^2 := by
        have := (mem_Ioc.mp ht).2
        omega
      have hdle := Nat.le_of_dvd (show 0 < x + t by have := (mem_Ioc.mp ht).1; omega) hd
      by_contra! h
      have hsq := Nat.mul_le_mul h h
      rw [← hkp] at hdle
      nlinarith
    apply mem_union_right _
    apply mem_biUnion.mpr
    refine ⟨k - 2, mem_range.mpr (by omega), mem_filter.mpr ⟨ht, ?_⟩⟩
    rw [oddSquare, Nat.sub_add_cancel hk2, hkp, pow_two]
    exact hd
  have hc := (card_le_card hcover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have ht : T.card ≤ ∑ i ∈ range K, (multiples x R (oddSquare i)).card :=
    card_biUnion_le
  have hcQ : ((bad x R).card : ℚ) ≤
      (multiples x R 4).card + (multiples x R 9).card + T.card := by exact_mod_cast hc
  have htQ : (T.card : ℚ) ≤ ∑ i ∈ range K, ((multiples x R (oddSquare i)).card : ℚ) := by
    exact_mod_cast ht
  have h4 := multiples_bound x R 4 (by decide)
  have h9 := multiples_bound x R 9 (by decide)
  have htail := tail_bound x R K
  have hnon : 0 ≤ (R : ℚ) / (4 * ((K : ℚ) + 2)) := by positivity
  change _ ≤ (35/72 : ℚ) * (R : ℚ) + K + 2
  norm_num at h4 h9
  linarith

end OMA.A121878Proof

open OMA.A121878Proof OMA.S_oeis_a121878 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121878.main := by
  classical
  intro a ha m hm
  by_contra! hmiss
  have hpos (i : ℕ) (hi : 1 ≤ i) : 0 < a i := by
    by_cases h : i = 1
    · simp [h, ha.1]
    · exact (ha.2 i (by omega)).1.1
  have hne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j :=
    (ha.2 j (by omega)).1.2.1 i hi hij
  have hinj (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hne i j hi hij h).elim
    · rfl
    · exact (hne j i hj hji h.symm).elim
  have hsmall (i : ℕ) (hi : 1 ≤ i) (hs : Squarefree (a i + m)) : a (i + 1) ≤ m := by
    apply (ha.2 (i + 1) (by omega)).2
    exact ⟨hm, fun j hj _ => hmiss j hj, by simpa using hs⟩
  let K := 200 * (m + 1)
  let R := K^2
  have hK : 200 ≤ K := by dsimp [K]; omega
  have hmK : m ≤ K := by dsimp [K]; omega
  have hKR : 200 * K ≤ R := by
    simpa [R, pow_two] using Nat.mul_le_mul_right K hK
  have hR : 1 ≤ R := by omega
  have hex : ∃ i, 1 ≤ i ∧ R < a i := by
    by_contra! hh
    have hc : (Ioc 0 (R + 1)).card ≤ (Ioc 0 R).card := by
      apply card_le_card_of_injOn a
      · intro i hi
        have hi' := (mem_Ioc.mp hi).1
        exact mem_Ioc.mpr ⟨hpos i hi', hh i hi'⟩
      · intro i hi j hj h
        exact hinj i j (mem_Ioc.mp hi).1 (mem_Ioc.mp hj).1 h
    simp [Nat.card_Ioc] at hc
  let n := Nat.find hex
  obtain ⟨hn, hlarge⟩ := Nat.find_spec hex
  change 1 ≤ n at hn
  change R < a n at hlarge
  have hn2 : 2 ≤ n := by
    by_contra! h
    have he : n = 1 := by omega
    rw [he, ha.1] at hlarge
    omega
  have hprior (i : ℕ) (hi : 1 ≤ i) (hil : i < n) : a i ≤ R := by
    by_contra! h
    exact Nat.find_min hex hil ⟨hi, h⟩
  let x := a (n - 1)
  have hx : x ≤ R := hprior _ (by omega) (by omega)
  -- Each prior term compatible with m has a distinct successor at most m.
  let E := (Ioo 0 n).filter fun i => Squarefree (a i + m)
  have hE : E.card ≤ m := by
    have hc : E.card ≤ (Ioc 0 m).card := by
      apply card_le_card_of_injOn (fun i => a (i + 1))
      · intro i hi
        have hh := (mem_filter.mp hi)
        have hi' := (mem_Ioo.mp hh.1).1
        exact mem_Ioc.mpr ⟨hpos _ (by omega), hsmall i hi' hh.2⟩
      · intro i _ j _ h
        have he := hinj (i + 1) (j + 1) (by omega) (by omega) h
        omega
    simpa [Nat.card_Ioc] using hc
  -- At the first jump above R, every compatible candidate up to R is already used.
  have hcover : Ioc 0 R ⊆ bad x R ∪ (bad m R ∪ E.image a) := by
    intro t ht
    by_cases hs : Squarefree (x + t)
    · have hused : ∃ i, 1 ≤ i ∧ i < n ∧ a i = t := by
        by_contra! hu
        have hle : a n ≤ t := (ha.2 n hn2).2 ⟨(mem_Ioc.mp ht).1, hu, hs⟩
        have := (mem_Ioc.mp ht).2
        omega
      obtain ⟨i, hi, hil, rfl⟩ := hused
      apply mem_union_right
      by_cases hs' : Squarefree (a i + m)
      · exact mem_union_right _ (mem_image.mpr ⟨i,
          mem_filter.mpr ⟨mem_Ioo.mpr ⟨hi, hil⟩, hs'⟩, rfl⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, by rwa [add_comm]⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, hs⟩)
  have hc := (card_le_card hcover).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans hE) _)) _
  have hcQ : (R : ℚ) ≤ (bad x R).card + (bad m R).card + m := by
    rw [Nat.card_Ioc, Nat.sub_zero, ← Nat.add_assoc] at hc
    exact_mod_cast hc
  have hmR : m ≤ R := by omega
  have h1 := bad_bound x K hx
  have h2 := bad_bound m K hmR
  change ((bad x R).card : ℚ) ≤ (35/72 : ℚ) * R + K + 2 at h1
  change ((bad m R).card : ℚ) ≤ (35/72 : ℚ) * R + K + 2 at h2
  have h3 : (200 : ℚ) * K ≤ R := by exact_mod_cast hKR
  have h4 : (m : ℚ) ≤ K := by exact_mod_cast hmK
  have h5 : (200 : ℚ) ≤ K := by exact_mod_cast hK
  linarith
