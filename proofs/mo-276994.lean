import OMAStatements.S_mo_276994

theorem OMA.solution : type_of% @OMA.S_mo_276994.main := by
  intro n hn
  constructor
  · rw [Nat.card_divisors hn.ne', ← Finset.prod_const]
    refine Finset.prod_le_prod' fun p hp => ?_
    have hp' : n.factorization p ≠ 0 := by
      simpa [← Nat.support_factorization] using hp
    omega
  · let a := n.sqrt
    let b := if a * a = n then a - 1 else a
    have haPos : 0 < a := Nat.sqrt_pos.mpr hn
    have ha : a * a ≤ n := Nat.sqrt_le n
    have ha' : n < (a+1)*(a+1) := Nat.lt_succ_sqrt n
    have incl : n.divisors ⊆ Finset.Icc 1 a ∪ (Finset.Icc 1 b).image (n / ·) := by
      intro d hd
      have hpos := Nat.pos_of_mem_divisors hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      by_cases hsmall : d ≤ a
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hpos,hsmall⟩)
      · obtain ⟨q, hq⟩ := hdvd
        have hqpos : 0 < q := by by_contra! h; simp_all
        have hqa : q ≤ a := by
          by_contra! h
          have hh := Nat.mul_le_mul (show a+1 ≤ d by omega) (show a+1 ≤ q by omega)
          omega
        have hqb : q ≤ b := by
          dsimp [b]
          split_ifs with he
          · have hne : q ≠ a := by
              rintro rfl
              nlinarith
            omega
          · exact hqa
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,
          Finset.mem_Icc.mpr ⟨hqpos,hqb⟩, by simp [hq, hqpos]⟩)
    have hc : n.divisors.card ≤ a+b := calc
      _ ≤ _ := Finset.card_le_card incl
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _
      _ = _ := by simp
    by_cases he : a*a = n
    · have hlt : n.divisors.card < 2*a := by simp [b, he] at hc; omega
      have hh := Nat.mul_self_lt_mul_self hlt
      nlinarith
    · have hle : n.divisors.card ≤ 2*a := by simp [b, he] at hc; omega
      have hh := Nat.mul_self_le_mul_self hle
      have hlt := lt_of_le_of_ne ha he
      nlinarith
