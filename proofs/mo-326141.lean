import OMAStatements.S_mo_326141

theorem OMA.solution : type_of% @OMA.S_mo_326141.main := by
  intro α _ _ _
  classical
  let toLin : α →o LinearExtension α := toLinearExtension
  have h_inj : Function.Injective toLin := fun _ _ h => h
  let S_ge : α → Finset α := fun x =>
    Finset.univ.filter (fun y => toLin x ≤ toLin y)
  let S_gt : α → Finset α := fun x =>
    Finset.univ.filter (fun y => toLin x < toLin y)
  let up : α → Finset α := fun a =>
    Finset.univ.filter (fun y => a ≤ y)
  have mem_Sge : ∀ {x y : α}, y ∈ S_ge x ↔ toLin x ≤ toLin y := by
    intro x y
    simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and]
  have mem_Sgt : ∀ {x y : α}, y ∈ S_gt x ↔ toLin x < toLin y := by
    intro x y
    simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and]
  have mem_up : ∀ {a y : α}, y ∈ up a ↔ a ≤ y := by
    intro a y
    simp only [up, Finset.mem_filter, Finset.mem_univ, true_and]
  let S_fam : Finset (Finset α) :=
    insert ∅ (Finset.univ.image S_ge)
  let F : Finset (Finset α) :=
    S_fam ∪ (Finset.univ ×ˢ S_fam).image (fun p => up p.1 ∩ p.2)
  have h_univ_Sfam : (Finset.univ : Finset α) ∈ S_fam := by
    by_cases hne : (Finset.univ : Finset α).Nonempty
    · obtain ⟨x₀, _, hx₀⟩ :=
        Finset.mem_image.mp
          (Finset.min'_mem (Finset.univ.image toLin) (hne.image toLin))
      have h_eq : S_ge x₀ = Finset.univ := by
        ext y
        rw [mem_Sge]
        simp only [Finset.mem_univ, iff_true]
        rw [hx₀]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
      rw [← h_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x₀))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Finset.mem_insert_self _ _
  have h_up_mem : ∀ a : α, up a ∈ F := by
    intro a
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, Finset.univ), ?_, ?_⟩)
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ a, h_univ_Sfam⟩
    · exact Finset.inter_univ (up a)
  have h_inter_mem : ∀ a : α, ∀ S ∈ S_fam, up a ∩ S ∈ F := by
    intro a S hS
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, S), ?_, rfl⟩)
    exact Finset.mem_product.mpr ⟨Finset.mem_univ a, hS⟩
  have h_Sgt_mem : ∀ x : α, S_gt x ∈ S_fam := by
    intro x
    by_cases hne : (S_gt x).Nonempty
    · obtain ⟨z, hz, hzmin⟩ :=
        Finset.mem_image.mp
          (Finset.min'_mem ((S_gt x).image toLin) (hne.image toLin))
      have h_eq : S_gt x = S_ge z := by
        ext y
        rw [mem_Sgt, mem_Sge]
        constructor
        · intro hy
          rw [hzmin]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_Sgt.mpr hy))
        · intro hy
          exact lt_of_lt_of_le (mem_Sgt.mp hz) hy
      rw [h_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ z))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Finset.mem_insert_self _ _
  refine ⟨F, ?_, ?_⟩
  · have hS : S_fam.card ≤ Fintype.card α + 1 := by
      calc S_fam.card
          ≤ (Finset.univ.image S_ge).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset α).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = Fintype.card α + 1 := by rw [Finset.card_univ]
    calc F.card
        ≤ S_fam.card + ((Finset.univ ×ˢ S_fam).image (fun p => up p.1 ∩ p.2)).card :=
          Finset.card_union_le _ _
      _ ≤ S_fam.card + (Finset.univ ×ˢ S_fam).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = S_fam.card + Fintype.card α * S_fam.card := by
          rw [Finset.card_product, Finset.card_univ]
      _ = (Fintype.card α + 1) * S_fam.card := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ (Fintype.card α + 1) * (Fintype.card α + 1) :=
          Nat.mul_le_mul_left _ hS
      _ = (Fintype.card α + 1) ^ 2 := by rw [Nat.pow_two]
  · refine ⟨Finset.mem_union_left _ h_univ_Sfam, ?_, ?_⟩
    · have h_up_upper : ∀ a : α, IsUpperSet (up a : Set α) := by
        intro a y z hyz hy
        rw [Finset.mem_coe, mem_up] at hy ⊢
        exact le_trans hy hyz
      have h_Sge_upper : ∀ x : α, IsUpperSet (S_ge x : Set α) := by
        intro x y z hyz hy
        rw [Finset.mem_coe, mem_Sge] at hy ⊢
        exact le_trans hy (toLin.monotone hyz)
      have h_Sfam_upper : ∀ S ∈ S_fam, IsUpperSet (S : Set α) := by
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS
        · rw [Finset.coe_empty]
          exact isUpperSet_empty
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
          exact h_Sge_upper x
      intro U hU
      rcases Finset.mem_union.mp hU with hU | hU
      · exact h_Sfam_upper U hU
      · obtain ⟨⟨a, S⟩, hp, rfl⟩ := Finset.mem_image.mp hU
        rw [Finset.coe_inter]
        exact (h_up_upper a).inter (h_Sfam_upper S (Finset.mem_product.mp hp).2)
    · intro U hU
      rcases Finset.mem_union.mp hU with hU | hU
      · rcases Finset.mem_insert.mp hU with rfl | hU
        · exact Or.inl rfl
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hU
          by_cases heq : S_ge x = up x
          · refine Or.inr (Or.inl ⟨x, mem_Sge.mpr le_rfl, fun y hy => ?_⟩)
            rw [heq, mem_up] at hy
            exact hy
          · refine Or.inr (Or.inr ⟨up x, h_up_mem x, S_gt x,
              Finset.mem_union_left _ (h_Sgt_mem x), ?_, ?_, ?_,
              h_inter_mem x _ (h_Sgt_mem x)⟩)
            · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, Ne.symm heq⟩
              intro y hy
              exact mem_Sge.mpr (toLin.monotone (mem_up.mp hy))
            · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
              · intro y hy
                exact mem_Sge.mpr (le_of_lt (mem_Sgt.mp hy))
              · intro h
                exact lt_irrefl (toLin x) (mem_Sgt.mp (h ▸ mem_Sge.mpr le_rfl))
            · ext y
              rw [Finset.mem_union, mem_up, mem_Sgt, mem_Sge]
              constructor
              · rintro (hy | hy)
                · exact toLin.monotone hy
                · exact le_of_lt hy
              · intro hy
                rcases lt_or_eq_of_le hy with hlt | heq'
                · exact Or.inr hlt
                · exact Or.inl (le_of_eq (h_inj heq'))
      · obtain ⟨⟨a, S⟩, hp, rfl⟩ := Finset.mem_image.mp hU
        have hS : S ∈ S_fam := (Finset.mem_product.mp hp).2
        by_cases hne : (up a ∩ S).Nonempty
        · have hSne : S ≠ ∅ := by
            intro h
            rw [h, Finset.inter_empty] at hne
            exact Finset.not_nonempty_empty hne
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hS).resolve_left hSne)
          obtain ⟨z, hz, hzmin⟩ :=
            Finset.mem_image.mp
              (Finset.min'_mem ((up a ∩ S_ge x).image toLin) (hne.image toLin))
          have haz : a ≤ z := mem_up.mp (Finset.mem_inter.mp hz).1
          have hxz : toLin x ≤ toLin z := mem_Sge.mp (Finset.mem_inter.mp hz).2
          by_cases heq : up a ∩ S_ge x = up z
          · refine Or.inr (Or.inl ⟨z, hz, fun y hy => ?_⟩)
            rw [heq, mem_up] at hy
            exact hy
          · have h_sub_up : up z ⊆ up a := fun y hy =>
              mem_up.mpr (le_trans haz (mem_up.mp hy))
            refine Or.inr (Or.inr ⟨up z, h_up_mem z, up a ∩ S_gt z,
              h_inter_mem a _ (h_Sgt_mem z), ?_, ?_, ?_, ?_⟩)
            · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, Ne.symm heq⟩
              intro y hy
              exact Finset.mem_inter.mpr
                ⟨h_sub_up hy, mem_Sge.mpr (le_trans hxz (toLin.monotone (mem_up.mp hy)))⟩
            · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
              · intro y hy
                rcases Finset.mem_inter.mp hy with ⟨hya, hygt⟩
                exact Finset.mem_inter.mpr
                  ⟨hya, mem_Sge.mpr (le_trans hxz (le_of_lt (mem_Sgt.mp hygt)))⟩
              · intro h
                exact lt_irrefl (toLin z) (mem_Sgt.mp (Finset.mem_inter.mp (h ▸ hz)).2)
            · ext y
              rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter,
                mem_up, mem_up, mem_Sgt, mem_Sge]
              constructor
              · rintro (hy | ⟨hya, hygt⟩)
                · exact ⟨le_trans haz hy, le_trans hxz (toLin.monotone hy)⟩
                · exact ⟨hya, le_trans hxz (le_of_lt hygt)⟩
              · rintro ⟨hya, hyx⟩
                have hzy : toLin z ≤ toLin y := by
                  rw [hzmin]
                  exact Finset.min'_le _ _
                    (Finset.mem_image_of_mem _
                      (Finset.mem_inter.mpr ⟨mem_up.mpr hya, mem_Sge.mpr hyx⟩))
                rcases lt_or_eq_of_le hzy with hlt | heq'
                · exact Or.inr ⟨hya, hlt⟩
                · exact Or.inl (le_of_eq (h_inj heq'))
            · rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr h_sub_up]
              exact h_inter_mem z _ (h_Sgt_mem z)
        · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
