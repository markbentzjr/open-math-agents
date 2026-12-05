import OMAStatements.S_mo_292555

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_292555.main := by
  intro A B _ _ _ L R _ _ adj _ X Y Z s m hs
  let W := (MorphismProperty.isomorphisms B).inverseImage L
  let p := pullback.snd s m
  let q := pullback.fst s m
  have hWs : W s := hs
  let φ : W.LeftFraction Y X :=
    { f := m
      s := s
      hs := hWs }
  obtain ⟨ψ, hψ⟩ := φ.exists_rightFraction
  let t : ψ.X' ⟶ pullback s m := pullback.lift ψ.f ψ.s hψ.symm
  have hpt : t ≫ p = ψ.s := pullback.lift_snd _ _ _
  have hqt : t ≫ q = ψ.f := pullback.lift_fst _ _ _
  have hsψ : IsIso (L.map ψ.s) := ψ.hs
  let r : L.obj Y ⟶ L.obj (pullback s m) := inv (L.map ψ.s) ≫ L.map t
  have hpr : r ≫ L.map p = 𝟙 _ := by
    dsimp [r]
    rw [Category.assoc, ← L.map_comp, hpt]
    simp
  let χ : W.LeftFraction (pullback s m) ψ.X' :=
    { f := p
      s := ψ.s
      hs := ψ.hs }
  obtain ⟨ω, hω⟩ := χ.exists_rightFraction
  have hpw : ω.s ≫ p = ω.f ≫ ψ.s := hω
  have heq : ω.s ≫ q ≫ s = (ω.f ≫ t) ≫ q ≫ s := by
    calc
      ω.s ≫ q ≫ s = ω.s ≫ p ≫ m := by
        dsimp [q, p]
        simp only [Category.assoc, pullback.condition]
      _ = ω.f ≫ ψ.s ≫ m := by
        simpa only [Category.assoc] using congrArg (fun z => z ≫ m) hpw
      _ = ω.f ≫ ψ.f ≫ s := by
        simpa only [Category.assoc] using congrArg (fun z => ω.f ≫ z) hψ
      _ = ω.f ≫ (t ≫ q) ≫ s := by rw [hqt]
      _ = (ω.f ≫ t) ≫ q ≫ s := by simp only [Category.assoc]
  obtain ⟨T, u, hu, hu_eq⟩ :=
    MorphismProperty.HasRightCalculusOfFractions.ext
      (ω.s ≫ q) ((ω.f ≫ t) ≫ q) s hWs (by simpa only [Category.assoc] using heq)
  have hp_eq : u ≫ ω.s ≫ p = u ≫ (ω.f ≫ t) ≫ p := by
    simp only [Category.assoc, hpw, hpt]
  have hmaps : u ≫ ω.s = u ≫ ω.f ≫ t := by
    apply pullback.hom_ext
    · simpa only [Category.assoc] using hu_eq
    · simpa only [Category.assoc] using hp_eq
  have hu_iso : IsIso (L.map u) := hu
  have hω_iso : IsIso (L.map ω.s) := ω.hs
  have hLt : L.map ω.s = L.map ω.f ≫ L.map t := by
    apply (cancel_epi (L.map u)).1
    simpa only [← L.map_comp, Category.assoc] using congrArg L.map hmaps
  have hpwL : L.map ω.s ≫ L.map p = L.map ω.f ≫ L.map ψ.s := by
    simpa only [← L.map_comp] using congrArg L.map hpw
  have hrp : L.map p ≫ r = 𝟙 _ := by
    apply (cancel_epi (L.map ω.s)).1
    dsimp [r]
    simp only [Category.assoc, Category.comp_id]
    rw [← Category.assoc, hpwL, Category.assoc, IsIso.hom_inv_id_assoc, ← hLt]
  exact ⟨⟨r, hrp, hpr⟩⟩
