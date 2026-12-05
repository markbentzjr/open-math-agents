import OMAStatements.S_arxiv_1912_06302

private theorem unique_third {p q x y : Fin 3}
    (h : p ≠ q) (hx : x ≠ p ∧ x ≠ q) (hy : y ≠ p ∧ y ≠ q) : x = y := by
  fin_cases p <;> fin_cases q <;> fin_cases x <;> fin_cases y <;> simp_all

private theorem exists_third (p q : Fin 3) : ∃ x : Fin 3, x ≠ p ∧ x ≠ q := by
  fin_cases p <;> fin_cases q <;> decide

private theorem two_color_triangle {n : ℕ} (hn : 5 ≤ n)
    (color : Fin n → Fin n → Fin 3)
    (symm : ∀ u v, color u v = color v u)
    (uses : ∀ c, ∃ u v, u ≠ v ∧ color u v = c) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      color a b = color a c ∧ color a b ≠ color b c := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let other (i : Fin 4) : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
  have different (i : Fin 4) : a ≠ other i := by
    intro e
    have := congrArg Fin.val e
    simp [a, other] at this
  have notInj : ¬ Function.Injective (fun i => color a (other i)) := by
    intro h
    have hcard := Fintype.card_le_of_injective _ h
    simp at hcard
  have collide : ∃ i j : Fin 4, color a (other i) = color a (other j) ∧ i ≠ j := by
    by_contra h
    apply notInj
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hij, hne⟩
  obtain ⟨i, j, hij, hne⟩ := collide
  let b := other i
  let c := other j
  have hab : a ≠ b := different i
  have hac : a ≠ c := different j
  have hbc : b ≠ c := by
    intro e
    apply hne
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Fin.val e)
  by_contra! notwo
  have close (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (h : color x y = color x z) : color y z = color x y := by
    exact (notwo x y z hxy hxz hyz h).symm
  let first := color a b
  have first_ac : color a c = first := hij.symm
  have first_bc : color b c = first := close a b c hab hac hbc hij
  have allFromA (z : Fin n) (haz : a ≠ z) : color a z = first := by
    by_cases hz : z = b ∨ z = c
    · rcases hz with rfl | rfl
      · rfl
      · exact first_ac
    have hzb : z ≠ b := fun e => hz (Or.inl e)
    have hzc : z ≠ c := fun e => hz (Or.inr e)
    by_contra second
    have next {u : Fin n} (hu : a ≠ u) (huz : u ≠ z) (hfirst : color a u = first) :
        color u z ≠ first ∧ color u z ≠ color a z := by
      constructor
      · intro h
        have hb := close u a z hu.symm huz haz
          (by rw [symm u a, hfirst, h])
        exact second (hb.trans (by rw [symm u a, hfirst]))
      · intro h
        have hb := close z a u haz.symm huz.symm hu
          (by rw [symm z a, symm z u, h])
        exact second ((symm a z).trans (hb.symm.trans hfirst))
    have hbz := next hab hzb.symm rfl
    have hcz := next hac hzc.symm first_ac
    have hzEq : color z b = color z c := by
      rw [symm z b, symm z c]
      exact unique_third (Ne.symm second) hbz hcz
    exact hbz.1 ((symm b z).trans ((close z b c hzb hzc hbc hzEq).symm.trans first_bc))
  obtain ⟨third, hthird, _⟩ := exists_third first first
  obtain ⟨u, v, huv, hcuv⟩ := uses third
  apply hthird
  rw [← hcuv]
  by_cases hu : a = u
  · subst u
    exact allFromA v huv
  by_cases hv : a = v
  · subst v
    exact (symm u a).trans (allFromA u hu)
  exact close a u v hu hv huv ((allFromA u hu).trans (allFromA v hv).symm) |>.trans
    (allFromA u hu)

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06302.main := by
  intro n hn color symm uses
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hsame, hdiff⟩ := two_color_triangle hn color symm uses
  obtain ⟨green, hg₁, hg₂⟩ := exists_third (color a b) (color b c)
  obtain ⟨u, v, huv, huvg⟩ := uses green
  by_contra! noRainbow
  have along (x y z t : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t)
      (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t) (h : color x y ≠ color y z) :
      color z t = color x y ∨ color z t = color y z := by
    by_contra! nonequal
    exact nonequal.2 (noRainbow x y z t hxy hxz hxt hyz hyt hzt h
      (Ne.symm nonequal.1)).symm
  have connects (x : Fin n) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
      (color a x = color a b ∨ color a x = color b c) ∧
      (color b x = color a b ∨ color b x = color b c) ∧
      (color c x = color a b ∨ color c x = color b c) := by
    refine ⟨?_, ?_, ?_⟩
    · have h := along c b a x hbc.symm hac.symm hxc.symm hab.symm hxb.symm hxa.symm
        (by rw [symm c b, symm b a]; exact hdiff.symm)
      rw [symm c b, symm b a] at h
      exact h.symm
    · have h := along a c b x hac hab hxa.symm hbc.symm hxc.symm hxb.symm
        (by rw [← hsame, symm c b]; exact hdiff)
      rwa [← hsame, symm c b] at h
    · exact along a b c x hab hac hxa.symm hbc hxb.symm hxc.symm hdiff
  have greenOutside (x y : Fin n) (hxy : x ≠ y) (hgreen : color x y = green) :
      x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    have h₁ : color x y ≠ color a b := hgreen ▸ hg₁
    have h₂ : color x y ≠ color b c := hgreen ▸ hg₂
    have reject (z : Fin n) (e : x = z) (hz : z = a ∨ z = b ∨ z = c) : False := by
      subst x
      by_cases hout : y ≠ a ∧ y ≠ b ∧ y ≠ c
      · obtain ⟨ha, hb, hc⟩ := connects y hout.1 hout.2.1 hout.2.2
        rcases hz with rfl | rfl | rfl
        · exact ha.elim h₁ h₂
        · exact hb.elim h₁ h₂
        · exact hc.elim h₁ h₂
      · have inside : y = a ∨ y = b ∨ y = c := by
          by_contra! h
          exact hout h
        have hba := symm b a
        have hca := symm c a
        have hcb := symm c b
        rcases hz with rfl | rfl | rfl <;>
          rcases inside with rfl | rfl | rfl <;> grind
    exact ⟨fun h => reject a h (Or.inl rfl), fun h => reject b h (Or.inr (Or.inl rfl)),
      fun h => reject c h (Or.inr (Or.inr rfl))⟩
  obtain ⟨hua, hub, huc⟩ := greenOutside u v huv huvg
  obtain ⟨hva, hvb, hvc⟩ := greenOutside v u huv.symm ((symm v u).trans huvg)
  rcases (connects u hua hub huc).2.1 with hbu | hbu
  · have h := along c b u v hbc.symm huc.symm hvc.symm hub.symm hvb.symm huv
      (by rw [symm c b, hbu]; exact hdiff.symm)
    rw [symm c b, hbu, huvg] at h
    exact h.elim hg₂ hg₁
  · have h := along a b u v hab hua.symm hva.symm hub.symm hvb.symm huv (hbu ▸ hdiff)
    rw [hbu, huvg] at h
    exact h.elim hg₁ hg₂
