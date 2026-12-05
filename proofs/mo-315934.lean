import OMAStatements.S_mo_315934

open CategoryTheory OMA.S_mo_315934

/- Naturality would make every torsion element the image of the universal
element. Mapping cannot increase its order, even into a larger cyclic group. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315934.main) := by
  rintro ⟨A, ⟨R⟩⟩
  let a := R.equiv A (𝟙 A)
  let m := orderOf a.val
  let G := GrpCat.of (Multiplicative (ZMod (m + 1)))
  let g : G := Multiplicative.ofAdd (1 : ZMod (m + 1))
  have hg : orderOf g = m + 1 := (orderOf_ofAdd_eq_addOrderOf (1 : ZMod (m+1))).trans (ZMod.addOrderOf_one _)
  let u := (⟨g, orderOf_pos_iff.mp (by rw [hg]; exact Nat.succ_pos _)⟩ : {x : G // IsOfFinOrder x})
  let f := (R.equiv G).symm u
  have he := R.compatible A G (𝟙 A) f
  rw [Category.id_comp, show R.equiv G f = u from (R.equiv G).apply_symm_apply _] at he
  change g = f.hom a.val at he
  have hd := orderOf_map_dvd f.hom a.val
  rw [← he, hg] at hd
  exact Nat.not_dvd_of_pos_of_lt a.property.orderOf_pos (Nat.lt_succ_self m) hd
