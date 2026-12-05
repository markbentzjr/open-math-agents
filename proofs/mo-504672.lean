import OMAStatements.S_mo_504672

namespace OMA.S_mo_504672

/-- The trace of a permutation matrix in characteristic `p` counts its fixed points.
For a permutation of p-power order, subtracting this matrix from the identity
gives a nilpotent matrix, so their traces agree. -/
private theorem permutation_congruence {p : ℕ} [Fact p.Prime] {X : Type*} [Finite X]
    (σ : Equiv.Perm X) {k : ℕ} (hσ : σ ^ p ^ k = 1) :
    Nat.card X ≡ Nat.card (Function.fixedPoints σ) [MOD p] := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => simp [Nat.ModEq]
  | inr h =>
    let := Fintype.ofFinite X
    let M := σ.permMatrix (ZMod p)
    have hpow : M ^ p ^ k = 1 := by
      let φ := Matrix.permMatrixHom (n := X) (R := ZMod p)
      have he : σ⁻¹ ^ p ^ k = 1 := by rw [inv_pow, hσ, inv_one]
      have hm := congrArg φ he
      rw [map_pow, map_one] at hm
      simpa [φ, M] using hm
    have hnil : IsNilpotent (1 - M) :=
      ⟨p ^ k, by rw [sub_pow_char_pow_of_commute p k (Commute.one_left M),
        one_pow, hpow, sub_self]⟩
    have ht := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    rw [Matrix.trace_sub, sub_eq_zero, Matrix.trace_one, Matrix.trace_permutation] at ht
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      simpa only [Nat.card_eq_fintype_card (α := X), Nat.card_coe_set_eq] using ht)

/-- Obtain the group-theoretic input directly from the class equation. Each
noncentral conjugacy class has size a positive power of `p`. -/
private theorem nontrivial_center {p : ℕ} [hp : Fact p.Prime] {G : Type*}
    [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G) :
    Nontrivial (Subgroup.center G) := by
  classical
  let := Fintype.ofFinite (ConjClasses.noncenter G)
  have hclass (C : ConjClasses G) (hC : C ∈ ConjClasses.noncenter G) :
      p ∣ Nat.card C.carrier := by
    obtain ⟨g, rfl⟩ := C.exists_rep
    obtain ⟨k, hk⟩ := (hG.of_equiv ConjAct.toConjAct).card_orbit g
    rw [ConjAct.orbit_eq_carrier_conjClasses] at hk
    have hlt : 1 < Nat.card (ConjClasses.mk g).carrier :=
      Set.one_lt_ncard_iff_nontrivial.mpr hC
    rw [hk] at hlt ⊢
    exact dvd_pow_self _ (fun hz => by simp [hz] at hlt)
  have he := Group.nat_card_center_add_sum_card_noncenter_eq_card G
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype] at he
  have hs := Finset.dvd_sum (s := Finset.univ) (fun (C : ConjClasses.noncenter G) _ =>
    hclass C.1 C.2)
  have hdiv := hG.card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
  rw [← he] at hdiv
  have hc : p ∣ Nat.card (Subgroup.center G) := (Nat.dvd_add_iff_left hs).mpr hdiv
  exact Finite.one_lt_card_iff_nontrivial.mp <|
    hp.out.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hc)

/-- At each step, take the fixed set of a nonidentity central permutation in
the finite image. It is invariant under the entire group, so the argument
can be repeated there. -/
private theorem fixedPoints_congruence {p : ℕ} [Fact p.Prime] {P : Type*} [Group P]
    (hP : IsPGroup p P) (X : Type*) [Finite X] [MulAction P X] :
    Nat.card X ≡ Nat.card (MulAction.fixedPoints P X) [MOD p] := by
  classical
  let ρ := MulAction.toPermHom P X
  by_cases htriv : ∀ g : P, ρ g = 1
  · have hall : MulAction.fixedPoints P X = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x g => Equiv.congr_fun (htriv g) x
    rw [hall, Nat.card_coe_set_eq, Set.ncard_univ]
  · obtain ⟨g, hg⟩ := not_forall.mp htriv
    have : Nontrivial ρ.range :=
      ⟨⟨ρ.rangeRestrict g, 1, fun he => hg (congrArg Subtype.val he)⟩⟩
    have hImage := hP.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
    have := nontrivial_center hImage
    obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center ρ.range)
    let σ : Equiv.Perm X := z.val.val
    have hσ : σ ≠ 1 := fun he => hz (Subtype.ext (Subtype.ext he))
    have hcomm (a : P) : σ * ρ a = ρ a * σ :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property (ρ.rangeRestrict a)).symm
    let Y : SubMulAction P X :=
      { carrier := Function.fixedPoints σ
        smul_mem' := fun a {x} hx =>
          (Equiv.congr_fun (hcomm a) x).trans (congrArg (fun t : X => a • t) hx) }
    obtain ⟨a, ha⟩ : ∃ a : P, ρ a = σ := z.val.property
    have hcontains (x : MulAction.fixedPoints P X) : x.val ∈ Y := by
      change σ x.val = x.val
      rw [← ha]
      exact x.property a
    let e : MulAction.fixedPoints P Y ≃ MulAction.fixedPoints P X :=
      { toFun := fun y => ⟨y.val.val, fun b => congrArg Subtype.val (y.property b)⟩
        invFun := fun x => ⟨⟨x.val, hcontains x⟩, fun b => Subtype.ext (x.property b)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    obtain ⟨k, hk⟩ := hImage z.val
    have step : Nat.card X ≡ Nat.card Y [MOD p] :=
      permutation_congruence σ (k := k) (congrArg Subtype.val hk)
    have smaller : Nat.card Y < Nat.card X :=
      Set.ncard_lt_card (s := Function.fixedPoints σ) fun he =>
        hσ (Equiv.ext fun x => Set.eq_univ_iff_forall.mp he x)
    rw [← Nat.card_congr e]
    exact step.trans (fixedPoints_congruence hP Y)
termination_by Nat.card X
decreasing_by exact smaller

end OMA.S_mo_504672

theorem OMA.solution : type_of% @OMA.S_mo_504672.main := by
  intro p _ P _ X _ _ hP
  exact OMA.S_mo_504672.fixedPoints_congruence hP X
