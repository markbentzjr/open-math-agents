import OMAStatements.S_mo_157586

/-!
Proof. Let Ω = G/H with base coset o, whose stabilizer is H. Let N be the group of functions
Ω → G, on which G acts by (g·u)(i) = u(g⁻¹ i), and let B = N ⋊ G (a wreath product), with
projection π : B → G.

- P = π⁻¹(H). The map e : P → G, e(u, h) = u(o), is a surjective homomorphism, because h fixes o.
- A = e⁻¹(H) = {(u, h) : h ∈ H, u(o) ∈ H}.

Then e gives (A ⊂ P) ∼ (H ⊂ G) and π gives (P ⊂ B) ∼ (H ⊂ G); both kernels lie in the smaller
group. A < P < B because H ≠ G.

Let A < Q < B.
- If Q ⊂ P (`below`): e(Q) is a subgroup of G that contains H and an element outside H, so
  e(Q) = G. For p in P pick q in Q with e(q) = e(p); then q⁻¹ p lies in A ⊂ Q, so p is in Q.
  Hence Q = P.
- If Q is not inside P (`above`): pick q = (v, g) in Q with g not in H, so g·o ≠ o. For a function
  n that is 1 away from o, the conjugate q⁻¹ (n, 1) q has top component 1 and value 1 at o, so it
  lies in A, and (n, 1) lies in Q. Functions with value 1 at o give elements of A. So N ⊂ Q.
  Also π(Q) contains H and g, so π(Q) = G. Hence Q = B, which is excluded.
-/

universe u

/-- The action of `G` on functions `G ⧸ H → G` by permuting the coordinates. -/
noncomputable def phi {G : Type u} [Group G] (H : Subgroup G) : G →* MulAut ((G ⧸ H) → G) where
  toFun g := MulEquiv.arrowCongr (MulAction.toPerm g) (MulEquiv.refl G)
  map_one' := by
    ext u i
    simp
  map_mul' a b := by
    ext u i
    simp [mul_smul]

theorem phi_apply {G : Type u} [Group G] (H : Subgroup G) (g : G) (u : (G ⧸ H) → G) (i : G ⧸ H) :
    phi H g u i = u (g⁻¹ • i) := rfl

theorem phi_symm_apply {G : Type u} [Group G] (H : Subgroup G) (g : G) (u : (G ⧸ H) → G)
    (i : G ⧸ H) : (phi H g).symm u i = u (g • i) := rfl

/-- The base coset. -/
def oo {G : Type u} [Group G] (H : Subgroup G) : G ⧸ H := ((1 : G) : G ⧸ H)

theorem smul_oo {G : Type u} [Group G] (H : Subgroup G) {g : G} : g • oo H = oo H ↔ g ∈ H := by
  unfold oo
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
  simp

/-- The subgroup `P` of the wreath product: top component in `H`. -/
noncomputable def PP {G : Type u} [Group G] (H : Subgroup G) : Subgroup (((G ⧸ H) → G) ⋊[phi H] G) :=
  H.comap SemidirectProduct.rightHom

theorem mem_PP {G : Type u} [Group G] (H : Subgroup G) {b : ((G ⧸ H) → G) ⋊[phi H] G} :
    b ∈ PP H ↔ b.right ∈ H := Iff.rfl

/-- Evaluation at the base coset, a homomorphism on `P`. -/
noncomputable def ee {G : Type u} [Group G] (H : Subgroup G) : PP H →* G where
  toFun p := p.1.left (oo H)
  map_one' := rfl
  map_mul' p q := by
    have hp : p.1.right ∈ H := p.2
    show (p.1 * q.1).left (oo H) = _
    rw [SemidirectProduct.mul_left, Pi.mul_apply, phi_apply, (smul_oo H).mpr (H.inv_mem hp)]

/-- The subgroup `A`: top component in `H` and value at the base coset in `H`. -/
noncomputable def AA {G : Type u} [Group G] (H : Subgroup G) : Subgroup (((G ⧸ H) → G) ⋊[phi H] G) :=
  (H.comap (ee H)).map (PP H).subtype

theorem mem_AA {G : Type u} [Group G] (H : Subgroup G) {b : ((G ⧸ H) → G) ⋊[phi H] G} :
    b ∈ AA H ↔ b.right ∈ H ∧ b.left (oo H) ∈ H := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2, hp⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨b, h1⟩, h2, rfl⟩

theorem top_of {G : Type u} [Group G] {H : Subgroup G} (hH : IsCoatom H) (S : Subgroup G)
    (hS : H ≤ S) {g : G} (hg : g ∈ S) (hgH : g ∉ H) : S = ⊤ :=
  hH.2 S (SetLike.lt_iff_le_and_exists.mpr ⟨hS, g, hg, hgH⟩)

theorem exists_notMem {G : Type u} [Group G] {H : Subgroup G} (hH : IsCoatom H) :
    ∃ g : G, g ∉ H := by
  by_contra h
  exact hH.1 (eq_top_iff.mpr fun g _ => not_not.mp fun hg => h ⟨g, hg⟩)

theorem AA_lt_PP {G : Type u} [Group G] {H : Subgroup G} (hH : IsCoatom H) : AA H < PP H := by
  obtain ⟨g, hg⟩ := exists_notMem hH
  refine SetLike.lt_iff_le_and_exists.mpr ⟨fun b hb => ((mem_AA H).mp hb).1,
    ⟨fun _ => g, 1⟩, H.one_mem, fun h => hg ((mem_AA H).mp h).2⟩

theorem PP_lt_top {G : Type u} [Group G] {H : Subgroup G} (hH : IsCoatom H) : PP H < ⊤ := by
  obtain ⟨g, hg⟩ := exists_notMem hH
  refine lt_top_iff_ne_top.mpr fun h => hg ?_
  have hm : (⟨1, g⟩ : ((G ⧸ H) → G) ⋊[phi H] G) ∈ PP H := h ▸ Subgroup.mem_top _
  exact hm

theorem ee_surj {G : Type u} [Group G] (H : Subgroup G) : Function.Surjective (ee H) :=
  fun g => ⟨⟨⟨fun _ => g, 1⟩, H.one_mem⟩, rfl⟩

theorem below {G : Type u} [Group G] {H : Subgroup G} (hH : IsCoatom H)
    (Q : Subgroup (((G ⧸ H) → G) ⋊[phi H] G)) (hAQ : AA H < Q) (hQP : Q ≤ PP H) : Q = PP H := by
  refine le_antisymm hQP fun p hp => ?_
  obtain ⟨q, hqQ, hqA⟩ := SetLike.exists_of_lt hAQ
  have hqP : q ∈ PP H := hQP hqQ
  have hS : (Q.subgroupOf (PP H)).map (ee H) = ⊤ := by
    refine top_of hH _ (fun h hh => ?_) (g := q.left (oo H)) ⟨⟨q, hqP⟩, hqQ, rfl⟩
      (fun h => hqA ((mem_AA H).mpr ⟨hqP, h⟩))
    exact ⟨⟨⟨fun _ => h, 1⟩, H.one_mem⟩, hAQ.le ((mem_AA H).mpr ⟨H.one_mem, hh⟩), rfl⟩
  have hmem : ee H ⟨p, hp⟩ ∈ (Q.subgroupOf (PP H)).map (ee H) := hS ▸ Subgroup.mem_top _
  obtain ⟨q', hq'Q, hq'⟩ := hmem
  have hq'Q' : (q' : ((G ⧸ H) → G) ⋊[phi H] G) ∈ Q := hq'Q
  have h1 : ee H (q'⁻¹ * ⟨p, hp⟩) = 1 := by rw [map_mul, map_inv, hq', inv_mul_cancel]
  have hA : ((q'⁻¹ * ⟨p, hp⟩ : PP H) : ((G ⧸ H) → G) ⋊[phi H] G) ∈ AA H :=
    ⟨q'⁻¹ * ⟨p, hp⟩, by show ee H _ ∈ H; rw [h1]; exact H.one_mem, rfl⟩
  have h2 : (q' : ((G ⧸ H) → G) ⋊[phi H] G)⁻¹ * p ∈ Q := hAQ.le hA
  have := Q.mul_mem hq'Q' h2
  rwa [mul_inv_cancel_left] at this

theorem above {G : Type u} [Group G] {H : Subgroup G} (hH : IsCoatom H)
    (Q : Subgroup (((G ⧸ H) → G) ⋊[phi H] G)) (hAQ : AA H ≤ Q) (hQP : ¬ Q ≤ PP H) : Q = ⊤ := by
  obtain ⟨q, hqQ, hqP⟩ := SetLike.not_le_iff_exists.mp hQP
  have hq : q.right ∉ H := hqP
  have hqo : q.right • oo H ≠ oo H := fun h => hq ((smul_oo H).mp h)
  have hsupp : ∀ n : (G ⧸ H) → G, (∀ i, i ≠ oo H → n i = 1) →
      (⟨n, 1⟩ : ((G ⧸ H) → G) ⋊[phi H] G) ∈ Q := by
    intro n hn
    have hc : q⁻¹ * ⟨n, 1⟩ * q ∈ AA H := by
      rw [mem_AA]
      constructor
      · simp [H.one_mem]
      · have : (q⁻¹ * ⟨n, 1⟩ * q).left (oo H) = 1 := by
          simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, phi_symm_apply, hn _ hqo]
        rw [this]
        exact H.one_mem
    have := Q.mul_mem (Q.mul_mem hqQ (hAQ hc)) (Q.inv_mem hqQ)
    have e : q * (q⁻¹ * ⟨n, 1⟩ * q) * q⁻¹ = (⟨n, 1⟩ : ((G ⧸ H) → G) ⋊[phi H] G) := by group
    rwa [e] at this
  have hN : ∀ u : (G ⧸ H) → G, (⟨u, 1⟩ : ((G ⧸ H) → G) ⋊[phi H] G) ∈ Q := by
    intro u
    classical
    have h1 := hsupp (Function.update 1 (oo H) (u (oo H))) (fun i hi => by simp [hi])
    have h2 : (⟨Function.update u (oo H) 1, 1⟩ : ((G ⧸ H) → G) ⋊[phi H] G) ∈ Q :=
      hAQ ((mem_AA H).mpr ⟨H.one_mem, by simp [H.one_mem]⟩)
    have e : (⟨Function.update 1 (oo H) (u (oo H)), 1⟩ : ((G ⧸ H) → G) ⋊[phi H] G) *
        ⟨Function.update u (oo H) 1, 1⟩ = ⟨u, 1⟩ := by
      apply SemidirectProduct.ext
      · funext i
        by_cases hi : i = oo H
        · subst hi; simp [SemidirectProduct.mul_left]
        · simp [SemidirectProduct.mul_left, hi]
      · simp
    rw [← e]
    exact Q.mul_mem h1 h2
  have hS : Q.map SemidirectProduct.rightHom = ⊤ :=
    top_of hH _ (fun h hh => ⟨⟨1, h⟩, hAQ ((mem_AA H).mpr ⟨hh, H.one_mem⟩), rfl⟩)
      (g := q.right) ⟨q, hqQ, rfl⟩ hq
  refine eq_top_iff.mpr fun b _ => ?_
  have hb : b.right ∈ Q.map SemidirectProduct.rightHom := hS ▸ Subgroup.mem_top _
  obtain ⟨q', hq'Q, hq'⟩ := hb
  have hq'r : q'.right = b.right := hq'
  have e : b * q'⁻¹ = (⟨(b * q'⁻¹).left, 1⟩ : ((G ⧸ H) → G) ⋊[phi H] G) := by
    apply SemidirectProduct.ext
    · rfl
    · simp [hq'r]
  have h3 := hN (b * q'⁻¹).left
  rw [← e] at h3
  have := Q.mul_mem h3 hq'Q
  rwa [inv_mul_cancel_right] at this

theorem step_top {G : Type u} [Group G] (H : Subgroup G) :
    (PP H).map (SemidirectProduct.rightHom : ((G ⧸ H) → G) ⋊[phi H] G →* G) = H :=
  Subgroup.map_comap_eq_self_of_surjective SemidirectProduct.rightHom_surjective _

theorem ker_right_le {G : Type u} [Group G] (H : Subgroup G) :
    (SemidirectProduct.rightHom : ((G ⧸ H) → G) ⋊[phi H] G →* G).ker ≤ PP H := by
  intro x hx
  have h1 : x.right = 1 := hx
  rw [mem_PP, h1]
  exact H.one_mem

theorem ker_ee_le {G : Type u} [Group G] (H : Subgroup G) :
    (ee H).ker ≤ (AA H).comap (PP H).subtype := by
  intro p hp
  have h1 : ee H p = 1 := hp
  exact ⟨p, by show ee H p ∈ H; rw [h1]; exact H.one_mem, rfl⟩

theorem step_bot {G : Type u} [Group G] (H : Subgroup G) :
    ((AA H).comap (PP H).subtype).map (ee H) = H := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ((mem_AA H).mp hp).2
  · intro hx
    exact ⟨⟨⟨fun _ => x, 1⟩, H.one_mem⟩, (mem_AA H).mpr ⟨H.one_mem, hx⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_157586.main := by
  intro I hI
  have hfin : Finite I.ambient := I.finite_ambient
  have hfinW : Finite (((I.ambient ⧸ I.lower) → I.ambient) ⋊[phi I.lower] I.ambient) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have step2 : OMA.S_mo_157586.quotientStep
      (⟨GrpCat.of (((I.ambient ⧸ I.lower) → I.ambient) ⋊[phi I.lower] I.ambient), hfinW,
        PP I.lower⟩ : OMA.S_mo_157586.Inclusion) I :=
    ⟨SemidirectProduct.rightHom, SemidirectProduct.rightHom_surjective, ker_right_le I.lower,
      step_top I.lower⟩
  have step1 : OMA.S_mo_157586.quotientStep
      (OMA.S_mo_157586.restrictTo
        (⟨GrpCat.of (((I.ambient ⧸ I.lower) → I.ambient) ⋊[phi I.lower] I.ambient), hfinW,
          AA I.lower⟩ : OMA.S_mo_157586.Inclusion) (PP I.lower)) I :=
    ⟨ee I.lower, ee_surj I.lower, ker_ee_le I.lower, step_bot I.lower⟩
  refine ⟨⟨GrpCat.of (((I.ambient ⧸ I.lower) → I.ambient) ⋊[phi I.lower] I.ambient), hfinW,
    AA I.lower⟩, PP I.lower, AA_lt_PP hI, PP_lt_top hI, fun Q hAQ hQ => ?_, ?_, ?_⟩
  · by_cases hQP : Q ≤ PP I.lower
    · exact below hI Q hAQ hQP
    · exact absurd (above hI Q hAQ.le hQP) hQ.ne
  · exact Relation.EqvGen.trans _ I _ (Relation.EqvGen.rel _ _ step1)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ step2))
  · exact Relation.EqvGen.rel _ _ step2
