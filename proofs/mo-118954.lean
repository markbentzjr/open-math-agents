import OMAStatements.S_mo_118954

open OMA.S_mo_118954 Polynomial Matrix UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_mo_118954.main := by
  classical
  intro n k A B D
  let p := determinantPoly A B D
  have evalDet (z : ℂ) : p.eval z = (A + z • B + z^2 • D).det := by
    unfold p determinantPoly
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply, smul_eq_mul]
    ring
  have spec (z : ℂ) :
      (∃ x : Fin n → ℂ, x ≠ 0 ∧ (A + z • B + z^2 • D) *ᵥ x = 0) ↔ p.IsRoot z := by
    rw [Matrix.exists_mulVec_eq_zero_iff, IsRoot.def, evalDet]
  change _ ↔ p ≠ 0 ∧ (radical p).natDegree = k
  by_cases hp : p = 0
  · simp only [hp, ne_self_iff_false, false_and, iff_false]
    rintro ⟨s, _, hs⟩
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset s
    exact hz ((hs z).mpr ((spec z).mpr (by simp [hp, IsRoot.def])))
  let roots := (radical p).roots.toFinset
  have mem (z : ℂ) : z ∈ roots ↔ p.IsRoot z := by
    change z ∈ (radical p).roots.toFinset ↔ _
    rw [Multiset.mem_toFinset, mem_roots radical_ne_zero, ← dvd_iff_isRoot, ← dvd_iff_isRoot]
    exact dvd_radical_iff_of_irreducible (irreducible_X_sub_C z) hp
  have size : roots.card = (radical p).natDegree :=
    (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots
      (PerfectField.separable_iff_squarefree.mpr squarefree_radical))).trans
        (IsAlgClosed.splits (radical p)).natDegree_eq_card_roots.symm
  constructor
  · rintro ⟨s, hs, hall⟩
    have heq : s = roots := Finset.ext fun z => (hall z).trans ((spec z).trans (mem z).symm)
    exact ⟨hp, size.symm.trans (heq ▸ hs)⟩
  · rintro ⟨_, hk⟩
    exact ⟨roots, size.trans hk, fun z => (mem z).trans (spec z).symm⟩
