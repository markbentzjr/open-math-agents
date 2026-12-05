import FormalConjectures.Arxiv.«2604.08040».Conjecture5_5

/-! Count cyclic subgroups of A₅ through their underlying sets, which equal the finite sets of
powers `g ^ 0, …, g ^ 4`; the kernel counts those sets. The original finite certificate (cyclic
subgroups as sets of powers) is credited to @ldy985. -/

abbrev OMA.A := alternatingGroup (Fin 5)

def OMA.P (g : A) : Finset A := (Finset.range 5).image (g ^ ·)

def OMA.C : (∀ g : A, ∃ n < 5, g ^ (n + 1) = 1) ∧ (Finset.univ.image P).card = 32 := by
  decide +kernel

theorem OMA.solution : type_of% @Arxiv.«2604.08040».cyc_alternatingGroup_five := by
  have hz (g : A) : (Subgroup.zpowers g : Set A) = P g := by
    obtain ⟨n, _, e⟩ := C.1 g
    have := orderOf_le_of_pow_eq_one n.succ_pos e
    ext
    simp [P, mem_zpowers_iff_mem_range_orderOf]
    exact ⟨fun ⟨k, _, e⟩ => ⟨k, by omega, e⟩, fun ⟨k, _, e⟩ => ⟨_, Nat.mod_lt _ (orderOf_pos g), by rwa [pow_mod_orderOf]⟩⟩
  change Set.ncard {H : Subgroup A | _} = _
  rw [← Set.ncard_image_of_injective _ SetLike.coe_injective, ← C.2, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ Finset.coe_injective]
  congr 1
  ext
  simp [Subgroup.isCyclic_iff_exists_zpowers_eq_top, ← hz]
