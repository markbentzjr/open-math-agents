import OMAStatements.S_mo_328181
import Mathlib

open Set Topology OMA.S_mo_328181

private lemma torus_open_eq_univ {α : ℝ} (ha : Irrational α)
    {U : Set (Torus α)} (hU : IsOpen U) (hne : U.Nonempty) : U = univ := by
  let q := QuotientAddGroup.mk' (periods α)
  have hq : IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk _
  have hd : Dense (periods α : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using ha)
  obtain ⟨a, haU⟩ := hne
  obtain ⟨t, rfl⟩ := hq.surjective a
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ := hq.surjective y
  let W := (fun z : ℝ => x - z) ⁻¹' (q ⁻¹' U)
  have hW : IsOpen W := (hq.continuous.isOpen_preimage _ hU).preimage (continuous_const.sub continuous_id)
  have hWne : W.Nonempty := ⟨x - t, by simpa [W] using haU⟩
  obtain ⟨z, hz, hWz⟩ := hd.exists_mem_open hW hWne
  have hzero : q z = 0 := (QuotientAddGroup.eq_zero_iff z).mpr hz
  change q (x - z) ∈ U at hWz
  rwa [map_sub, hzero, sub_zero] at hWz

private lemma torus_nontrivial (α : ℝ) : Nontrivial (Torus α) := by
  let f : ℤ × ℤ →+ ℝ :=
    { toFun := fun p => (p.1 : ℝ) + (p.2 : ℝ) * α
      map_zero' := by simp
      map_add' := fun x y => by
        change ((x.1 + y.1 : ℤ) : ℝ) + ((x.2 + y.2 : ℤ) : ℝ) * α =
          ((x.1 : ℝ) + (x.2 : ℝ) * α) + ((y.1 : ℝ) + (y.2 : ℝ) * α)
        push_cast
        ring }
  have hsub : periods α ≤ f.range := by
    rw [periods, AddSubgroup.closure_le]
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨(0, 1), by simp [f]⟩
    · exact ⟨(1, 0), by simp [f]⟩
  have hcount : (periods α : Set ℝ).Countable := (countable_range f).mono hsub
  have hex : ∃ t : ℝ, t ∉ periods α := by
    by_contra! h
    have he : (periods α : Set ℝ) = univ := eq_univ_of_forall h
    exact not_countable_univ (he ▸ hcount)
  obtain ⟨t, ht⟩ := hex
  exact ⟨⟨(t : Torus α), 0, fun h => ht ((QuotientAddGroup.eq_zero_iff t).mp h)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_328181.main := by
  intro α ha n X inst q hq hf U hU he V
  rintro ⟨e⟩
  have : T1Space X := ⟨fun x => hq.isClosed_preimage.mp (hf x).isClosed⟩
  have : T1Space U := e.isEmbedding.t1Space
  have hUall := torus_open_eq_univ ha hU he
  obtain ⟨x, y, hxy⟩ := (torus_nontrivial α).exists_pair_ne
  let x' : U := ⟨x, by simp [hUall]⟩
  let y' : U := ⟨y, by simp [hUall]⟩
  let W : Set (Torus α) := Subtype.val '' ({x'}ᶜ : Set U)
  have hW : IsOpen W :=
    hU.isOpenMap_subtype_val _ (isClosed_singleton : IsClosed ({x'} : Set U)).isOpen_compl
  have hyW : y ∈ W := ⟨y', fun h => hxy.symm (congrArg Subtype.val (mem_singleton_iff.mp h)), rfl⟩
  have hall := torus_open_eq_univ ha hW ⟨y, hyW⟩
  have hx : x ∈ W := by simp [hall]
  obtain ⟨z, hz, hzval⟩ := hx
  exact hz (mem_singleton_iff.mpr (Subtype.ext hzval))
