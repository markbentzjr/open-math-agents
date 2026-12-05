import OMAStatements.S_mo_480354
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_480354.main := by
  refine ⟨fun J _ _ F hO i U hU => (TopCat.colimit_isOpen_iff F _).2 fun j => ?_, ?_⟩
  · have hEq (y : F.obj i) (x : F.obj j) : colimit.ι F i y = colimit.ι F j x ↔
        ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), F.map f y = F.map g x :=
      Types.FilteredColimit.isColimit_eq_iff (F ⋙ forget TopCat) (isColimitOfPreserves (forget TopCat) (colimit.isColimit F))
    have hP : colimit.ι F j ⁻¹' (colimit.ι F i '' U) = ⋃ (k : J) (f : i ⟶ k) (g : j ⟶ k), F.map g ⁻¹' (F.map f '' U) := by
      ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, hEq]; tauto
    rw [hP]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun f => isOpen_iUnion fun g => (hO f _ hU).preimage (F.map g).hom.continuous
  · let G : ℕ ⥤ TopCat.{0} :=
      { obj := fun _ => TopCat.of ℕ∞
        map := fun {i j} _ => TopCat.ofHom ⟨fun x => x - (j - i : ℕ),
          continuous_id.enatSub continuous_const fun _ => .inr (ENat.natCast_ne_top _)⟩
        map_id := fun i => by ext x; change x - ((i - i : ℕ) : ℕ∞) = x; simp
        map_comp := fun {i j k} f g => by
          ext x; change x - ((k - i : ℕ) : ℕ∞) = x - ((j - i : ℕ) : ℕ∞) - ((k - j : ℕ) : ℕ∞)
          have := leOfHom f; have := leOfHom g
          rw [tsub_tsub, ← Nat.cast_add, show j - i + (k - j) = k - i by omega] }
    refine ⟨G, fun _ => inferInstance, fun _ => inferInstance,
      fun _ _ f _ hs => (hs.isCompact.image (G.map f).hom.continuous).isClosed, fun hC => ?_⟩
    have hEq (x y : ℕ∞) : colimit.ι G 0 x = colimit.ι G 0 y ↔
        ∃ (k : ℕ) (f g : (0 : ℕ) ⟶ k), G.map f x = G.map g y :=
      Types.FilteredColimit.isColimit_eq_iff (G ⋙ forget TopCat) (isColimitOfPreserves (forget TopCat) (colimit.isColimit G))
    have hF (n : ℕ) : colimit.ι G 0 (n : ℕ∞) = colimit.ι G 0 0 :=
      (hEq _ _).2 ⟨n, homOfLE (Nat.zero_le _), homOfLE (Nat.zero_le _), by change (n : ℕ∞) - (n - 0 : ℕ) = 0 - (n - 0 : ℕ); simp⟩
    obtain ⟨x, rfl : x = 0, hxt⟩ := ((hC _ isClosed_singleton).preimage (colimit.ι G 0).hom.continuous).mem_of_tendsto
      ENat.tendsto_natCast_nhds_top (.of_forall fun n => ⟨0, rfl, (hF n).symm⟩)
    obtain ⟨k, _, _, he⟩ := (hEq 0 ⊤).1 hxt
    change (0 : ℕ∞) - (k - 0 : ℕ) = ⊤ - (k - 0 : ℕ) at he
    simp [ENat.top_sub_natCast] at he
