import OMAStatements.S_mo_380963
import Mathlib

namespace OMA.P380963

open OMA.S_mo_380963

theorem main : ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L] (pb : PowerBasis F L),
    3 ≤ pb.dim → ∀ x : L, ∃ y z : L, z ≠ 0 ∧
      (∀ i : Fin pb.dim, i.val = pb.dim - 1 → pb.basis.repr y i = 0) ∧
      (∀ i : Fin pb.dim, i.val = pb.dim - 1 → pb.basis.repr z i = 0) ∧ x * z = y := by
  intro F L _ _ _ _ pb hd x
  haveI : FiniteDimensional F L := Module.Finite.of_basis pb.basis
  let i0 : Fin pb.dim := ⟨pb.dim - 1, by omega⟩
  let ℓ : L →ₗ[F] F := pb.basis.coord i0
  have hℓ : ∀ i : Fin pb.dim, i.val = pb.dim - 1 → ∀ w : L, ℓ w = pb.basis.repr w i := by
    intro i hi w
    have : i = i0 := Fin.ext hi
    subst this
    rfl
  have hrank := LinearMap.finrank_range_add_finrank_ker ℓ
  have hle : Module.finrank F (LinearMap.range ℓ) ≤ 1 := by
    have := (LinearMap.range ℓ).finrank_le
    simpa using this
  have hL : Module.finrank F L = pb.dim := pb.finrank
  let g : (LinearMap.ker ℓ) →ₗ[F] F := (ℓ.comp (LinearMap.mulLeft F x)).domRestrict (LinearMap.ker ℓ)
  have hlt : Module.finrank F F < Module.finrank F (LinearMap.ker ℓ) := by
    rw [Module.finrank_self]; omega
  have hne := LinearMap.ker_ne_bot_of_finrank_lt (f := g) hlt
  obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).mp hne
  have hs' : (s : L) ≠ 0 := fun h => hs0 (Subtype.ext h)
  have hsg : ℓ (x * (s : L)) = 0 := by simpa [g] using hs
  have hsl : ℓ (s : L) = 0 := s.2
  refine ⟨x * (s : L), (s : L), hs', ?_, ?_, rfl⟩
  · intro i hi; rw [← hℓ i hi]; exact hsg
  · intro i hi; rw [← hℓ i hi]; exact hsl

end OMA.P380963

theorem OMA.solution : type_of% @OMA.S_mo_380963.main := OMA.P380963.main
