import OMAStatements.S_mo_405424

-- Three distinct automorphisms of `ℤ × ℤ/2ℤ`: the identity, negation, and the
-- shear `(x, y) ↦ (x, y + x mod 2)`.

namespace OMA.P_mo_405424

/-- The shear `(x, y) ↦ (x, y + x mod 2)`, which is its own inverse. -/
def shear : AddAut (ℤ × ZMod 2) where
  toFun w := (w.1, w.2 + (w.1 : ZMod 2))
  invFun w := (w.1, w.2 + (w.1 : ZMod 2))
  left_inv w := by
    ext
    · rfl
    · simp only
      rw [add_assoc, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  right_inv w := by
    ext
    · rfl
    · simp only
      rw [add_assoc, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  map_add' a b := by
    ext
    · rfl
    · simp only [Prod.snd_add, Prod.fst_add, Int.cast_add]
      ring

/-- Negation as an additive automorphism. -/
def negA : AddAut (ℤ × ZMod 2) := AddEquiv.neg _

lemma shear_ne_one : shear ≠ AddEquiv.refl _ := by
  intro h
  have := congrArg (fun e : AddAut (ℤ × ZMod 2) => (e (1, 0)).2) h
  simp [shear] at this

lemma negA_ne_one : negA ≠ AddEquiv.refl _ := by
  intro h
  have := congrArg (fun e : AddAut (ℤ × ZMod 2) => (e (1, 0)).1) h
  simp [negA] at this

lemma negA_ne_shear : negA ≠ shear := by
  intro h
  have := congrArg (fun e : AddAut (ℤ × ZMod 2) => (e (1, 0)).1) h
  simp [negA, shear] at this

end OMA.P_mo_405424

open OMA.P_mo_405424 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405424.main) := by
  intro h
  have : Finite (AddAut (ℤ × ZMod 2)) := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  let f : Fin 3 → AddAut (ℤ × ZMod 2) := ![AddEquiv.refl _, negA, shear]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, negA_ne_one, shear_ne_one, negA_ne_shear, negA_ne_one.symm,
        shear_ne_one.symm, negA_ne_shear.symm]
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, h] at this
  omega
