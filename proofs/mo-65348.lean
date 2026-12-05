import OMAStatements.S_mo_65348
import Mathlib

namespace MO65348

abbrev E := Module.End ℚ (ℕ → ℚ)
abbrev A := ℚ × E

def T : E where
  toFun g k := if k = 0 then 0 else g (k - 1)
  map_add' g h := by ext k; by_cases hk : k = 0 <;> simp [hk]
  map_smul' c g := by ext k; by_cases hk : k = 0 <;> simp [hk]

def S : E := LinearMap.funLeft ℚ ℚ (fun k : ℕ => k + 1)

lemma ST : S * T = 1 := by
  ext g k
  simp [S, T, LinearMap.funLeft]

lemma TS_ne : T * S ≠ 1 := by
  intro h
  have := congrArg (fun F : E => F (fun _ => (1 : ℚ)) 0) h
  simp [T, S, LinearMap.funLeft] at this

instance : InvariantBasisNumber A := by
  rw [invariantBasisNumber_iff_matrix]
  intro n m f g hfg hgf
  have h1 : f.map (RingHom.fst ℚ E) * g.map (RingHom.fst ℚ E) = 1 := by
    rw [← Matrix.map_mul, hfg, Matrix.map_one] <;> simp
  have h2 : g.map (RingHom.fst ℚ E) * f.map (RingHom.fst ℚ E) = 1 := by
    rw [← Matrix.map_mul, hgf, Matrix.map_one] <;> simp
  simpa using Matrix.square_of_invertible _ _ h1 h2

def x : A := (1, T)
def y : A := (1, S)

lemma yx : y * x = 1 := by simp [x, y, ST]
lemma xy : x * y ≠ 1 := by
  intro h; apply TS_ne; simpa [x, y] using congrArg Prod.snd h

def F : (Fin 1 → A) →ₗ[A] (Fin 1 → A) where
  toFun v i := v i * x
  map_add' v w := by ext i <;> simp [add_mul]
  map_smul' c v := by ext i <;> simp [mul_assoc]

theorem disproof : ¬ (type_of% @OMA.S_mo_65348.main) := by
  intro h
  have hs : Function.Surjective F := fun w => ⟨fun i => w i * y, by
    funext i; show w i * y * x = w i; rw [mul_assoc, yx, mul_one]⟩
  have hb := (h A 1 F hs).1
  have h0 : F (fun _ => 1 - x * y) = F 0 := by
    funext i
    show (1 - x * y) * x = 0 * x
    rw [sub_mul, one_mul, mul_assoc, yx, mul_one, sub_self, zero_mul]
  have := congrFun (hb h0) 0
  simp only [Pi.zero_apply] at this
  exact xy (sub_eq_zero.mp this).symm

end MO65348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65348.main) := MO65348.disproof
