import OMAStatements.S_oeis_a364847
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Divisors
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
CRT reduces the count to prime powers. At each modulus p^m, split off
the maximal scalar depth i and use the usual 2-by-2 cyclic companion
form for the residual matrix. A determinant-one class has a scalar root
modulo p^i and a free companion invariant modulo p^(m-i). Summing over
depth recovers the asserted divisor sum.
-/

namespace ScalarStrata

def reduce (a b : ℕ) : ZMod (a*b) →+* ZMod b :=
  ZMod.castHom (dvd_mul_left b a) _

def reduceScalar (a b : ℕ) : ZMod (a*b) →+* ZMod a :=
  ZMod.castHom (dvd_mul_right a b) _

private def raw (a b : ℕ) (x : ZMod b) : ZMod (a*b) :=
  (a : ZMod (a*b)) * (x.val : ZMod (a*b))

private lemma raw_natCast (a b t : ℕ) :
    raw a b (t : ZMod b) = ((a*t : ℕ) : ZMod (a*b)) := by
  have he : t = t%b + b*(t/b) := (Nat.mod_add_div t b).symm
  have hz : (a : ZMod (a*b)) * (b : ZMod (a*b)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  unfold raw
  rw [ZMod.val_natCast, Nat.cast_mul]
  conv_rhs => rw [he]
  push_cast
  rw [mul_add, ← mul_assoc _ (b : ZMod (a*b)), hz, zero_mul, add_zero]

def scale (a b : ℕ) [NeZero b] : ZMod b →+ ZMod (a*b) where
  toFun := raw a b
  map_zero' := by simp [raw]
  map_add' x y := by
    obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
    obtain ⟨u,rfl⟩ := ZMod.natCast_zmod_surjective y
    rw [← Nat.cast_add, raw_natCast, raw_natCast, raw_natCast, mul_add, Nat.cast_add]

@[simp] lemma scale_natCast (a b t : ℕ) [NeZero b] :
    scale a b (t : ZMod b) = ((a*t : ℕ) : ZMod (a*b)) := raw_natCast ..

lemma scale_mul_left (a b : ℕ) [NeZero b] [NeZero (a*b)]
    (z : ZMod (a*b)) (x : ZMod b) :
    scale a b (reduce a b z * x) = z * scale a b x := by
  obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective z
  obtain ⟨u,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ← Nat.cast_mul, scale_natCast, scale_natCast, ← Nat.cast_mul]
  congr 1
  ring

lemma scale_val (a b : ℕ) [NeZero b] (ha : 0 < a) (x : ZMod b) :
    (scale a b x).val = a*x.val := by
  change (raw a b x).val = _
  unfold raw
  rw [← Nat.cast_mul]
  exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) ha)

lemma scale_injective (a b : ℕ) [NeZero b] (ha : 0 < a) :
    Function.Injective (scale a b) := by
  intro x y h
  apply ZMod.val_injective b
  have hv := congrArg ZMod.val h
  rw [scale_val _ _ ha, scale_val _ _ ha] at hv
  exact Nat.eq_of_mul_eq_mul_left ha hv

lemma reduceScalar_scale (a b : ℕ) [NeZero b] (x : ZMod b) :
    reduceScalar a b (scale a b x) = 0 := by
  obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [scale_natCast, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

lemma range_scale_iff (a b : ℕ) [NeZero b] [NeZero (a*b)] (z : ZMod (a*b)) :
    (∃ x, scale a b x = z) ↔ reduceScalar a b z = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact reduceScalar_scale _ _ _
  · intro hz
    have hd : a ∣ z.val := by
      rw [← ZMod.natCast_zmod_val z, map_natCast] at hz
      exact (ZMod.natCast_eq_zero_iff _ _).mp hz
    obtain ⟨t,ht⟩ := hd
    exact ⟨(t : ZMod b), by rw [scale_natCast, ← ht, ZMod.natCast_zmod_val]⟩


open Matrix

abbrev M (n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod n)

def redMat (a b : ℕ) (A : M (a*b)) : M b := A.map (reduce a b)
def redScalMat (a b : ℕ) (A : M (a*b)) : M a := A.map (reduceScalar a b)
def scaledMat (a b : ℕ) [NeZero b] (B : M b) : M (a*b) := B.map (scale a b)

lemma scaledMat_injective (a b : ℕ) [NeZero b] (ha : 0 < a) :
    Function.Injective (scaledMat a b) := by
  intro X Y h
  ext i j
  apply scale_injective a b ha
  exact congrArg (fun W : M (a*b) => W i j) h

lemma scaledMat_mul_left (a b : ℕ) [NeZero b] [NeZero (a*b)]
    (A : M (a*b)) (B : M b) :
    scaledMat a b (redMat a b A * B) = A * scaledMat a b B := by
  ext i j
  change scale a b ((redMat a b A * B) i j) = _
  simp only [Matrix.mul_apply, map_sum, redMat, scaledMat, Matrix.map_apply, scale_mul_left]

lemma scaledMat_mul_right (a b : ℕ) [NeZero b] [NeZero (a*b)]
    (A : M (a*b)) (B : M b) :
    scaledMat a b (B * redMat a b A) = scaledMat a b B * A := by
  ext i j
  change scale a b ((B * redMat a b A) i j) = _
  simp only [Matrix.mul_apply, map_sum, redMat, scaledMat, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (B i k), scale_mul_left, mul_comm (A k j)]

lemma redMat_mul (a b : ℕ) (A C : M (a*b)) :
    redMat a b (A*C) = redMat a b A * redMat a b C :=
  Matrix.map_mul (f := reduce a b)

lemma range_scaledMat_iff (a b : ℕ) [NeZero b] [NeZero (a*b)] (A : M (a*b)) :
    (∃ B, scaledMat a b B = A) ↔ redScalMat a b A = 0 := by
  constructor
  · rintro ⟨B,rfl⟩
    ext i j
    exact reduceScalar_scale _ _ _
  · intro h
    have hv (i j : Fin 2) : ∃ x, scale a b x = A i j :=
      (range_scale_iff a b _).mpr (congrArg (fun W : M a => W i j) h)
    choose f hf using hv
    exact ⟨Matrix.of f, Matrix.ext hf⟩

def centered (a b : ℕ) (r : ZMod a) : M (a*b) :=
  Matrix.scalar _ (r.val : ZMod (a*b))

lemma redScalMat_centered (a b : ℕ) [NeZero a] (r : ZMod a) :
    redScalMat a b (centered a b r) = Matrix.scalar _ r := by
  ext i j
  simp only [redScalMat, centered, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split
  · rw [map_natCast, ZMod.natCast_zmod_val]
  · exact map_zero _

lemma decomp_iff (a b : ℕ) [NeZero a] [NeZero b] [NeZero (a*b)]
    (A : M (a*b)) (r : ZMod a) :
    (∃ B, A = centered a b r + scaledMat a b B) ↔ redScalMat a b A = Matrix.scalar _ r := by
  have h (A C : M (a*b)) : redScalMat a b (A-C) = redScalMat a b A - redScalMat a b C := by
    ext i j
    exact map_sub (reduceScalar a b) (A i j) (C i j)
  rw [← redScalMat_centered a b r, ← sub_eq_zero, ← h,
    ← range_scaledMat_iff]
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B, by abel⟩
  · rintro ⟨B,hB⟩
    exact ⟨B, by rw [hB]; abel⟩

lemma det_centered_scaled (a b : ℕ) [NeZero b] [NeZero (a*b)]
    (r : ZMod a) (B : M b) :
    (centered a b r + scaledMat a b B).det =
      (r.val : ZMod (a*b))^2 + scale a b
        ((r.val : ZMod b) * (B 0 0 + B 1 1) + (a : ZMod b) * B.det) := by
  let r' : ZMod (a*b) := r.val
  have hr : reduce a b r' = (r.val : ZMod b) := map_natCast _ _
  have hh (x : ZMod b) : reduce a b (scale a b x) = (a : ZMod b) * x := by
    obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
    simp
  have hadd (x : ZMod b) : scale a b ((r.val : ZMod b) * x) = r' * scale a b x := by
    rw [← hr, scale_mul_left]
  have hmul (x y : ZMod b) : scale a b ((a : ZMod b) * (x*y)) =
      scale a b x * scale a b y := by
    rw [← mul_assoc, ← hh x, scale_mul_left]
  have h00 : centered a b r 0 0 = r' := by
    rw [centered, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have h11 : centered a b r 1 1 = r' := by
    rw [centered, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have h01 : centered a b r 0 1 = 0 := by
    rw [centered, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide)]
  have h10 : centered a b r 1 0 = 0 := by
    rw [centered, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide)]
  change _ = r'^2 + _
  simp only [Matrix.det_fin_two, Matrix.add_apply, h00, h11, h01, h10, zero_add,
    scaledMat, Matrix.map_apply, mul_add, mul_sub, map_add, map_sub, hadd, hmul]
  ring

end ScalarStrata

namespace ScalarStrata

open Matrix

def IsScalar {n : ℕ} (A : M n) : Prop :=
  ∃ r : ZMod n, A = Matrix.scalar _ r

lemma isScalar_iff_entries {n : ℕ} (A : M n) :
    IsScalar A ↔ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
  constructor
  · rintro ⟨r,rfl⟩
    simp [Matrix.scalar_apply]
  · rintro ⟨h01,h10,h00⟩
    refine ⟨A 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.scalar_apply, h01, h10, h00]

def lower (b p : ℕ) (h : p ∣ b) : ZMod b →+* ZMod p :=
  ZMod.castHom h _

def lowerStep (a b p : ℕ) (h : p ∣ b) : ZMod (a*b) →+* ZMod (a*p) :=
  ZMod.castHom (Nat.mul_dvd_mul_left a h) _

lemma lowerStep_scale (a b p : ℕ) [NeZero b] [NeZero p]
    (h : p ∣ b) (x : ZMod b) :
    lowerStep a b p h (scale a b x) = scale a p (lower b p h x) := by
  obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [scale_natCast, map_natCast, map_natCast, scale_natCast]

lemma isScalar_lowerStep_centered_scaled (a b p : ℕ) [NeZero b] [NeZero p]
    (ha : 0 < a) (h : p ∣ b) (r : ZMod a) (B : M b) :
    IsScalar ((centered a b r + scaledMat a b B).map (lowerStep a b p h)) ↔
      IsScalar (B.map (lower b p h)) := by
  rw [isScalar_iff_entries, isScalar_iff_entries]
  simp only [Matrix.map_apply, centered, scaledMat, Matrix.add_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, map_add, lowerStep_scale]
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [if_neg h01, if_neg h10, map_zero, zero_add, add_right_inj]
  let f := scale a p
  have hi : Function.Injective f := scale_injective _ _ ha
  change (f _ = 0 ∧ f _ = 0 ∧ f _ = f _) ↔ _
  simp only [← f.map_zero, hi.eq_iff]

def primeCast (p i m : ℕ) (hi : i ≤ m) : ZMod (p^m) →+* ZMod (p^i) :=
  ZMod.castHom (pow_dvd_pow p hi) _

def atLevel (p m i : ℕ) (hi : i ≤ m) (A : M (p^m)) : M (p^i) :=
  A.map (primeCast p i m hi)

lemma scalar_level_zero (p m : ℕ) (A : M (p^m)) :
    IsScalar (atLevel p m 0 (Nat.zero_le _) A) := by
  refine ⟨0, ?_⟩
  have : Subsingleton (ZMod (p^0)) := by simpa using (inferInstance : Subsingleton (ZMod 1))
  exact Subsingleton.elim _ _

lemma scalar_level_max (p m : ℕ) (A : M (p^m)) :
    ∃ (i : ℕ) (hi : i ≤ m), IsScalar (atLevel p m i hi A) ∧
      ∀ hj : i+1 ≤ m, ¬ IsScalar (atLevel p m (i+1) hj A) := by
  classical
  let L := (Finset.range (m+1)).filter fun i =>
    if hi : i ≤ m then IsScalar (atLevel p m i hi A) else False
  have hL : L.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), ?_⟩⟩
    rw [dif_pos (Nat.zero_le m)]
    exact scalar_level_zero p m A
  let i := L.max' hL
  have hm' : i ∈ L := Finset.max'_mem L hL
  have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm').1)
  refine ⟨i,hi,?_,?_⟩
  · have hh := (Finset.mem_filter.mp hm').2
    simpa only [dif_pos hi] using hh
  · intro hj h
    have hmem : i+1 ∈ L := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), by simpa [hj] using h⟩
    have := Finset.le_max' L _ hmem
    omega


def transport {n d : ℕ} (h : n = d) (A : M n) : M d :=
  A.map (ZMod.ringEquivCongr h)

lemma transport_scalar {n d : ℕ} (h : n = d) (A : M n) :
    IsScalar (transport h A) ↔ IsScalar A := by
  subst d
  have ht : transport rfl A = A := by ext i j; simp [transport]
  rw [ht]

lemma level_transport (p m i : ℕ) [NeZero (p^m)] (hi : i ≤ m) (A : M (p^m)) :
    redScalMat (p^i) (p^(m-i))
      (transport (by rw [← pow_add, Nat.add_sub_of_le hi]) A) = atLevel p m i hi A := by
  have hF (x : ZMod (p^m)) :
      reduceScalar (p^i) (p^(m-i))
        (ZMod.ringEquivCongr (by rw [← pow_add, Nat.add_sub_of_le hi]) x) =
      primeCast p i m hi x := by
    obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [map_natCast, map_natCast, map_natCast]
  ext j k
  exact hF _

lemma level_transport_next (p m i : ℕ) [NeZero (p^m)] (hi : i+1 ≤ m) (A : M (p^m))
    (hdiv : p ∣ p^(m-i)) :
    transport (pow_succ p i).symm
      ((transport (by rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ m)]) A).map
        (lowerStep (p^i) (p^(m-i)) p hdiv)) = atLevel p m (i+1) hi A := by
  ext j k
  obtain ⟨t,ht⟩ := ZMod.natCast_zmod_surjective (A j k)
  change ZMod.ringEquivCongr (pow_succ p i).symm
    (lowerStep (p^i) (p^(m-i)) p hdiv
      (ZMod.ringEquivCongr _ (A j k))) = primeCast p (i+1) m hi (A j k)
  rw [← ht, map_natCast, map_natCast, map_natCast, map_natCast]

end ScalarStrata

namespace ScalarStrata
open Matrix

lemma primeCast_comp (p m i j : ℕ) [NeZero (p^m)]
    (hi : i ≤ m) (hj : j ≤ i) :
    (primeCast p j i hj).comp (primeCast p i m hi) =
      primeCast p j m (hj.trans hi) := by
  ext x
  obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
  simp

lemma scalar_level_mono (p m i j : ℕ) [NeZero (p^m)]
    (hi : i ≤ m) (hj : j ≤ i) {A : M (p^m)} :
    IsScalar (atLevel p m i hi A) → IsScalar (atLevel p m j (hj.trans hi) A) := by
  rintro ⟨r,hr⟩
  refine ⟨primeCast p j i hj r, ?_⟩
  have h0 : (atLevel p m i hi A).map (primeCast p j i hj) =
      atLevel p m j (hj.trans hi) A := by
    ext x y
    exact congrArg (fun f : ZMod (p^m) →+* ZMod (p^j) => f (A x y))
      (primeCast_comp p m i j hi hj)
  rw [← h0, hr]
  ext x y
  by_cases h : x = y <;> simp [h, Matrix.scalar_apply]

def factorLevel (p m i : ℕ) (hi : i ≤ m) (A : M (p^m)) : M (p^i * p^(m-i)) :=
  transport (by rw [← pow_add, Nat.add_sub_of_le hi]) A

lemma scalar_center_unique {n : ℕ} {r s : ZMod n} :
    Matrix.scalar (Fin 2) r = Matrix.scalar (Fin 2) s → r = s := by
  intro h
  simpa using congrArg (fun A : M n => A 0 0) h

lemma factorLevel_isScalar (p m i : ℕ) [NeZero (p^m)] [NeZero (p^i)]
    [NeZero (p^(m-i))] [NeZero (p^i * p^(m-i))] (hi : i ≤ m)
    (A : M (p^m)) (r : ZMod (p^i)) :
    (∃ B, factorLevel p m i hi A = centered (p^i) (p^(m-i)) r +
      scaledMat (p^i) (p^(m-i)) B) ↔ atLevel p m i hi A = Matrix.scalar _ r := by
  rw [decomp_iff, factorLevel, level_transport]

lemma factorLevel_succ_isScalar (p m i : ℕ) [NeZero (p^m)] [NeZero p]
    [NeZero (p^(m-i))] (hp : 0 < p) (hi : i+1 ≤ m) (A : M (p^m))
    (r : ZMod (p^i)) (B : M (p^(m-i)))
    (he : factorLevel p m i (by omega) A = centered (p^i) (p^(m-i)) r +
      scaledMat (p^i) (p^(m-i)) B) :
    IsScalar (atLevel p m (i+1) hi A) ↔
      IsScalar (B.map (lower (p^(m-i)) p (dvd_pow_self p (by omega)))) := by
  let q := p^(m-i)
  have hd : p ∣ q := dvd_pow_self p (by omega)
  rw [← level_transport_next p m i hi A hd, transport_scalar]
  change IsScalar ((factorLevel p m i (by omega) A).map (lowerStep (p^i) q p hd)) ↔ _
  rw [he]
  exact isScalar_lowerStep_centered_scaled (p^i) q p (pow_pos hp _) hd r B

lemma scalar_depth_compare (p m i j : ℕ) [NeZero (p^m)] (hi : i ≤ m) (hj : j ≤ m)
    (A : M (p^m))
    (hAi : IsScalar (atLevel p m i hi A))
    (hAj : IsScalar (atLevel p m j hj A))
    (hNi : ∀ hi' : i+1 ≤ m, ¬ IsScalar (atLevel p m (i+1) hi' A))
    (hNj : ∀ hj' : j+1 ≤ m, ¬ IsScalar (atLevel p m (j+1) hj' A)) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hNi (by omega) (scalar_level_mono p m j (i+1) hj h hAj)).elim
  · exact h
  · exact (hNj (by omega) (scalar_level_mono p m i (j+1) hi h hAi)).elim


@[simp] lemma atLevel_self (p m : ℕ) (A : M (p^m)) :
    atLevel p m m (le_refl m) A = A := by
  unfold atLevel primeCast
  rw [ZMod.castHom_self]
  ext i j
  rfl

@[simp] lemma transport_transport {n d e : ℕ} (hnd : n = d) (hde : d = e) (A : M n) :
    transport hde (transport hnd A) = transport (hnd.trans hde) A := by
  ext i j
  exact ZMod.ringEquivCongr_ringEquivCongr_apply _ _ _

@[simp] lemma transport_self {n : ℕ} (A : M n) : transport rfl A = A := by
  ext i j
  change ZMod.ringEquivCongr rfl (A i j) = _
  simp

@[simp] lemma transport_det {n d : ℕ} (h : n = d) (A : M n) :
    (transport h A).det = (ZMod.ringEquivCongr h) A.det := by
  simp only [Matrix.det_fin_two, transport, Matrix.map_apply, map_sub, map_mul]

lemma transport_injective {n d : ℕ} (h : n = d) : Function.Injective (transport h) := by
  subst d
  intro A C he
  simpa using he

@[simp] lemma factorLevel_det_one {p m i : ℕ} (hi : i ≤ m) (A : M (p^m)) :
    (factorLevel p m i hi A).det = 1 ↔ A.det = 1 := by
  unfold factorLevel
  rw [transport_det]
  let e : ZMod (p^m) ≃+* ZMod (p^i * p^(m-i)) := ZMod.ringEquivCongr
    (by rw [← pow_add, Nat.add_sub_of_le hi])
  change e A.det = 1 ↔ A.det = 1
  simpa only [map_one] using (e.injective.eq_iff (a := A.det) (b := 1))


lemma exists_maximal_decomp (p m : ℕ) [NeZero p] (A : M (p^m)) :
    ∃ (i : ℕ) (hi : i ≤ m) (r : ZMod (p^i)) (B : M (p^(m-i))),
      factorLevel p m i hi A = centered (p^i) (p^(m-i)) r +
        scaledMat (p^i) (p^(m-i)) B ∧
      ∀ hj : i+1 ≤ m,
        ¬ IsScalar (B.map (lower (p^(m-i)) p (dvd_pow_self p (by omega)))) := by
  obtain ⟨i,hi,⟨r,hr⟩,hn⟩ := scalar_level_max p m A
  obtain ⟨B,hB⟩ := (factorLevel_isScalar p m i hi A r).mpr hr
  refine ⟨i,hi,r,B,hB,?_⟩
  intro hj h
  exact hn hj ((factorLevel_succ_isScalar p m i (Nat.pos_of_ne_zero (NeZero.ne p)) hj A r B hB).mpr h)

lemma normal_form_depth (p m i : ℕ) [NeZero p] (hi : i ≤ m) (A : M (p^m))
    (r : ZMod (p^i)) (B : M (p^(m-i)))
    (hA : factorLevel p m i hi A = centered (p^i) (p^(m-i)) r +
      scaledMat (p^i) (p^(m-i)) B)
    (hB : ∀ hj : i+1 ≤ m,
      ¬ IsScalar (B.map (lower (p^(m-i)) p (dvd_pow_self p (by omega))))) :
    IsScalar (atLevel p m i hi A) ∧
      ∀ hj : i+1 ≤ m, ¬ IsScalar (atLevel p m (i+1) hj A) := by
  refine ⟨⟨r, (factorLevel_isScalar p m i hi A r).mp ⟨B,hA⟩⟩, ?_⟩
  intro hj h
  exact hB hj ((factorLevel_succ_isScalar p m i (Nat.pos_of_ne_zero (NeZero.ne p)) hj A r B hA).mp h)

end ScalarStrata

namespace ScalarStrata
open Matrix

abbrev GMat (n : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod n)

def conjugate {n : ℕ} (A : M n) (P : GMat n) : M n :=
  (↑(P⁻¹) : M n) * A * (↑P : M n)

lemma conjugate_inverse {n : ℕ} (A : M n) (P : GMat n) :
    conjugate (conjugate A P) P⁻¹ = A := by
  simp only [conjugate, inv_inv]
  calc
    _ = ((↑P : M n) * (↑(P⁻¹) : M n)) * A *
        ((↑P : M n) * (↑(P⁻¹) : M n)) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one]

lemma conjugate_scalar {n : ℕ} (r : ZMod n) (P : GMat n) :
    conjugate (Matrix.scalar _ r) P = Matrix.scalar _ r := by
  unfold conjugate
  rw [Matrix.mul_assoc, Matrix.scalar_comm _ (fun _ => Commute.all _ _), ← Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

lemma conjugate_isScalar {n : ℕ} (A : M n) (P : GMat n) :
    IsScalar (conjugate A P) ↔ IsScalar A := by
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r, by rw [← conjugate_inverse A P, hr, conjugate_scalar]⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r, conjugate_scalar r P⟩

lemma conjugate_add {n : ℕ} (A C : M n) (P : GMat n) :
    conjugate (A+C) P = conjugate A P + conjugate C P := by
  simp only [conjugate, mul_add, add_mul]

lemma map_conjugate {n d : ℕ} (f : ZMod n →+* ZMod d) (A : M n) (P : GMat n) :
    (conjugate A P).map f = conjugate (A.map f) (GeneralLinearGroup.map f P) := by
  simp only [conjugate, Matrix.map_mul, ← map_inv (GeneralLinearGroup.map f) P]
  rfl

lemma scalar_depth_conjugate (p m i : ℕ) (h : i ≤ m) (A : M (p^m)) (P : GMat (p^m)) :
    IsScalar (atLevel p m i h (conjugate A P)) ↔ IsScalar (atLevel p m i h A) := by
  unfold atLevel
  rw [map_conjugate, conjugate_isScalar]



lemma transport_conjugate {n d : ℕ} (h : n = d) (A : M n) (P : GMat n) :
    transport h (conjugate A P) =
      conjugate (transport h A) (GeneralLinearGroup.map (ZMod.ringEquivCongr h).toRingHom P) :=
  by
    subst d
    simp [GeneralLinearGroup.map, transport]

lemma factorLevel_conjugate (p m i : ℕ) (hi : i ≤ m) (A : M (p^m)) (P : GMat (p^m)) :
    factorLevel p m i hi (conjugate A P) =
      conjugate (factorLevel p m i hi A)
        (GeneralLinearGroup.map
          (ZMod.ringEquivCongr (by rw [← pow_add, Nat.add_sub_of_le hi])).toRingHom P) :=
  transport_conjugate _ _ _

end ScalarStrata

namespace OMA.S_oeis_a364847

open Matrix

abbrev MatTwo (R : Type*) := Matrix (Fin 2) (Fin 2) R

def companionTwo {R : Type*} [CommRing R] (t d : R) : MatTwo R :=
  !![0, -d; 1, t]

def krylovTwo {R : Type*} [CommRing R] (A : MatTwo R) (x y : R) : MatTwo R :=
  !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y]

theorem krylovTwo_mul {R : Type*} [CommRing R] (A : MatTwo R) (x y : R) :
    A * krylovTwo A x y = krylovTwo A x y * companionTwo A.trace A.det := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [krylovTwo, companionTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

theorem det_krylov_10 {R : Type*} [CommRing R] (A : MatTwo R) :
    (krylovTwo A 1 0).det = A 1 0 := by
  simp [krylovTwo, Matrix.det_fin_two]

theorem det_krylov_01 {R : Type*} [CommRing R] (A : MatTwo R) :
    (krylovTwo A 0 1).det = -(A 0 1) := by
  simp [krylovTwo, Matrix.det_fin_two]

theorem det_krylov_11 {R : Type*} [CommRing R] (A : MatTwo R) :
    (krylovTwo A 1 1).det = A 1 0 + A 1 1 - (A 0 0 + A 0 1) := by
  simp [krylovTwo, Matrix.det_fin_two]

theorem companion_conj_of_unit {R : Type*} [CommRing R]
    (A : MatTwo R) (x y : R) (h : IsUnit (krylovTwo A x y).det) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) R,
      companionTwo A.trace A.det = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : MatTwo R) *
        A * (P : MatTwo R) := by
  refine ⟨GeneralLinearGroup.mk'' (krylovTwo A x y) h, ?_⟩
  change companionTwo A.trace A.det = (krylovTwo A x y)⁻¹ * A * krylovTwo A x y
  rw [Matrix.mul_assoc, krylovTwo_mul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ h, one_mul]

/-- A nonscalar reduction over a field makes one of the three elementary vectors cyclic. -/
theorem exists_cyclic_two_of_map {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (hunit : ∀ z : R, f z ≠ 0 → IsUnit z) (A : MatTwo R)
    (ha : ¬ ∃ a : K, A.map f = Matrix.scalar (Fin 2) a) :
    ∃ x y : R, IsUnit (krylovTwo A x y).det := by
  by_cases h10 : f (A 1 0) = 0
  · by_cases h01 : f (A 0 1) = 0
    · refine ⟨1,1,hunit _ ?_⟩
      simp only [det_krylov_11, map_sub, map_add, h10, h01, zero_add, add_zero,
        sub_ne_zero]
      intro he
      apply ha
      refine ⟨f (A 0 0), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.scalar_apply, h01, h10, he]
    · exact ⟨0,1,hunit _ (by simpa [det_krylov_01] using h01)⟩
  · exact ⟨1,0,hunit _ (by simpa [det_krylov_10] using h10)⟩

theorem companion_conj_of_map {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (hunit : ∀ z : R, f z ≠ 0 → IsUnit z) (A : MatTwo R)
    (ha : ¬ ∃ a : K, A.map f = Matrix.scalar (Fin 2) a) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) R,
      companionTwo A.trace A.det = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : MatTwo R) *
        A * (P : MatTwo R) := by
  obtain ⟨x,y,h⟩ := exists_cyclic_two_of_map f hunit A ha
  exact companion_conj_of_unit A x y h

def reducePrime {p k : ℕ} (hk : 0 < k) : ZMod (p^k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)

theorem isUnit_primePow_of_reduce_ne_zero {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (z : ZMod (p^k)) (hz : reducePrime hk z ≠ 0) : IsUnit z := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z] at hz ⊢
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
  rw [map_natCast] at hz
  exact fun h => hz ((ZMod.natCast_eq_zero_iff z.val p).mpr h)

theorem companion_conj_primePow {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (A : MatTwo (ZMod (p^k)))
    (ha : ¬ ∃ a : ZMod p, A.map (reducePrime hk) = Matrix.scalar (Fin 2) a) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p^k)),
      companionTwo A.trace A.det = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p^k))) :
        MatTwo (ZMod (p^k))) * A * (P : MatTwo (ZMod (p^k))) := by
  exact @companion_conj_of_map (ZMod (p^k)) (ZMod p) _ _ (reducePrime (p := p) hk)
    (isUnit_primePow_of_reduce_ne_zero hp hk) A ha

theorem trace_companionTwo {R : Type*} [CommRing R] (t d : R) :
    (companionTwo t d).trace = t := by simp [companionTwo, Matrix.trace_fin_two]

theorem det_companionTwo {R : Type*} [CommRing R] (t d : R) :
    (companionTwo t d).det = d := by simp [companionTwo, Matrix.det_fin_two]

theorem companionTwo_map_nonscalar {R K : Type*} [CommRing R] [CommRing K] [Nontrivial K]
    (f : R →+* K) (t d : R) :
    ¬ ∃ a : K, (companionTwo t d).map f = Matrix.scalar (Fin 2) a := by
  rintro ⟨a, ha⟩
  have h : (1 : K) = 0 := by
    simpa [companionTwo, Matrix.scalar_apply] using congrArg (fun A : MatTwo K => A 1 0) ha
  exact one_ne_zero h

end OMA.S_oeis_a364847

namespace ScalarStrata

open Matrix

theorem isUnit_of_reduce_unit_primePow {p i k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (x : ZMod (p^i*p^k)) (hx : IsUnit (reduce (p^i) (p^k) x)) : IsUnit x := by
  let : NeZero (p^i*p^k) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast] at hx
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk] at hx
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  have hcop : x.val.Coprime p := (hp.coprime_iff_not_dvd.mpr hx).symm
  exact (hcop.pow_right i).mul_right (hcop.pow_right k)

theorem gl_reduce_surjective_primePow {p i k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Function.Surjective (GeneralLinearGroup.map (n := Fin 2) (reduce (p^i) (p^k))) := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro P
  let A : Matrix (Fin 2) (Fin 2) (ZMod (p^i*p^k)) := fun r s => ((P r s).val : ℕ)
  have hA : A.map (reduce (p^i) (p^k)) = (P : Matrix (Fin 2) (Fin 2) (ZMod (p^k))) := by
    ext r s
    change reduce _ _ (((P r s).val : ℕ) : ZMod (p^i*p^k)) = P r s
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdet : IsUnit A.det := by
    apply isUnit_of_reduce_unit_primePow hp hk
    rw [RingHom.map_det]
    change IsUnit (A.map (reduce (p^i) (p^k))).det
    rw [hA]
    exact ((P : Matrix (Fin 2) (Fin 2) (ZMod (p^k))).isUnit_iff_isUnit_det.mp P.isUnit)
  refine ⟨GeneralLinearGroup.mk'' A hdet, Units.ext ?_⟩
  exact hA

end ScalarStrata

namespace A364847Orbit
open OMA.S_oeis_a364847

abbrev Mat (n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod n)
abbrev GroupMat (n : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod n)

def fixedConj {n : ℕ} (g : GroupMat n) (A : Mat n) : Mat n :=
  (↑(g⁻¹) : Mat n) * A * (↑g : Mat n)

@[simp] theorem fixedConj_one {n : ℕ} (A : Mat n) : fixedConj 1 A = A := by
  simp [fixedConj]

theorem fixedConj_mul {n : ℕ} (g h : GroupMat n) (A : Mat n) :
    fixedConj h (fixedConj g A) = fixedConj (g*h) A := by
  simp [fixedConj, mul_assoc]

theorem self_mem {n : ℕ} (A : Mat n) : A ∈ orbitOf n A := ⟨1, (fixedConj_one A).symm⟩

theorem orbit_eq_iff_conj {n : ℕ} (A B : Mat n) :
    orbitOf n A = orbitOf n B ↔ ∃ g : GroupMat n, B = fixedConj g A := by
  constructor
  · intro h
    have hmem : B ∈ orbitOf n A := by rw [h]; exact self_mem B
    exact hmem
  · rintro ⟨g,rfl⟩
    ext C
    constructor
    · rintro ⟨h,rfl⟩
      refine ⟨g⁻¹*h, ?_⟩
      change fixedConj h A = fixedConj (g⁻¹*h) (fixedConj g A)
      rw [fixedConj_mul, ←mul_assoc, mul_inv_cancel, one_mul]
    · rintro ⟨h,rfl⟩
      refine ⟨g*h, ?_⟩
      exact fixedConj_mul g h A

abbrev OrbitType (n : ℕ) :=
  {S : Set (Mat n) // ∃ A : Mat n, A.det = 1 ∧ S = orbitOf n A}

theorem card_from_reps {n : ℕ} {C : Type*} [Fintype C]
    (rep : C → Mat n)
    (hdet : ∀ c, (rep c).det = 1)
    (hexhaust : ∀ A : Mat n, A.det = 1 → ∃ c, ∃ g : GroupMat n, A = fixedConj g (rep c))
    (hdistinct : ∀ c d : C, (∃ g : GroupMat n, rep d = fixedConj g (rep c)) → c = d) :
    a n = Fintype.card C := by
  let f : C → OrbitType n := fun c => ⟨orbitOf n (rep c),⟨rep c,hdet c,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      exact hdistinct c d ((orbit_eq_iff_conj (rep c) (rep d)).mp (congrArg Subtype.val h))
    · intro y
      obtain ⟨A,hA,he⟩ := y.property
      obtain ⟨c,hc⟩ := hexhaust A hA
      refine ⟨c, Subtype.ext ?_⟩
      exact ((orbit_eq_iff_conj (rep c) A).mpr hc).trans he.symm
  change Nat.card (OrbitType n) = Fintype.card C
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans Nat.card_eq_fintype_card

end A364847Orbit

namespace A364847Orbit
open OMA.S_oeis_a364847
open scoped BigOperators

abbrev Root (n : ℕ) := {x : ZMod n // x^2 = 1}

/-- A scalar congruence level, a scalar root at that level, and one free
companion invariant at the residual modulus. -/
abbrev PrimeClassData (p m : ℕ) :=
  Σ i : Fin (m+1), Root (p^i.val) × ZMod (p^(m-i.val))

private theorem div_pow {p m j : ℕ} (hp : 0 < p) (hj : j ≤ m) :
    p^m / p^j = p^(m-j) := by
  apply Nat.div_eq_of_eq_mul_left (pow_pos hp j)
  rw [← pow_add, Nat.sub_add_cancel hj]

theorem class_data_count {p m : ℕ} (hp : p.Prime) :
    Nat.card (PrimeClassData p m) = ∑ d ∈ (p^m).divisors, d * s (p^m / d) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  classical
  rw [Nat.card_sigma]
  simp only [Nat.card_prod,Nat.card_zmod]
  change (∑ i : Fin (m+1), s (p^i.val) * p^(m-i.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => s (p^j) * p^(m-j)), Nat.divisors_prime_pow hp, Finset.sum_map]
  rw [← Finset.sum_range_reflect (fun j : ℕ => s (p^j) * p^(m-j)) (m+1)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  dsimp
  have hjm : j ≤ m := by omega
  rw [Nat.sub_sub_self hjm, div_pow hp.pos hjm, mul_comm]

theorem prime_count_via_reps {p m : ℕ} (hp : p.Prime)
    (rep : PrimeClassData p m → Mat (p^m))
    (hdet : ∀ c, (rep c).det = 1)
    (hexhaust : ∀ A : Mat (p^m), A.det = 1 →
      ∃ c, ∃ g : GroupMat (p^m), A = fixedConj g (rep c))
    (hdistinct : ∀ c d : PrimeClassData p m,
      (∃ g : GroupMat (p^m), rep d = fixedConj g (rep c)) → c = d) :
    a (p^m) = ∑ d ∈ (p^m).divisors, d * s (p^m / d) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  classical
  let _ : Fintype (PrimeClassData p m) := Fintype.ofFinite _
  have h := card_from_reps rep hdet hexhaust hdistinct
  rwa [← Nat.card_eq_fintype_card, class_data_count hp] at h

end A364847Orbit

namespace A364847Residual
open A364847Orbit ScalarStrata Matrix

variable {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a*b)]

def reduceUnit (g : GroupMat (a*b)) : GroupMat b :=
  Units.map (reduce a b).mapMatrix.toMonoidHom g

@[simp] theorem reduceUnit_val (g : GroupMat (a*b)) :
    (↑(reduceUnit g) : Mat b) = redMat a b (↑g : Mat (a*b)) := rfl

private theorem reduceUnit_inv_val (g : GroupMat (a*b)) :
    (↑((reduceUnit g)⁻¹) : Mat b) = redMat a b (↑(g⁻¹) : Mat (a*b)) := rfl

private theorem conj_scalar (g : GroupMat (a*b)) (r : ZMod a) :
    fixedConj g (centered a b r) = centered a b r := by
  have hc := (Matrix.scalar_commute (r.val : ZMod (a*b)) (fun _ => Commute.all _ _) (↑g : Mat (a*b))).eq
  change centered a b r * (↑g : Mat (a*b)) = (↑g : Mat (a*b)) * centered a b r at hc
  unfold fixedConj
  rw [mul_assoc,hc,←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]

theorem conj_centered_scaled (g : GroupMat (a*b)) (r : ZMod a) (B : Mat b) :
    fixedConj g (centered a b r + scaledMat a b B) =
      centered a b r + scaledMat a b (fixedConj (reduceUnit g) B) := by
  have hbase : fixedConj g (centered a b r + scaledMat a b B) =
      fixedConj g (centered a b r) + fixedConj g (scaledMat a b B) := by
    simp [fixedConj,mul_add,add_mul]
  rw [hbase,conj_scalar]
  congr 1
  unfold fixedConj
  rw [reduceUnit_val,reduceUnit_inv_val,scaledMat_mul_right,scaledMat_mul_left]

theorem conj_centered_scaled_invariants (g : GroupMat (a*b))
    (r r' : ZMod a) (A B : Mat b)
    (h : centered a b r' + scaledMat a b B =
      fixedConj g (centered a b r + scaledMat a b A)) :
    r' = r ∧ B = fixedConj (reduceUnit g) A := by
  rw [conj_centered_scaled] at h
  have h1 := (decomp_iff a b (centered a b r' + scaledMat a b B) r').mp ⟨B,rfl⟩
  have h2 := (decomp_iff a b (centered a b r' + scaledMat a b B) r).mp ⟨_,h⟩
  have hr : r' = r := by
    have hc : Matrix.scalar (Fin 2) r' = Matrix.scalar (Fin 2) r := h1.symm.trans h2
    simpa [Matrix.scalar_apply] using congrArg (fun C : Mat a => C 0 0) hc
  subst r'
  exact ⟨rfl,scaledMat_injective a b (Nat.pos_of_ne_zero (NeZero.ne a))
    (add_left_cancel h)⟩

theorem trace_fixedConj {n : ℕ} (g : GroupMat n) (X : Mat n) :
    (fixedConj g X).trace = X.trace := by
  unfold fixedConj
  rw [Matrix.trace_mul_comm, ←mul_assoc, ←Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem det_fixedConj {n : ℕ} (g : GroupMat n) (X : Mat n) :
    (fixedConj g X).det = X.det := by
  have hu : (↑(g⁻¹) : Mat n).det * (↑g : Mat n).det = 1 := by
    rw [←Matrix.det_mul, ←Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  simp only [fixedConj,Matrix.det_mul]
  rw [mul_right_comm, hu, one_mul]

theorem root_of_det_one (r : ZMod a) (B : Mat b)
    (h : (centered a b r + scaledMat a b B).det = 1) :
    r^2 = 1 := by
  have hh := congrArg (reduceScalar a b) h
  rw [det_centered_scaled, map_add,map_pow, map_natCast, ZMod.natCast_zmod_val,
    reduceScalar_scale,add_zero,map_one] at hh
  exact hh

private theorem exists_offset (r : ZMod a) (hr : r^2=1) :
    ∃ q : ZMod b, scale a b q = 1-(r.val : ZMod (a*b))^2 := by
  apply (range_scale_iff a b _).mpr
  rw [map_sub,map_one,map_pow,map_natCast,ZMod.natCast_zmod_val,hr,sub_self]

noncomputable def detOffset (r : ZMod a) (hr : r^2=1) : ZMod b :=
  Classical.choose (exists_offset r hr)

private theorem scale_detOffset (r : ZMod a) (hr : r^2=1) :
    scale a b (detOffset r hr) = 1-(r.val : ZMod (a*b))^2 :=
  Classical.choose_spec (exists_offset r hr)

theorem det_one_iff (r : ZMod a) (hr : r^2=1) (B : Mat b) :
    (centered a b r + scaledMat a b B).det = 1 ↔
      (r.val : ZMod b) * B.trace + (a : ZMod b) * B.det = detOffset r hr := by
  have ht : B.trace = B 0 0 + B 1 1 := by simp [Matrix.trace,Fin.sum_univ_two]
  rw [det_centered_scaled,←ht,add_comm,←eq_sub_iff_add_eq,←scale_detOffset (a:=a) (b:=b) r hr]
  exact (scale_injective a b (Nat.pos_of_ne_zero (NeZero.ne a))).eq_iff

noncomputable def solveTrace (r : ZMod a) (hr : r^2=1)
    (g : (ZMod b)ˣ) (d : ZMod b) : ZMod b :=
  (↑(g⁻¹) : ZMod b) * (detOffset r hr - (a : ZMod b) * d)

theorem solveTrace_iff (r : ZMod a) (hr : r^2=1)
    (g : (ZMod b)ˣ) (hg : (↑g : ZMod b) = (r.val : ZMod b)) (t d : ZMod b) :
    (r.val : ZMod b)*t+(a : ZMod b)*d = detOffset r hr ↔
      t = solveTrace r hr g d := by
  rw [← hg, ←eq_sub_iff_add_eq]
  constructor
  · intro h
    unfold solveTrace
    rw [← h, ←mul_assoc, ←Units.val_mul, inv_mul_cancel, Units.val_one,one_mul]
  · rintro rfl
    unfold solveTrace
    rw [←mul_assoc, ←Units.val_mul, mul_inv_cancel, Units.val_one,one_mul]

end A364847Residual

namespace A364847Canonical
open OMA.S_oeis_a364847 A364847Orbit A364847Residual ScalarStrata Matrix

variable {p i k : ℕ} [NeZero p]

theorem root_cast_isUnit (hp : p.Prime) (hi : 0 < i) (hk : 0 < k)
    (r : Root (p^i)) : IsUnit (r.val.val : ZMod (p^k)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hred : reducePrime (p:=p) hi r.val = (r.val.val : ZMod p) := by
    have hv := ZMod.natCast_zmod_val r.val
    calc
      _ = reducePrime hi (r.val.val : ZMod (p^i)) := congrArg (reducePrime hi) hv.symm
      _ = _ := map_natCast _ _
  have hq : (r.val.val : ZMod p)^2 = 1 := by
    simpa only [map_pow,map_one,hred] using congrArg (reducePrime (p:=p) hi) r.property
  apply isUnit_primePow_of_reduce_ne_zero hp hk
  rw [map_natCast]
  intro h
  rw [h] at hq
  have hh : (0 : ZMod p) = 1 := by simpa only [zero_pow two_ne_zero] using hq
  exact zero_ne_one hh

noncomputable def residual (hp : p.Prime)
    (r : Root (p^i)) (q : ZMod (p^k)) : Mat (p^k) :=
  if hk : 0 < k then
    if hi : 0 < i then
      companionTwo (solveTrace r.val r.property (root_cast_isUnit hp hi hk r).unit q) q
    else
      companionTwo q 1
  else 0

private theorem det_zero_iff (r : Root (p^0)) (B : Mat (p^k)) :
    (centered (p^0) (p^k) r.val + scaledMat (p^0) (p^k) B).det = 1 ↔ B.det = 1 := by
  have hr : r.val.val = 0 := by
    have ht := ZMod.val_lt r.val
    simpa only [pow_zero,Nat.lt_one_iff] using ht
  have he : (centered (p^0) (p^k) r.val + scaledMat (p^0) (p^k) B).det =
      scale (p^0) (p^k) B.det := by
    rw [det_centered_scaled,hr]
    norm_num
  have h1 : scale (p^0) (p^k) (1 : ZMod (p^k)) = 1 := by
    calc
      _ = ((p^0 * 1 : ℕ) : ZMod (p^0 * p^k)) := by simpa only [Nat.cast_one] using (scale_natCast (p^0) (p^k) 1)
      _ = 1 := by
        have hh : p^0 * 1 = (1:ℕ) := by simp
        simpa only [Nat.cast_one] using congrArg (fun x : ℕ => (x : ZMod (p^0 * p^k))) hh
  nth_rewrite 1 [he,←h1]
  exact (scale_injective (p^0) (p^k) (by simp)).eq_iff

theorem residual_det (hp : p.Prime)
    (r : Root (p^i)) (q : ZMod (p^k)) :
    (centered (p^i) (p^k) r.val + scaledMat (p^i) (p^k) (residual hp r q)).det = 1 := by
  by_cases hk : 0 < k
  · by_cases hi : 0 < i
    · let u := (root_cast_isUnit hp hi hk r).unit
      have hu : (↑u : ZMod (p^k)) = (r.val.val : ZMod (p^k)) :=
        (root_cast_isUnit hp hi hk r).unit_spec
      apply (det_one_iff r.val r.property _).mpr
      simp only [residual,dif_pos hk,dif_pos hi,trace_companionTwo,det_companionTwo]
      exact (solveTrace_iff r.val r.property u hu _ _).mpr rfl
    · have h0 : i = 0 := by omega
      subst i
      rw [residual,dif_pos hk,dif_neg hi]
      exact (det_zero_iff r _).mpr (det_companionTwo q 1)
  · have h0 : k = 0 := by omega
    subst k
    let _ : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    apply (det_one_iff r.val r.property _).mpr
    exact Subsingleton.elim _ _

theorem residual_regular (hp : p.Prime) (hk : 0 < k)
    (r : Root (p^i)) (q : ZMod (p^k)) :
    ¬ IsScalar ((residual hp r q).map (reducePrime hk)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hi : 0 < i
  · simp only [residual,dif_pos hk,dif_pos hi]
    exact companionTwo_map_nonscalar _ _ _
  · simp only [residual,dif_pos hk,dif_neg hi]
    exact companionTwo_map_nonscalar _ _ _

theorem residual_for_companion (hp : p.Prime) (hk : 0 < k)
    (r : Root (p^i)) (B : Mat (p^k))
    (hd : (centered (p^i) (p^k) r.val + scaledMat (p^i) (p^k) B).det = 1) :
    ∃ q, residual hp r q = companionTwo B.trace B.det := by
  by_cases hi : 0 < i
  · let u := (root_cast_isUnit hp hi hk r).unit
    have hu : (↑u : ZMod (p^k)) = (r.val.val : ZMod (p^k)) :=
      (root_cast_isUnit hp hi hk r).unit_spec
    have ht := (solveTrace_iff r.val r.property u hu B.trace B.det).mp
      ((det_one_iff r.val r.property B).mp hd)
    refine ⟨B.det,?_⟩
    simp only [residual,dif_pos hk,dif_pos hi]
    rw [ht]
  · have h0 : i = 0 := by omega
    subst i
    have hB := (det_zero_iff r B).mp hd
    refine ⟨B.trace,?_⟩
    simp only [residual,dif_pos hk,dif_neg hi,hB]

theorem residual_parameter_inj (hp : p.Prime)
    (r : Root (p^i)) (q q' : ZMod (p^k))
    (g : GroupMat (p^k)) (h : residual hp r q' = fixedConj g (residual hp r q)) : q' = q := by
  by_cases hk : 0 < k
  · by_cases hi : 0 < i
    · have eq := (congrArg Matrix.det h).trans (det_fixedConj g (residual hp r q))
      simpa only [residual,dif_pos hk,dif_pos hi,det_companionTwo] using eq
    · have eq := (congrArg Matrix.trace h).trans (trace_fixedConj g (residual hp r q))
      simpa only [residual,dif_pos hk,dif_neg hi,trace_companionTwo] using eq
  · have h0 : k = 0 := by omega
    subst k
    let _ : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _

end A364847Canonical

namespace ScalarStrata
open Matrix A364847Orbit

theorem powProductEq (p m i : ℕ) (hi : i ≤ m) : p^m = p^i * p^(m-i) := by
  rw [← pow_add, Nat.add_sub_of_le hi]

def assemble (p m i : ℕ) [NeZero p] (hi : i ≤ m) (r : ZMod (p^i))
    (B : M (p^(m-i))) : M (p^m) :=
  transport (powProductEq p m i hi).symm
    (centered (p^i) (p^(m-i)) r + scaledMat (p^i) (p^(m-i)) B)

@[simp] theorem factorLevel_assemble (p m i : ℕ) [NeZero p] (hi : i ≤ m)
    (r : ZMod (p^i)) (B : M (p^(m-i))) :
    factorLevel p m i hi (assemble p m i hi r B) =
      centered (p^i) (p^(m-i)) r + scaledMat (p^i) (p^(m-i)) B := by
  exact (transport_transport
    (powProductEq p m i hi).symm (powProductEq p m i hi) _).trans (transport_self _)

lemma assemble_depth (p m i : ℕ) [NeZero p] (hi : i ≤ m)
    (r : ZMod (p^i)) (B : M (p^(m-i)))
    (hB : ∀ hj : i+1 ≤ m, ¬ IsScalar (B.map (lower (p^(m-i)) p (dvd_pow_self p (by omega))))) :
    IsScalar (atLevel p m i hi (assemble p m i hi r B)) ∧
      ∀ hj : i+1 ≤ m, ¬ IsScalar (atLevel p m (i+1) hj (assemble p m i hi r B)) :=
  normal_form_depth p m i hi _ r B (factorLevel_assemble ..) hB

theorem depth_eq_of_conj (p m i j : ℕ) [NeZero p] (hi : i ≤ m) (hj : j ≤ m)
    (A B : M (p^m)) (P : GMat (p^m)) (he : B = conjugate A P)
    (hA : IsScalar (atLevel p m i hi A) ∧
      ∀ hi' : i+1 ≤ m, ¬ IsScalar (atLevel p m (i+1) hi' A))
    (hB : IsScalar (atLevel p m j hj B) ∧
      ∀ hj' : j+1 ≤ m, ¬ IsScalar (atLevel p m (j+1) hj' B)) :
    i = j := by
  subst B
  refine scalar_depth_compare p m i j hi hj A hA.1 ?_ hA.2 ?_
  · exact (scalar_depth_conjugate p m j hj A P).mp hB.1
  · intro h hscalar
    exact hB.2 h ((scalar_depth_conjugate p m (j+1) h A P).mpr hscalar)

lemma assemble_sameLevel_invariants (p m i : ℕ) [NeZero p] (hi : i ≤ m)
    (r s : ZMod (p^i)) (B C : M (p^(m-i))) (P : GMat (p^m))
    (h : assemble p m i hi s C = fixedConj P (assemble p m i hi r B)) :
    s = r ∧ ∃ Q : GMat (p^(m-i)), C = fixedConj Q B := by
  have hf := congrArg (factorLevel p m i hi) h
  change factorLevel p m i hi (assemble p m i hi s C) =
    factorLevel p m i hi (conjugate (assemble p m i hi r B) P) at hf
  rw [factorLevel_conjugate, factorLevel_assemble, factorLevel_assemble] at hf
  let P' : GMat (p^i * p^(m-i)) :=
    Matrix.GeneralLinearGroup.map (ZMod.ringEquivCongr (powProductEq p m i hi)).toRingHom P
  change centered (p^i) (p^(m-i)) s + scaledMat (p^i) (p^(m-i)) C =
    fixedConj P' (centered (p^i) (p^(m-i)) r + scaledMat (p^i) (p^(m-i)) B) at hf
  obtain ⟨hs,hC⟩ := A364847Residual.conj_centered_scaled_invariants P' r s B C hf
  exact ⟨hs,_,hC⟩

end ScalarStrata

namespace A364847DepthRep
open A364847Orbit ScalarStrata A364847Canonical OMA.S_oeis_a364847

noncomputable def canonicalRep {p m : ℕ} [NeZero p] (hp : p.Prime)
    (c : PrimeClassData p m) : Mat (p^m) :=
  assemble p m c.1.val (Nat.le_of_lt_succ c.1.isLt) c.2.1.val (residual hp c.2.1 c.2.2)

theorem canonicalRep_depth {p m : ℕ} [NeZero p] (hp : p.Prime) (c : PrimeClassData p m) :
    IsScalar (atLevel p m c.1.val (Nat.le_of_lt_succ c.1.isLt) (canonicalRep hp c)) ∧
      ∀ h : c.1.val+1 ≤ m, ¬ IsScalar (atLevel p m (c.1.val+1) h (canonicalRep hp c)) := by
  unfold canonicalRep
  refine assemble_depth p m _ _ _ _ ?_
  intro h
  exact residual_regular hp (by omega : 0 < m-c.1.val) c.2.1 c.2.2

theorem canonicalRep_inj {p m : ℕ} [NeZero p] (hp : p.Prime)
    (c d : PrimeClassData p m) (h : ∃ g : GroupMat (p^m), canonicalRep hp d = fixedConj g (canonicalRep hp c)) :
    c = d := by
  obtain ⟨g,hg⟩ := h
  have hi := depth_eq_of_conj p m c.1 d.1 _ _ _ _ g hg
    (canonicalRep_depth hp c) (canonicalRep_depth hp d)
  rcases c with ⟨i,r,q⟩
  rcases d with ⟨j,s,v⟩
  have hij : i = j := Fin.ext hi
  subst j
  have he := assemble_sameLevel_invariants p m i.val (Nat.le_of_lt_succ i.isLt)
    r.val s.val (residual hp r q) (residual hp s v) g hg
  obtain ⟨hrs,Q,hQ⟩ := he
  have hs : s = r := Subtype.ext hrs
  subst s
  have hv := residual_parameter_inj hp r q v Q hQ
  subst v
  rfl

end A364847DepthRep

namespace A364847Exhaust

open OMA.S_oeis_a364847 A364847Orbit A364847Residual ScalarStrata Matrix

/-- Lifting a lower-level conjugation, followed by reversing it in the full ring. -/
theorem exhaust_step {p m i : ℕ} [NeZero p] (hp : p.Prime) (hi : i ≤ m)
    (r : ZMod (p^i)) (A C : Mat (p^m)) (B D : Mat (p^(m-i)))
    (ha : factorLevel p m i hi A = centered (p^i) (p^(m-i)) r + scaledMat (p^i) (p^(m-i)) B)
    (hc : factorLevel p m i hi C = centered (p^i) (p^(m-i)) r + scaledMat (p^i) (p^(m-i)) D)
    (hBD : B = D ∨ (0 < m-i ∧ ∃ g : GroupMat (p^(m-i)), D = conjugate B g)) :
    ∃ g : GroupMat (p^m), A = fixedConj g C := by
  have hmod : p^m = p^i * p^(m-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  have hf_inj : Function.Injective (factorLevel p m i hi) := transport_injective hmod
  rcases hBD with hBD | ⟨hk,g,hg⟩
  · have h : A = C := hf_inj (by rw [ha,hc,hBD])
    exact ⟨1, h.trans (fixedConj_one C).symm⟩
  · obtain ⟨P, hP⟩ := gl_reduce_surjective_primePow (i:=i) hp hk g
    let e := ZMod.ringEquivCongr hmod
    let H := GeneralLinearGroup.map e.symm.toRingHom P
    have hH : GeneralLinearGroup.map e.toRingHom H = P := by
      apply Units.ext
      ext a b
      change e (e.symm (P a b)) = P a b
      exact e.apply_symm_apply _
    have hAC : conjugate A H = C := by
      apply hf_inj
      rw [factorLevel_conjugate,ha]
      change conjugate _ (GeneralLinearGroup.map e.toRingHom H) = factorLevel p m i hi C
      rw [hH]
      change fixedConj P (centered (p^i) (p^(m-i)) r + scaledMat (p^i) (p^(m-i)) B) = _
      rw [conj_centered_scaled]
      change centered (p^i) (p^(m-i)) r +
        scaledMat (p^i) (p^(m-i)) (conjugate B (GeneralLinearGroup.map (reduce _ _) P)) = _
      rw [hP, ← hg, hc]
    refine ⟨H⁻¹, ?_⟩
    change A = conjugate C H⁻¹
    rw [← hAC,conjugate_inverse]

theorem exhaust_of_residual {p m : ℕ} [NeZero p] (hp : p.Prime)
    (resid : ∀ i : Fin (m+1), Root (p^i.val) → ZMod (p^(m-i.val)) → Mat (p^(m-i.val)))
    (rep : PrimeClassData p m → Mat (p^m))
    (hrep : ∀ (i : Fin (m+1)) (r : Root (p^i.val)) (q : ZMod (p^(m-i.val))),
      factorLevel p m i.val (Nat.le_of_lt_succ i.isLt) (rep ⟨i,r,q⟩) =
        centered (p^i.val) (p^(m-i.val)) r.val + scaledMat (p^i.val) (p^(m-i.val)) (resid i r q))
    (hresid : ∀ (i : Fin (m+1)) (r : Root (p^i.val)) (B : Mat (p^(m-i.val))),
      0 < m-i.val →
      (centered (p^i.val) (p^(m-i.val)) r.val + scaledMat (p^i.val) (p^(m-i.val)) B).det = 1 →
      ∃ q, resid i r q = companionTwo B.trace B.det)
    (A : Mat (p^m)) (hd : A.det = 1) :
    ∃ c, ∃ g, A = fixedConj g (rep c) := by
  obtain ⟨i,hi,r,B,he,hreg⟩ := exists_maximal_decomp p m A
  let j : Fin (m+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have he1 : (centered (p^i) (p^(m-i)) r + scaledMat (p^i) (p^(m-i)) B).det = 1 := by
    rw [← he, factorLevel_det_one]
    exact hd
  let R : Root (p^i) := ⟨r, root_of_det_one r B he1⟩
  by_cases hk : 0 < m-i
  · obtain ⟨q,hq⟩ := hresid j R B hk he1
    have hn : ¬ ∃ a : ZMod p, B.map (reducePrime hk) = Matrix.scalar (Fin 2) a :=
      hreg (by omega)
    obtain ⟨g,hg⟩ := companion_conj_primePow hp hk B hn
    refine ⟨⟨j,R,q⟩, exhaust_step hp hi r A (rep ⟨j,R,q⟩) B (resid j R q) he (hrep j R q) ?_⟩
    exact Or.inr ⟨hk,g,hq.trans hg⟩
  · have hz : m-i = 0 := by omega
    let : Subsingleton (ZMod (p^(m-i))) := by rw [hz,pow_zero]; infer_instance
    let q : ZMod (p^(m-i)) := 0
    refine ⟨⟨j,R,q⟩, exhaust_step hp hi r A (rep ⟨j,R,q⟩) B (resid j R q) he (hrep j R q) ?_⟩
    exact Or.inl (Subsingleton.elim _ _)

end A364847Exhaust

namespace A364847Exhaust

open OMA.S_oeis_a364847 A364847Orbit A364847Canonical A364847DepthRep ScalarStrata Matrix

theorem canonicalRep_exhaust {p m : ℕ} [NeZero p] (hp : p.Prime) (A : Mat (p^m)) (hd : A.det = 1) :
    ∃ c, ∃ g, A = fixedConj g (canonicalRep hp c) := by
  refine exhaust_of_residual hp (fun _ r q => residual hp r q) (canonicalRep hp) ?_ ?_ A hd
  · intro i r q
    exact factorLevel_assemble p m i.val (Nat.le_of_lt_succ i.isLt) r.val (residual hp r q)
  · intro i r B hk hB
    exact residual_for_companion hp hk r B hB

end A364847Exhaust

open Matrix

namespace A364847CRT
open OMA.S_oeis_a364847

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def orb {R} [CommRing R] (A : Mat R) : Set (Mat R) :=
  {B | ∃ P : (Mat R)ˣ, B = (↑P⁻¹ : Mat R) * A * ↑P}

def classes (R) [CommRing R] : Set (Set (Mat R)) :=
  {S | ∃ A : Mat R, A.det = 1 ∧ S = orb A}

def roots (R) [CommRing R] : Set R := {x | x ^ 2 = 1}

variable {R T U : Type*} [CommRing R] [CommRing T] [CommRing U]

def toPairs : Mat (R × T) ≃+* Mat R × Mat T where
  toFun A := (A.map Prod.fst, A.map Prod.snd)
  invFun A := fun i j => (A.1 i j, A.2 i j)
  left_inv A := by ext <;> rfl
  right_inv A := by rcases A with ⟨f,g⟩; rfl
  map_add' A B := rfl
  map_mul' A B := by
    exact Prod.ext ((RingHom.fst R T).mapMatrix.map_mul A B)
      ((RingHom.snd R T).mapMatrix.map_mul A B)

private def crtMat (e : R ≃+* T × U) : Mat R ≃+* Mat T × Mat U :=
  e.mapMatrix.trans toPairs

private def crtUnits (e : R ≃+* T × U) : (Mat R)ˣ ≃* (Mat T)ˣ × (Mat U)ˣ :=
  (Units.mapEquiv (crtMat e).toMulEquiv).trans MulEquiv.prodUnits

private lemma crtDet (e : R ≃+* T × U) (A : Mat R) :
    A.det = 1 ↔ ((crtMat e A).1).det = 1 ∧ ((crtMat e A).2).det = 1 := by
  have h₁ := ((RingHom.fst T U).comp e.toRingHom).map_det A
  have h₂ := ((RingHom.snd T U).comp e.toRingHom).map_det A
  change (e A.det).1 = ((crtMat e A).1).det at h₁
  change (e A.det).2 = ((crtMat e A).2).det at h₂
  rw [← h₁, ← h₂]
  constructor
  · intro h; rw [h,map_one]; exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    apply e.injective
    rw [map_one]
    exact Prod.ext h₁ h₂

private lemma crtOrb (e : R ≃+* T × U) (A B : Mat R) :
    B ∈ orb A ↔ (crtMat e B).1 ∈ orb (crtMat e A).1 ∧ (crtMat e B).2 ∈ orb (crtMat e A).2 := by
  have conjugate (P : (Mat R)ˣ) :
      crtMat e ((↑P⁻¹ : Mat R) * A * ↑P) =
        ((↑(crtUnits e P).1⁻¹ : Mat T) * (crtMat e A).1 * ↑(crtUnits e P).1,
         (↑(crtUnits e P).2⁻¹ : Mat U) * (crtMat e A).2 * ↑(crtUnits e P).2) := by
    simp only [map_mul]
    rfl
  constructor
  · rintro ⟨P,rfl⟩
    rw [conjugate]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro ⟨⟨P,hP⟩,⟨Q,hQ⟩⟩
    let u := (crtUnits e).symm (P,Q)
    refine ⟨u,(crtMat e).injective ?_⟩
    rw [conjugate]
    have h : crtUnits e u = (P,Q) := (crtUnits e).apply_symm_apply _
    rw [h]
    exact Prod.ext hP hQ

private def sect (e : R ≃+* T × U) : Set (Mat T) × Set (Mat U) → Set (Mat R) :=
  fun p => (crtMat e) ⁻¹' (p.1 ×ˢ p.2)

private lemma sect_orb (e : R ≃+* T × U) (A : Mat R) :
    sect e (orb (crtMat e A).1, orb (crtMat e A).2) = orb A :=
  Set.ext (fun B => (crtOrb e A B).symm)

private lemma orb_self (A : Mat R) : A ∈ orb A :=
  ⟨1, by simp⟩

private lemma class_nonempty {S : Set (Mat R)} (h : S ∈ classes R) : S.Nonempty := by
  obtain ⟨A,_,rfl⟩ := h
  exact ⟨A,orb_self A⟩

private lemma class_bij (e : R ≃+* T × U) :
    Set.BijOn (sect e) (classes T ×ˢ classes U) (classes R) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨s,t⟩ ⟨⟨A,hA,rfl⟩,⟨B,hB,rfl⟩⟩
    let C := (crtMat e).symm (A,B)
    have hC : crtMat e C = (A,B) := (crtMat e).apply_symm_apply _
    refine ⟨C,(crtDet e C).2 (by rw [hC]; exact ⟨hA,hB⟩),?_⟩
    simpa only [hC] using sect_orb e C
  · rintro ⟨s,t⟩ ⟨hs,ht⟩ ⟨s',t'⟩ ⟨hs',ht'⟩ h
    obtain ⟨x,hx⟩ := class_nonempty hs
    obtain ⟨y,hy⟩ := class_nonempty ht
    obtain ⟨x',hx'⟩ := class_nonempty hs'
    obtain ⟨y',hy'⟩ := class_nonempty ht'
    have eq : s ×ˢ t = s' ×ˢ t' := by
      apply Set.preimage_injective.mpr (crtMat e).surjective
      exact h
    have test (A : Mat T) (B : Mat U) : A ∈ s ∧ B ∈ t ↔ A ∈ s' ∧ B ∈ t' :=
      Set.ext_iff.mp eq (A,B)
    exact Prod.ext
      (Set.ext (fun A => ⟨fun hA => ((test A y).1 ⟨hA,hy⟩).1,
        fun hA => ((test A y').2 ⟨hA,hy'⟩).1⟩))
      (Set.ext (fun B => ⟨fun hB => ((test x B).1 ⟨hx,hB⟩).2,
        fun hB => ((test x' B).2 ⟨hx',hB⟩).2⟩))
  · rintro S ⟨A,ha,rfl⟩
    exact ⟨(orb (crtMat e A).1,orb (crtMat e A).2),
      ⟨⟨_,((crtDet e A).1 ha).1,rfl⟩,⟨_,((crtDet e A).1 ha).2,rfl⟩⟩,sect_orb e A⟩

theorem a_mul {m n : ℕ} (h : m.Coprime n) : a (m*n) = a m * a n := by
  change (classes (ZMod (m*n))).ncard = (classes (ZMod m)).ncard * (classes (ZMod n)).ncard
  rw [← Set.ncard_prod]
  exact (class_bij (ZMod.chineseRemainder h)).ncard_eq.symm

theorem s_mul {m n : ℕ} (h : m.Coprime n) : s (m*n) = s m * s n := by
  let e := ZMod.chineseRemainder h
  change (roots (ZMod (m*n))).ncard = (roots (ZMod m)).ncard * (roots (ZMod n)).ncard
  rw [← Set.ncard_prod]
  have iff (a : ZMod (m*n)) : a ∈ roots _ ↔ e a ∈ (roots (ZMod m) ×ˢ roots (ZMod n)) := by
    change a^2 = 1 ↔ (e a).1^2 = 1 ∧ (e a).2^2 = 1
    rw [← e.injective.eq_iff, map_pow, map_one]
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    · rintro ⟨h,k⟩
      exact Prod.ext h k
  apply Set.BijOn.ncard_eq (f := e)
  exact ⟨fun a ha => (iff a).1 ha, e.injective.injOn, fun b hb => by
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨a,(iff a).2 hb,rfl⟩⟩

noncomputable abbrev rhs (n : ℕ) := ∑ d ∈ n.divisors, d * s (n/d)

theorem rhs_mul {m n : ℕ} (h : m.Coprime n) : rhs (m*n) = rhs m * rhs n := by
  classical
  unfold rhs
  rw [h.divisors_mul, Finset.sum_map, Finset.sum_mul_sum]
  rw [← Finset.sum_product' m.divisors n.divisors (fun x y => (x * s (m/x)) * (y * s (n/y)))]
  rw [← Finset.sum_attach ((m.divisors) ×ˢ (n.divisors)) (fun p => (p.1 * s (m/p.1)) * (p.2 * s (n/p.2)))]
  apply Finset.sum_congr rfl
  rintro ⟨⟨x,y⟩,hp⟩ _
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  change (x*y) * s (m*n/(x*y)) = (x*s (m/x))*(y*s (n/y))
  have xd := (Nat.mem_divisors.mp hx).1
  have yd := (Nat.mem_divisors.mp hy).1
  have xp : 0 < x := Nat.pos_of_dvd_of_pos xd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hx).2)
  have yp : 0 < y := Nat.pos_of_dvd_of_pos yd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hy).2)
  have q : m*n/(x*y) = (m/x)*(n/y) := by
    apply Nat.div_eq_of_eq_mul_right (Nat.mul_pos xp yp)
    calc
      m*n = (x*(m/x))*(y*(n/y)) := by rw [Nat.mul_div_cancel' xd, Nat.mul_div_cancel' yd]
      _ = (x*y)*((m/x)*(n/y)) := by ac_rfl
  rw [q,s_mul (Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd xd) (Nat.div_dvd_of_dvd yd) h)]
  ac_rfl

theorem reduce (hp : ∀ p k : ℕ, p.Prime → a (p^k) = rhs (p^k)) :
    ∀ n : ℕ, 1 ≤ n → a n = rhs n := by
  apply Nat.recOnPrimeCoprime
  · omega
  · intro p k prime _
    exact hp p k prime
  · intro m n hm hn h ih₁ ih₂ _
    rw [a_mul h,rhs_mul h,ih₁ (by omega),ih₂ (by omega)]

theorem one : a 1 = rhs 1 := by
  have hr : roots (ZMod 1) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have ho : ∀ A : Mat (ZMod 1), orb A = {0} := by
    intro A
    ext B
    simp only [Set.mem_singleton_iff]
    exact ⟨fun _ => Subsingleton.elim _ _,fun _ => ⟨1,Subsingleton.elim _ _⟩⟩
  have hc : classes (ZMod 1) = {{0}} := by
    ext S
    simp only [Set.mem_singleton_iff]
    change (∃ A : Mat (ZMod 1), A.det = 1 ∧ S = orb A) ↔ S = {0}
    simp only [ho]
    exact ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨0,Subsingleton.elim _ _,h⟩⟩
  have hs : s 1 = 1 := by
    change (roots (ZMod 1)).ncard = 1
    rw [hr,Set.ncard_univ]
    exact Nat.card_unique
  change (classes (ZMod 1)).ncard = rhs 1
  simp [hc,rhs,hs]

theorem reducePos (hp : ∀ p k : ℕ, p.Prime → 0 < k → a (p^k) = rhs (p^k)) :
    ∀ n : ℕ, 1 ≤ n → a n = rhs n := by
  apply reduce
  intro p k h
  by_cases hk : k = 0
  · simpa [hk] using one
  · exact hp p k h (Nat.pos_of_ne_zero hk)


end A364847CRT

namespace A364847Proof
open OMA.S_oeis_a364847 A364847Orbit A364847Canonical A364847DepthRep ScalarStrata

theorem solution : type_of% @OMA.S_oeis_a364847.main := by
  apply A364847CRT.reducePos
  intro p k hp _
  let _ : NeZero p := ⟨hp.ne_zero⟩
  refine prime_count_via_reps hp (canonicalRep hp) ?_ (A364847Exhaust.canonicalRep_exhaust hp)
    (canonicalRep_inj hp)
  intro c
  apply (factorLevel_det_one (Nat.le_of_lt_succ c.1.isLt) _).mp
  unfold canonicalRep
  rw [factorLevel_assemble]
  exact residual_det hp c.2.1 c.2.2

end A364847Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a364847.main := A364847Proof.solution
