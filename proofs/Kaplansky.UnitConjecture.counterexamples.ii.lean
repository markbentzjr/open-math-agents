import FormalConjectures.Wikipedia.Kaplansky

/-!
# A non-trivial complex unit in the Promislow group ring

The two lists below give Gardam's 21-term unit and its inverse from Theorem A
of *Non-trivial units of complex group rings*. The presentation supplies the
multiplication law on normal words, and the action on integer triples separates
them. Both finite convolutions use exact arithmetic modulo the relation ζ⁴ = −1.
-/

namespace Gardam

open Kaplansky
abbrev Key := ℤ × ℤ × ℤ × Fin 4
def genA : PromislowGroup := PresentedGroup.of (0 : Fin 2)
def genB : PromislowGroup := PresentedGroup.of (1 : Fin 2)
def genX : PromislowGroup := genA ^ 2
def genY : PromislowGroup := genB ^ 2
def genZ : PromislowGroup := (genA * genB) ^ 2
def rep (i : Fin 4) : PromislowGroup :=
  if i = 0 then 1 else if i = 1 then genA else if i = 2 then genB else genA * genB
def word (p : Key) : PromislowGroup :=
  genX ^ p.1 * genY ^ p.2.1 * genZ ^ p.2.2.1 * rep p.2.2.2

theorem flip_of_rel {G : Type*} [Group G] (a x : G)
    (h : a⁻¹ * x * a * x = 1) : SemiconjBy a x x⁻¹ := by
  have h₁ : a⁻¹ * x * a = x⁻¹ := mul_eq_one_iff_eq_inv.mp h
  have h₂ : SemiconjBy a⁻¹ x x⁻¹ := (eq_mul_inv_iff_mul_eq).mpr h₁
  simpa using h₂.inv_inv_symm

theorem aY : SemiconjBy genA genY genY⁻¹ := by
  apply flip_of_rel
  have h := PresentedGroup.one_of_mem (rels :=
    { (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 0,
      (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1 })
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simpa [map_mul, map_inv, genA, genY, genB, PresentedGroup.of, pow_two, mul_assoc] using h

theorem bX : SemiconjBy genB genX genX⁻¹ := by
  apply flip_of_rel
  have h := PresentedGroup.one_of_mem (rels :=
    { (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 0,
      (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1 })
    (Set.mem_insert _ _)
  simpa [map_mul, map_inv, genA, genX, genB, PresentedGroup.of, pow_two, mul_assoc] using h

theorem xy_comm : Commute genX genY := by
  have h := bX.inv_right.mul_left bX
  simpa [genY, pow_two] using (show Commute genX (genB * genB) from h.symm)

theorem aInvY : genA⁻¹ * genY * genA = genY⁻¹ := by
  have h : genA⁻¹ * genY = genY⁻¹ * genA⁻¹ := by
    simpa only [inv_inv] using aY.inv_right.inv_symm_left.eq
  rw [h]
  group

theorem aZ : SemiconjBy genA genZ genZ⁻¹ := by
  have h : genZ * genA * genZ = genA := by
    calc
      genZ * genA * genZ = genA * genB * genA * (genB * genX) * genB * genA * genB := by
        dsimp [genZ, genX]
        simp only [pow_two]
        group
      _ = genA * genB * genA * (genX⁻¹ * genB) * genB * genA * genB := by rw [bX.eq]
      _ = genA * genB * (genA⁻¹ * genY * genA) * genB := by
        dsimp [genX, genY]
        simp only [pow_two]
        group
      _ = genA * genB * genY⁻¹ * genB := by rw [aInvY]
      _ = genA := by dsimp [genY]; group
  have h' := congrArg (fun t => genZ⁻¹ * t) h
  simpa [SemiconjBy, mul_assoc] using h'

theorem bZ : SemiconjBy genB genZ genZ⁻¹ := by
  have h₁ : SemiconjBy genA⁻¹ genZ genZ⁻¹ := by simpa using aZ.inv_right.inv_symm_left
  have h₂ : Commute (genA * genB) genZ := by
    exact Commute.self_pow _ 2
  have h := h₁.mul_left h₂
  simpa using h

theorem xz_comm : Commute genX genZ := by
  have h := aZ.inv_right.mul_left aZ
  simpa only [genX, pow_two, Commute, SemiconjBy, inv_inv] using h.eq

theorem yz_comm : Commute genY genZ := by
  have h := bZ.inv_right.mul_left bZ
  simpa only [genY, pow_two, Commute, SemiconjBy, inv_inv] using h.eq

def cocycle (i j : Fin 4) : Key :=
  if i = 0 then (0,0,0,j) else
  if j = 0 then (0,0,0,i) else
  if i = 1 then
    if j = 1 then (1,0,0,0) else if j = 2 then (0,0,0,3) else (1,0,0,2)
  else if i = 2 then
    if j = 1 then (-1,1,-1,3) else if j = 2 then (0,1,0,0) else (-1,0,-1,1)
  else
    if j = 1 then (0,-1,1,2) else if j = 2 then (0,-1,0,1) else (0,0,1,0)

def signX (i : Fin 4) : ℤ := if i = 0 ∨ i = 1 then 1 else -1
def signY (i : Fin 4) : ℤ := if i = 0 ∨ i = 2 then 1 else -1
def signZ (i : Fin 4) : ℤ := if i = 0 ∨ i = 3 then 1 else -1

def keyMul (p q : Key) : Key :=
  let c := cocycle p.2.2.2 q.2.2.2
  (p.1 + signX p.2.2.2 * q.1 + c.1,
   p.2.1 + signY p.2.2.2 * q.2.1 + c.2.1,
   p.2.2.1 + signZ p.2.2.2 * q.2.2.1 + c.2.2.1, c.2.2.2)

theorem ba_eq : genB * genA = genX⁻¹ * genY * genZ⁻¹ * (genA * genB) := by
  calc
    genB * genA = (genB * genX) * genA⁻¹ := by dsimp [genX]; group
    _ = genX⁻¹ * genB * genA⁻¹ := by rw [bX.eq]
    _ = genX⁻¹ * genY * genZ⁻¹ * (genA * genB) := by
      dsimp [genY, genZ]
      simp only [pow_two]
      group

theorem bab_eq : genB * (genA * genB) = genX⁻¹ * genZ⁻¹ * genA := by
  calc
    genB * (genA * genB) = (genX⁻¹ * genY * genZ⁻¹) * (genA * genY) := by
      rw [← mul_assoc, ba_eq]
      dsimp [genY]
      simp only [pow_two]
      group
    _ = (genX⁻¹ * genY * genZ⁻¹) * (genY⁻¹ * genA) := by rw [aY.eq]
    _ = genX⁻¹ * genZ⁻¹ * genA := by
      have h := yz_comm.inv_right
      rw [show genX⁻¹ * genY * genZ⁻¹ = genX⁻¹ * (genY * genZ⁻¹) by group, h.eq]
      group

theorem aba_eq : (genA * genB) * genA = genY⁻¹ * genZ * genB := by
  symm
  calc
    genY⁻¹ * genZ * genB = genY⁻¹ * genA * genB * (genA * genY) := by
      dsimp [genZ, genY]
      simp only [pow_two]
      group
    _ = genY⁻¹ * genA * genB * (genY⁻¹ * genA) := by rw [aY.eq]
    _ = genY⁻¹ * (genA * genY⁻¹) * genB * genA := by dsimp [genY]; group
    _ = (genA * genB) * genA := by rw [aY.inv_right.eq]; group

theorem rep_mul (i j : Fin 4) : word (cocycle i j) = rep i * rep j := by
  fin_cases i <;> fin_cases j <;> norm_num [cocycle, word, rep]
  all_goals first | exact ba_eq.symm | exact bab_eq.symm | exact aba_eq.symm | exact aY.eq.symm | (simp [genX, genY, genZ, pow_two, mul_assoc])

def normal (m n k : ℤ) : PromislowGroup := genX ^ m * genY ^ n * genZ ^ k

theorem normal_mul (m n k u v w : ℤ) :
    normal (m + u) (n + v) (k + w) = normal m n k * normal u v w := by
  have h₁ := (xy_comm.zpow_zpow u n).mul_right (xz_comm.zpow_zpow u k)
  have h₂ := yz_comm.zpow_zpow v k
  simp only [normal, zpow_add]
  calc
    genX ^ m * genX ^ u * (genY ^ n * genY ^ v) * (genZ ^ k * genZ ^ w) =
        genX ^ m * (genX ^ u * (genY ^ n * genZ ^ k)) * genY ^ v * genZ ^ w := by
      calc
        _ = genX ^ m * genX ^ u * genY ^ n * (genY ^ v * genZ ^ k) * genZ ^ w := by group
        _ = genX ^ m * genX ^ u * genY ^ n * (genZ ^ k * genY ^ v) * genZ ^ w := by rw [h₂.eq]
        _ = _ := by group
    _ = genX ^ m * ((genY ^ n * genZ ^ k) * genX ^ u) * genY ^ v * genZ ^ w := by rw [h₁.eq]
    _ = genX ^ m * genY ^ n * genZ ^ k * (genX ^ u * genY ^ v * genZ ^ w) := by group

theorem rep_normal (i : Fin 4) (m n k : ℤ) :
    rep i * normal m n k = normal (signX i * m) (signY i * n) (signZ i * k) * rep i := by
  have hax : Commute genA genX := Commute.self_pow _ 2
  have hby : Commute genB genY := Commute.self_pow _ 2
  have ha := (SemiconjBy.mul_right (hax.zpow_right m) (aY.zpow_right n)).mul_right (aZ.zpow_right k)
  have hb := ((bX.zpow_right m).mul_right (hby.zpow_right n)).mul_right (bZ.zpow_right k)
  have habx := SemiconjBy.mul_left hax.inv_right bX
  have haby := aY.mul_left hby
  have habz : Commute (genA * genB) genZ := Commute.self_pow _ 2
  have hab := ((habx.zpow_right m).mul_right (haby.zpow_right n)).mul_right (habz.zpow_right k)
  fin_cases i
  · simp [rep, normal, signX, signY, signZ]
  · simpa [rep, normal, signX, signY, signZ, zpow_neg, inv_zpow] using ha.eq
  · simpa [rep, normal, signX, signY, signZ, zpow_neg, inv_zpow] using hb.eq
  · simpa [rep, normal, signX, signY, signZ, zpow_neg, inv_zpow] using hab.eq

theorem word_mul (p q : Key) : word (keyMul p q) = word p * word q := by
  rcases p with ⟨m, n, k, i⟩
  rcases q with ⟨u, v, w, j⟩
  let c := cocycle i j
  change normal (m + signX i * u + c.1) (n + signY i * v + c.2.1)
    (k + signZ i * w + c.2.2.1) * rep c.2.2.2 =
    (normal m n k * rep i) * (normal u v w * rep j)
  rw [normal_mul, normal_mul]
  calc
    _ = (normal m n k * normal (signX i * u) (signY i * v) (signZ i * w)) * word c := by
      dsimp [word, normal]
      group
    _ = (normal m n k * normal (signX i * u) (signY i * v) (signZ i * w)) * (rep i * rep j) := by
      rw [rep_mul]
    _ = normal m n k * (normal (signX i * u) (signY i * v) (signZ i * w) * rep i) * rep j := by group
    _ = normal m n k * (rep i * normal u v w) * rep j := by rw [← rep_normal]
    _ = _ := by group

theorem word_zero : word (0, 0, 0, 0) = 1 := by simp [word, rep]

/- The affine action separates the normal words. -/

abbrev Point := ℤ × ℤ × ℤ
def affineA : Equiv.Perm Point where
  toFun p := (p.1 + 1, 1 - p.2.1, -p.2.2)
  invFun p := (p.1 - 1, 1 - p.2.1, -p.2.2)
  left_inv p := by rcases p with ⟨u,v,w⟩; ext <;> dsimp <;> omega
  right_inv p := by rcases p with ⟨u,v,w⟩; ext <;> dsimp <;> omega
def affineB : Equiv.Perm Point where
  toFun p := (-p.1, p.2.1 + 1, 1 - p.2.2)
  invFun p := (-p.1, p.2.1 - 1, 1 - p.2.2)
  left_inv p := by rcases p with ⟨u,v,w⟩; ext <;> dsimp <;> omega
  right_inv p := by rcases p with ⟨u,v,w⟩; ext <;> dsimp <;> omega

def affineGen (j : Fin 2) : Equiv.Perm Point := if j = 0 then affineA else affineB

def affineRep : Kaplansky.PromislowGroup →* Equiv.Perm Point :=
  PresentedGroup.toGroup (f := affineGen) (by
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of] <;>
      ext p <;> simp [affineGen, affineA, affineB, Equiv.Perm.mul_apply])

def translation (v : Point) : Multiplicative ℤ →* Equiv.Perm Point where
  toFun n := {
    toFun p := (p.1 + n.toAdd * v.1, p.2.1 + n.toAdd * v.2.1,
      p.2.2 + n.toAdd * v.2.2)
    invFun p := (p.1 - n.toAdd * v.1, p.2.1 - n.toAdd * v.2.1,
      p.2.2 - n.toAdd * v.2.2)
    left_inv p := by ext <;> dsimp <;> omega
    right_inv p := by ext <;> dsimp <;> omega }
  map_one' := by ext <;> simp
  map_mul' n m := by ext <;> dsimp <;> simp [add_mul] <;> ring

lemma translation_zpow (v : Point) (n : ℤ) :
    translation v (Multiplicative.ofAdd 1) ^ n = translation v (Multiplicative.ofAdd n) := by
  rw [← map_zpow]
  congr 1
  change Multiplicative.ofAdd (n • (1 : ℤ)) = _
  simp

lemma affineRep_A : affineRep genA = affineA := by
  simp [affineRep, genA, affineGen]
lemma affineRep_B : affineRep genB = affineB := by
  simp [affineRep, genB, affineGen]
lemma affineRep_X : affineRep genX = translation (2,0,0) (Multiplicative.ofAdd 1) := by
  simp only [genX, map_mul, affineRep_A, pow_two]
  ext p <;> simp [affineA, translation, Equiv.Perm.mul_apply]
  omega
lemma affineRep_Y : affineRep genY = translation (0,2,0) (Multiplicative.ofAdd 1) := by
  simp only [genY, map_mul, affineRep_B, pow_two]
  ext p <;> simp [affineB, translation, Equiv.Perm.mul_apply]
  omega
lemma affineRep_Z : affineRep genZ = translation (0,0,-2) (Multiplicative.ofAdd 1) := by
  simp only [genZ, map_mul, affineRep_A, affineRep_B, pow_two]
  ext p <;> simp [affineA, affineB, translation, Equiv.Perm.mul_apply]
  omega

lemma affineRep_word (m n k : ℤ) (i : Fin 4) :
    affineRep (word (m,n,k,i)) (0,0,0) =
      (2*m + (if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 0 else 1),
       2*n + (if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 1 else 0),
       -2*k + (if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 else -1)) := by
  simp only [word, map_mul, map_zpow, affineRep_X, affineRep_Y, affineRep_Z,
    translation_zpow, Equiv.Perm.mul_apply]
  fin_cases i <;>
    simp [rep, affineRep_A, affineRep_B, affineA, affineB, translation,
      Equiv.Perm.mul_apply] <;> ring_nf <;> simp

theorem word_injective : Function.Injective word := by
  rintro ⟨m,n,k,i⟩ ⟨m',n',k',j⟩ h
  have h' := congrArg (fun g => affineRep g (0,0,0)) h
  rw [affineRep_word, affineRep_word] at h'
  fin_cases i <;> fin_cases j <;> simp at h' ⊢ <;> omega

/- Exact coefficient arithmetic and finite convolution. -/

abbrev Coeff := ℤ × ℤ × ℤ × ℤ

def czero : Coeff := (0, 0, 0, 0)
def cone : Coeff := (1, 0, 0, 0)
def cadd (a b : Coeff) : Coeff :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def cmul (a b : Coeff) : Coeff :=
  (a.1*b.1 - a.2.1*b.2.2.2 - a.2.2.1*b.2.2.1 - a.2.2.2*b.2.1,
   a.1*b.2.1 + a.2.1*b.1 - a.2.2.1*b.2.2.2 - a.2.2.2*b.2.2.1,
   a.1*b.2.2.1 + a.2.1*b.2.1 + a.2.2.1*b.1 - a.2.2.2*b.2.2.2,
   a.1*b.2.2.2 + a.2.1*b.2.2.1 + a.2.2.1*b.2.1 + a.2.2.2*b.1)

def embed (ζ : ℂ) (a : Coeff) : ℂ :=
  a.1 + a.2.1*ζ + a.2.2.1*ζ^2 + a.2.2.2*ζ^3

@[simp] theorem embed_zero (ζ : ℂ) : embed ζ czero = 0 := by simp [embed, czero]
@[simp] theorem embed_one (ζ : ℂ) : embed ζ cone = 1 := by simp [embed, cone]
theorem embed_add (ζ : ℂ) (a b : Coeff) :
    embed ζ (cadd a b) = embed ζ a + embed ζ b := by
  simp only [embed, cadd, Int.cast_add]
  ring

theorem embed_mul (ζ : ℂ) (hζ : ζ^4 = -1) (a b : Coeff) :
    embed ζ (cmul a b) = embed ζ a * embed ζ b := by
  simp only [embed, cmul, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination -(a.2.1*b.2.2.2 + a.2.2.1*b.2.2.1 + a.2.2.2*b.2.1 +
    (a.2.2.1*b.2.2.2 + a.2.2.2*b.2.2.1)*ζ + a.2.2.2*b.2.2.2*ζ^2) * hζ

abbrev Terms := List (Key × Coeff)

noncomputable def evalList (ζ : ℂ) (word : Key → Kaplansky.PromislowGroup) :
    Terms → MonoidAlgebra ℂ Kaplansky.PromislowGroup
  | [] => 0
  | (k,c) :: xs => MonoidAlgebra.single (word k) (embed ζ c) + evalList ζ word xs

def insertTerm (k : Key) (c : Coeff) : Terms → Terms
  | [] => if c = czero then [] else [(k,c)]
  | (j,d) :: xs =>
    if k = j then
      if cadd c d = czero then xs else (j,cadd c d) :: xs
    else (j,d) :: insertTerm k c xs

theorem eval_insert (ζ : ℂ) (word : Key → Kaplansky.PromislowGroup)
    (k : Key) (c : Coeff) (xs : Terms) :
    evalList ζ word (insertTerm k c xs) =
      MonoidAlgebra.single (word k) (embed ζ c) + evalList ζ word xs := by
  induction xs with
  | nil =>
    simp only [insertTerm]
    split_ifs with h
    · subst c
      simp [evalList]
    · simp [evalList]
  | cons x xs ih =>
    obtain ⟨j,d⟩ := x
    simp only [insertTerm]
    split_ifs with h hzero
    · subst j
      have hh := congrArg (embed ζ) hzero
      simp only [embed_add, embed_zero] at hh
      simp only [evalList]
      rw [← add_assoc, ← MonoidAlgebra.single_add, hh]
      simp
    · subst j
      simp only [evalList, embed_add, MonoidAlgebra.single_add]
      abel
    · simp only [evalList, ih]
      abel

def mulRow (keyMul : Key → Key → Key) (x : Key × Coeff) : Terms → Terms → Terms
  | [], acc => acc
  | (k,c) :: xs, acc =>
    insertTerm (keyMul x.1 k) (cmul x.2 c) (mulRow keyMul x xs acc)

def mulList (keyMul : Key → Key → Key) : Terms → Terms → Terms
  | [], _ => []
  | x :: xs, ys => mulRow keyMul x ys (mulList keyMul xs ys)

theorem eval_mulRow (ζ : ℂ) (hζ : ζ^4 = -1)
    (word : Key → Kaplansky.PromislowGroup) (keyMul : Key → Key → Key)
    (word_mul : ∀ p q, word (keyMul p q) = word p * word q)
    (x : Key × Coeff) (ys acc : Terms) :
    evalList ζ word (mulRow keyMul x ys acc) =
      MonoidAlgebra.single (word x.1) (embed ζ x.2) * evalList ζ word ys +
        evalList ζ word acc := by
  induction ys with
  | nil => simp [mulRow, evalList]
  | cons y ys ih =>
    obtain ⟨k,c⟩ := y
    simp only [mulRow, eval_insert, ih, evalList, mul_add, MonoidAlgebra.single_mul_single,
      embed_mul ζ hζ, word_mul]
    abel

theorem eval_mul (ζ : ℂ) (hζ : ζ^4 = -1)
    (word : Key → Kaplansky.PromislowGroup) (keyMul : Key → Key → Key)
    (word_mul : ∀ p q, word (keyMul p q) = word p * word q)
    (xs ys : Terms) :
    evalList ζ word (mulList keyMul xs ys) = evalList ζ word xs * evalList ζ word ys := by
  induction xs with
  | nil => simp [mulList, evalList]
  | cons x xs ih =>
    obtain ⟨k,c⟩ := x
    rw [mulList, eval_mulRow ζ hζ word keyMul word_mul, ih]
    simp [evalList, add_mul]

/-- The unit and its inverse in the basis of powers of an eighth root.
    Each key gives the exponents of x, y, z and the final coset representative. -/
def alpha : Terms := [
    ((0, 0, 0, 0), (1, 0, 0, 0)), ((1, 0, -1, 0), (0, 0, 1, 0)),
    ((-1, 0, -1, 0), (0, 0, -1, 0)), ((0, 1, -1, 0), (0, 0, -1, 0)),
    ((0, -1, -1, 0), (0, 0, 1, 0)), ((-1, 0, 0, 1), (0, 0, 0, -1)),
    ((0, 0, 0, 1), (0, 1, 0, 0)), ((-1, -1, 1, 1), (0, -1, 0, 0)),
    ((0, 1, 1, 1), (0, 0, 0, 1)), ((-1, -1, 1, 2), (0, 1, 0, 0)),
    ((1, 0, 1, 2), (0, 0, 0, -1)), ((0, -1, 2, 2), (0, 0, 0, 1)),
    ((0, 0, 2, 2), (0, -1, 0, 0)), ((-1, 0, -1, 3), (1, 0, 0, 0)),
    ((0, 1, -1, 3), (1, 0, 0, 0)), ((0, 0, -1, 3), (0, 0, -1, 0)),
    ((-1, 1, -1, 3), (0, 0, 1, 0)), ((-1, 0, -2, 3), (-1, 0, 0, 0)),
    ((0, 1, -2, 3), (-1, 0, 0, 0)), ((0, 0, -2, 3), (0, 0, -1, 0)),
    ((-1, 1, -2, 3), (0, 0, 1, 0))]

def beta : Terms := [
    ((0, 0, 0, 0), (1, 0, 0, 0)), ((-1, 0, 1, 0), (0, 0, 1, 0)),
    ((1, 0, 1, 0), (0, 0, -1, 0)), ((0, 1, 1, 0), (0, 0, 1, 0)),
    ((0, -1, 1, 0), (0, 0, -1, 0)), ((0, 0, 0, 1), (0, -1, 0, 0)),
    ((-1, 0, 0, 1), (0, 0, 0, 1)), ((0, 1, 1, 1), (0, 0, 0, -1)),
    ((-1, -1, 1, 1), (0, 1, 0, 0)), ((-1, -1, 1, 2), (0, -1, 0, 0)),
    ((1, 0, 1, 2), (0, 0, 0, 1)), ((0, -1, 2, 2), (0, 0, 0, -1)),
    ((0, 0, 2, 2), (0, 1, 0, 0)), ((-1, 1, 0, 3), (0, 0, -1, 0)),
    ((0, 0, 0, 3), (0, 0, 1, 0)), ((0, 1, 0, 3), (1, 0, 0, 0)),
    ((-1, 0, 0, 3), (1, 0, 0, 0)), ((-1, 1, 1, 3), (0, 0, -1, 0)),
    ((0, 0, 1, 3), (0, 0, 1, 0)), ((0, 1, 1, 3), (-1, 0, 0, 0)),
    ((-1, 0, 1, 3), (-1, 0, 0, 0))]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem forward : mulList keyMul alpha beta = [((0, 0, 0, 0), cone)] := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem backward : mulList keyMul beta alpha = [((0, 0, 0, 0), cone)] := by
  decide +kernel

/-- Extract a coefficient using the integer normal-form keys. -/
def coeffAt (p : Key) : Terms → Coeff
  | [] => czero
  | (q, c) :: xs => if q = p then cadd c (coeffAt p xs) else coeffAt p xs

theorem eval_coeff (ζ : ℂ) (p : Key) (xs : Terms) :
    (evalList ζ word xs).coeff (word p) = embed ζ (coeffAt p xs) := by
  classical
  induction xs with
  | nil => simp [evalList, coeffAt]
  | cons t xs ih =>
    obtain ⟨q, c⟩ := t
    by_cases h : q = p <;>
      simp [evalList, coeffAt, MonoidAlgebra.coeff_add,
        word_injective.eq_iff, h, ih, embed_add]

theorem nontrivial (ζ : ℂ) (hζ : ζ ^ 2 = Complex.I) :
    ¬ Kaplansky.IsTrivialUnit (evalList ζ word alpha) := by
  classical
  let p : Key := (0, 0, 0, 0)
  let q : Key := (1, 0, -1, 0)
  have hp : coeffAt p alpha = cone := by decide
  have hq : coeffAt q alpha = (0, 0, 1, 0) := by decide
  rintro ⟨k, g, hg⟩
  have supp (r : Key) (hn : embed ζ (coeffAt r alpha) ≠ 0) : g = word r := by
    by_contra h
    apply hn
    rw [← eval_coeff, hg]
    simp [h]
  have h₁ := supp p (by simp [hp])
  have h₂ := supp q (by simp [hq, embed, hζ])
  exact (by decide : p ≠ q) (word_injective (h₁.symm.trans h₂))

end Gardam

open Gardam in
theorem OMA.solution : type_of% @Kaplansky.UnitConjecture.counterexamples.ii := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (n := 2) (by decide)
  have h₄ : ζ ^ 4 = -1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hζ, Complex.I_sq]
  have inverse_of (xs ys : Terms)
      (h : mulList keyMul xs ys = [((0, 0, 0, 0), cone)]) :
      evalList ζ word xs * evalList ζ word ys = 1 := by
    rw [← eval_mul ζ h₄ word keyMul word_mul, h]
    simp [evalList, word_zero, ← MonoidAlgebra.one_def]
  exact ⟨⟨_, _, inverse_of alpha beta forward, inverse_of beta alpha backward⟩, nontrivial ζ hζ⟩
