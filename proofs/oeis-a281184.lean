import OMAStatements.S_oeis_a281184
import Mathlib

/-!
Proof of OEIS A281184: for every positive integer k, the sequence a(n) = A(n, 3) modulo k is
eventually periodic with period dividing phi(k)^2.

Proof outline:
1. Embed A(n+1, k) = k(k+3) A(n, k+6) - k(k+2) A(n, k+4) into R = Z[y, t] / (t^2 - y^2 + 1)
   with derivation D(y) = y^3 t, D(t) = y^4. Evaluating D^(2n)(y^k) at (y = 1, t = 0) gives A(n, k).
2. For p = 2, D^4 = y^4 D^2 (mod 2) on R, and a commutator lift yields
   D^(2^(e+1)) = y^(2^(e+1)) D^(2^e) (mod 2^e) for all e >= 1.
3. For odd primes p, Hochschild's formula (g D)^p = g^p D^p + (g D)^(p-1)(g) D in char p,
   applied to D = (1 + t^2)^2 d/dt and g = (1 + t^2)^(p-2) in F_p[t], proves the base case
   D^p = c y^(2p) D (mod p) on R with c = (-1)^((p-1)/2) * ((p+1)/2).
4. A p-curvature lifting theorem lifts D^(p^e) = C D^(p^(e-1)) (mod p^e) (with D(C) in p^e R) to
   D^(p^(e+1)) = C^p D^(p^e) (mod p^(e+1)), yielding
   A(n + phi(p^e)/2, k) = c^(p^(e-1)) A(n, k) (mod p^e) for all n >= p^(e-1).
   By Euler's theorem, (c^(p^(e-1)))^(2 phi(p^e)) = 1 (mod p^e), giving period phi(p^e)^2.
5. Chinese Remainder Theorem combines all prime powers via multiplicativity of Nat.totient.
-/

namespace OEISA281184

noncomputable section

open scoped BigOperators
open Polynomial Finset

/-! ### Section 1: Abstract Ring Derivations and Iterated Leibniz Rule -/

structure RingDeriv (S : Type*) [CommRing S] where
  toFun : S → S
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y, toFun (x * y) = toFun x * y + x * toFun y

namespace RingDeriv

variable {S : Type*} [CommRing S]

lemma ext {D₁ D₂ : RingDeriv S} (h : D₁.toFun = D₂.toFun) : D₁ = D₂ := by
  cases D₁; cases D₂; congr

lemma map_zero (D : RingDeriv S) : D.toFun 0 = 0 := by
  have h := D.map_add 0 0
  rw [add_zero] at h
  exact add_left_cancel (a := D.toFun 0) (by rw [add_zero]; exact h.symm)

lemma map_one (D : RingDeriv S) : D.toFun 1 = 0 := by
  have h := D.map_mul 1 1
  simp only [one_mul, mul_one] at h
  exact add_left_cancel (a := D.toFun 1) (by rw [add_zero]; exact h.symm)

lemma map_neg (D : RingDeriv S) (x : S) : D.toFun (-x) = -D.toFun x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← D.map_add, neg_add_cancel, D.map_zero]

lemma map_sub (D : RingDeriv S) (x y : S) : D.toFun (x - y) = D.toFun x - D.toFun y := by
  rw [sub_eq_add_neg, D.map_add, D.map_neg, ← sub_eq_add_neg]

lemma map_nsmul (D : RingDeriv S) (n : ℕ) (x : S) : D.toFun (n • x) = n • D.toFun x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, D.map_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, D.map_add, ih]

lemma map_zsmul (D : RingDeriv S) (z : ℤ) (x : S) : D.toFun (z • x) = z • D.toFun x := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul]
    exact D.map_nsmul n x
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul, D.map_neg, D.map_nsmul]

lemma map_natCast (D : RingDeriv S) (n : ℕ) : D.toFun (n : S) = 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact D.map_zero
  | succ n ih => rw [Nat.cast_succ, D.map_add, ih, D.map_one, add_zero]

lemma map_natCast_mul (D : RingDeriv S) (n : ℕ) (x : S) :
    D.toFun ((n : S) * x) = (n : S) * D.toFun x := by
  rw [D.map_mul, D.map_natCast, zero_mul, zero_add]

lemma map_pow (D : RingDeriv S) (x : S) : ∀ n : ℕ,
    D.toFun (x ^ (n + 1)) = ((n + 1 : ℕ) : S) * x ^ n * D.toFun x
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, D.map_mul, D.map_pow x n]
    push_cast
    ring

lemma map_pow_zero_of_zero (D : RingDeriv S) {x : S} (hx : D.toFun x = 0) :
    ∀ n : ℕ, D.toFun (x ^ n) = 0
  | 0 => by rw [pow_zero]; exact D.map_one
  | n + 1 => by rw [D.map_pow, hx, mul_zero]

lemma map_sum {ι : Type*} (D : RingDeriv S) (s : Finset ι) (f : ι → S) :
    D.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, D.toFun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, D.map_add, ih]

def toLinearMap (D : RingDeriv S) : S →ₗ[ℤ] S where
  toFun := D.toFun
  map_add' := D.map_add
  map_smul' := fun z x => by simpa using D.map_zsmul z x

lemma end_mul_apply {M : Type*} [AddCommGroup M] [Module ℤ M]
    (F G : Module.End ℤ M) (x : M) : (F * G) x = F (G x) := rfl

lemma iter_eq_pow_linearMap (D : RingDeriv S) : ∀ (n : ℕ) (x : S),
    D.toFun^[n] x = (D.toLinearMap ^ n) x
  | 0, _ => rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply', pow_succ', end_mul_apply]
    exact congrArg D.toFun (D.iter_eq_pow_linearMap n x)

lemma iter_add (D : RingDeriv S) (n : ℕ) (x y : S) :
    D.toFun^[n] (x + y) = D.toFun^[n] x + D.toFun^[n] y := by
  rw [iter_eq_pow_linearMap, iter_eq_pow_linearMap, iter_eq_pow_linearMap, _root_.map_add]

lemma iter_sub (D : RingDeriv S) (n : ℕ) (x y : S) :
    D.toFun^[n] (x - y) = D.toFun^[n] x - D.toFun^[n] y := by
  rw [iter_eq_pow_linearMap, iter_eq_pow_linearMap, iter_eq_pow_linearMap, _root_.map_sub]

lemma iter_zero (D : RingDeriv S) (n : ℕ) : D.toFun^[n] 0 = 0 := by
  rw [iter_eq_pow_linearMap, _root_.map_zero]

lemma iter_zsmul (D : RingDeriv S) (n : ℕ) (z : ℤ) (x : S) :
    D.toFun^[n] (z • x) = z • D.toFun^[n] x := by
  rw [iter_eq_pow_linearMap, iter_eq_pow_linearMap, _root_.map_zsmul]

lemma iter_sum {ι : Type*} (D : RingDeriv S) (n : ℕ) (s : Finset ι) (f : ι → S) :
    D.toFun^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, D.toFun^[n] (f i) := by
  simp only [iter_eq_pow_linearMap, _root_.map_sum]

lemma iter_mul (D : RingDeriv S) : ∀ (n : ℕ) (x y : S),
    D.toFun^[n] (x * y) =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : S) * D.toFun^[j] x * D.toFun^[n - j] y
  | 0, x, y => by simp
  | n + 1, x, y => by
    rw [Function.iterate_succ_apply', D.iter_mul n x y, D.map_sum]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        D.toFun ((Nat.choose n j : S) * D.toFun^[j] x * D.toFun^[n - j] y) =
          (Nat.choose n j : S) * D.toFun^[j + 1] x * D.toFun^[n - j] y +
          (Nat.choose n j : S) * D.toFun^[j] x * D.toFun^[n - j + 1] y := by
      intro j _
      rw [mul_assoc, D.map_natCast_mul, D.map_mul, mul_add]
      simp only [Function.iterate_succ_apply', mul_assoc]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun j => (Nat.choose n j : S) * D.toFun^[j + 1] x * D.toFun^[n - j] y) n]
    rw [Finset.sum_range_succ' (fun j => (Nat.choose n j : S) * D.toFun^[j] x * D.toFun^[n - j + 1] y) n]
    rw [Finset.sum_range_succ (fun j => (Nat.choose (n + 1) j : S) * D.toFun^[j] x * D.toFun^[n + 1 - j] y) (n + 1)]
    rw [Finset.sum_range_succ' (fun j => (Nat.choose (n + 1) j : S) * D.toFun^[j] x * D.toFun^[n + 1 - j] y) n]
    have hmid :
        (∑ j ∈ Finset.range n, (Nat.choose n j : S) * D.toFun^[j + 1] x * D.toFun^[n - j] y) +
        (∑ j ∈ Finset.range n, (Nat.choose n (j + 1) : S) * D.toFun^[j + 1] x * D.toFun^[n - (j + 1) + 1] y) =
        ∑ j ∈ Finset.range n,
          (Nat.choose (n + 1) (j + 1) : S) * D.toFun^[j + 1] x * D.toFun^[n + 1 - (j + 1)] y := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have h1 : n - (j + 1) + 1 = n - j := by omega
      have h2 : n + 1 - (j + 1) = n - j := by omega
      rw [h1, h2, Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hend1 : n - n = 0 := Nat.sub_self n
    have hend2 : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
    have hend3 : n - 0 + 1 = n + 1 := by omega
    have hend4 : n + 1 - 0 = n + 1 := by omega
    simp only [hend1, hend2, hend3, hend4, Nat.choose_self, Nat.choose_zero_right,
      Nat.cast_one, one_mul]
    rw [← hmid]
    ring

def smul (D : RingDeriv S) (g : S) : RingDeriv S where
  toFun x := g * D.toFun x
  map_add x y := by rw [D.map_add, mul_add]
  map_mul x y := by rw [D.map_mul]; ring

def add (D₁ D₂ : RingDeriv S) : RingDeriv S where
  toFun x := D₁.toFun x + D₂.toFun x
  map_add x y := by rw [D₁.map_add, D₂.map_add]; ring
  map_mul x y := by rw [D₁.map_mul, D₂.map_mul]; ring

def sub (D₁ D₂ : RingDeriv S) : RingDeriv S where
  toFun x := D₁.toFun x - D₂.toFun x
  map_add x y := by rw [D₁.map_add, D₂.map_add]; ring
  map_mul x y := by rw [D₁.map_mul, D₂.map_mul]; ring

lemma smul_iter_of_const (D : RingDeriv S) (u : S) (hu : D.toFun u = 0) :
    ∀ (n : ℕ) (x : S), (D.smul u).toFun^[n] x = u ^ n * D.toFun^[n] x
  | 0, x => by simp
  | n + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', D.smul_iter_of_const u hu n x]
    change u * D.toFun (u ^ n * D.toFun^[n] x) = u ^ (n + 1) * D.toFun (D.toFun^[n] x)
    rw [D.map_mul, D.map_pow_zero_of_zero hu n, zero_mul, zero_add]
    ring

def powPrime {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) S] (D : RingDeriv S) : RingDeriv S where
  toFun := D.toFun^[p]
  map_add := D.iter_add p
  map_mul x y := by
    rw [D.iter_mul p x y]
    have hp : p.Prime := Fact.out
    have hrg : Finset.range p = Finset.range (p - 1 + 1) := by
      rw [Nat.sub_add_cancel hp.one_le]
    rw [Finset.sum_range_succ]
    have hhead : ∑ j ∈ Finset.range p,
        (Nat.choose p j : S) * D.toFun^[j] x * D.toFun^[p - j] y =
        x * D.toFun^[p] y := by
      rw [hrg, Finset.sum_range_succ']
      have hmid : ∑ j ∈ Finset.range (p - 1),
          (Nat.choose p (j + 1) : S) * D.toFun^[j + 1] x * D.toFun^[p - (j + 1)] y = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj2 : j + 1 < p := by have := Finset.mem_range.mp hj; omega
        have hdvd : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (Nat.succ_ne_zero j) hj2
        have hcast : (Nat.choose p (j + 1) : S) = 0 := by
          have h0 : (Nat.choose p (j + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          rw [← _root_.map_natCast (algebraMap (ZMod p) S), h0, _root_.map_zero]
        rw [hcast, zero_mul, zero_mul]
      rw [hmid, zero_add]
      simp
    rw [hhead]
    simp [add_comm]

end RingDeriv

/-! ### Section 2: Hochschild's Formula in Characteristic p -/

section Hochschild

variable {S : Type*} [CommRing S]

def polyDeriv (S : Type*) [CommRing S] : RingDeriv (Polynomial S) where
  toFun := Polynomial.derivative
  map_add _ _ := Polynomial.derivative_add
  map_mul _ _ := Polynomial.derivative_mul

lemma polyDeriv_iter_X_pow (S : Type*) [CommRing S] :
    ∀ (k m : ℕ), (polyDeriv S).toFun^[k] (X ^ m : Polynomial S) =
      ((Nat.descFactorial m k : ℕ) : Polynomial S) * X ^ (m - k)
  | 0, m => by simp
  | k + 1, m => by
    rw [Function.iterate_succ_apply', polyDeriv_iter_X_pow S k m]
    change Polynomial.derivative (((Nat.descFactorial m k : ℕ) : Polynomial S) * X ^ (m - k)) = _
    rw [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    cases h : m - k with
    | zero =>
      have hmk : m ≤ k := Nat.sub_eq_zero_iff_le.mp h
      have hdesc : Nat.descFactorial m (k + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h]
    | succ r =>
      have hsub : m - (k + 1) = r := by omega
      have hdesc : Nat.descFactorial m (k + 1) = (m - k) * Nat.descFactorial m k :=
        Nat.descFactorial_succ m k
      rw [hsub, hdesc, h, Nat.cast_mul, Polynomial.C_eq_natCast]
      simp only [Nat.add_sub_cancel]
      ring

lemma polyDeriv_iter_X_pow_coeff_zero (S : Type*) [CommRing S] (k m : ℕ) :
    ((polyDeriv S).toFun^[k] (X ^ m : Polynomial S)).coeff 0 =
      if k = m then (Nat.factorial m : S) else 0 := by
  rw [polyDeriv_iter_X_pow]
  by_cases hkm : k = m
  · subst hkm
    simp [Nat.descFactorial_self]
  · rw [if_neg hkm]
    by_cases hlt : k < m
    · rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), mul_zero]
    · have hgt : m < k := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
      simp

lemma mapCoeffDeriv_add (D : RingDeriv S) (A B : Polynomial S) :
    (A + B).sum (fun k a => Polynomial.monomial k (D.toFun a)) =
      A.sum (fun k a => Polynomial.monomial k (D.toFun a)) +
      B.sum (fun k a => Polynomial.monomial k (D.toFun a)) := by
  rw [Polynomial.sum_add_index]
  · intro k; simp [D.map_zero]
  · intro k a b; simp [D.map_add]

lemma mapCoeffDeriv_monomial (D : RingDeriv S) (k : ℕ) (a : S) :
    (Polynomial.monomial k a).sum (fun i r => Polynomial.monomial i (D.toFun r)) =
      Polynomial.monomial k (D.toFun a) := by
  rw [Polynomial.sum_monomial_index]
  simp [D.map_zero]

def mapCoeffDeriv (D : RingDeriv S) : RingDeriv (Polynomial S) where
  toFun P := P.sum (fun k a => Polynomial.monomial k (D.toFun a))
  map_add := mapCoeffDeriv_add D
  map_mul P Q := by
    refine Polynomial.induction_on' P ?_ ?_
    · intro P₁ P₂ h₁ h₂
      rw [add_mul, mapCoeffDeriv_add, h₁, h₂, mapCoeffDeriv_add]
      ring
    · intro m a
      refine Polynomial.induction_on' Q ?_ ?_
      · intro Q₁ Q₂ h₁ h₂
        rw [mul_add, mapCoeffDeriv_add, h₁, h₂, mapCoeffDeriv_add]
        ring
      · intro n b
        rw [Polynomial.monomial_mul_monomial, mapCoeffDeriv_monomial, mapCoeffDeriv_monomial,
          mapCoeffDeriv_monomial, D.map_mul, map_add,
          Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]

def liftDeriv (D : RingDeriv S) : RingDeriv (Polynomial S) :=
  (mapCoeffDeriv D).add (polyDeriv S)

lemma liftDeriv_C (D : RingDeriv S) (a : S) :
    (liftDeriv D).toFun (C a) = C (D.toFun a) := by
  change (C a).sum (fun k r => Polynomial.monomial k (D.toFun r)) + Polynomial.derivative (C a) = C (D.toFun a)
  rw [Polynomial.derivative_C, add_zero, ← Polynomial.monomial_zero_left,
    mapCoeffDeriv_monomial, Polynomial.monomial_zero_left]

lemma liftDeriv_iter_C (D : RingDeriv S) (a : S) :
    ∀ n : ℕ, (liftDeriv D).toFun^[n] (C a) = C (D.toFun^[n] a)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', liftDeriv_iter_C D a n, liftDeriv_C,
      Function.iterate_succ_apply']

lemma liftDeriv_X_pow (D : RingDeriv S) (m : ℕ) :
    (liftDeriv D).toFun (X ^ m : Polynomial S) = (polyDeriv S).toFun (X ^ m) := by
  change (X ^ m : Polynomial S).sum (fun k r => Polynomial.monomial k (D.toFun r)) +
    Polynomial.derivative (X ^ m) = Polynomial.derivative (X ^ m)
  rw [Polynomial.X_pow_eq_monomial, mapCoeffDeriv_monomial, D.map_one, map_zero, zero_add]

lemma liftDeriv_X (D : RingDeriv S) :
    (liftDeriv D).toFun (X : Polynomial S) = 1 := by
  rw [← pow_one (X : Polynomial S), liftDeriv_X_pow, pow_one]
  exact Polynomial.derivative_X

lemma liftDeriv_iter_X_pow (D : RingDeriv S) :
    ∀ (k m : ℕ), (liftDeriv D).toFun^[k] (X ^ m : Polynomial S) =
      (polyDeriv S).toFun^[k] (X ^ m)
  | 0, _ => rfl
  | k + 1, m => by
    rw [Function.iterate_succ_apply', liftDeriv_iter_X_pow D k m, polyDeriv_iter_X_pow]
    rw [Function.iterate_succ_apply', polyDeriv_iter_X_pow]
    rw [(liftDeriv D).map_natCast_mul, (polyDeriv S).map_natCast_mul, liftDeriv_X_pow]

lemma liftDeriv_smul_iter_C (D : RingDeriv S) (g a : S) :
    ∀ n : ℕ, ((liftDeriv D).smul (C g)).toFun^[n] (C a) = C ((D.smul g).toFun^[n] a)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', liftDeriv_smul_iter_C D g a n]
    change C g * (liftDeriv D).toFun (C ((D.smul g).toFun^[n] a)) =
      C (g * D.toFun ((D.smul g).toFun^[n] a))
    rw [liftDeriv_C, map_mul]

lemma liftDeriv_smul_iter_expand (D : RingDeriv S) (g : S) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ c : ℕ → S, c n = g ^ n ∧
        ∀ P : Polynomial S,
          ((liftDeriv D).smul (C g)).toFun^[n] P =
            ∑ k ∈ Finset.Icc 1 n, C (c k) * (liftDeriv D).toFun^[k] P
  | 0, h => absurd h (by omega)
  | 1, _ => by
    refine ⟨fun _ => g, by simp, fun P => ?_⟩
    simp [RingDeriv.smul]
  | n + 1, _ => by
    cases n with
    | zero =>
      refine ⟨fun _ => g, by simp, fun P => ?_⟩
      simp [RingDeriv.smul]
    | succ m =>
      obtain ⟨c, hcn, hc⟩ := liftDeriv_smul_iter_expand D g (m + 1) (by omega)
      let c' : ℕ → S := fun k =>
        (if k ≤ m + 1 then g * D.toFun (c k) else 0) +
        (if 2 ≤ k then g * c (k - 1) else 0)
      refine ⟨c', ?_, ?_⟩
      · simp [c', hcn, pow_succ']
      · intro P
        rw [Function.iterate_succ_apply', hc P]
        change C g * (liftDeriv D).toFun (∑ k ∈ Finset.Icc 1 (m + 1), C (c k) * (liftDeriv D).toFun^[k] P) = _
        rw [(liftDeriv D).map_sum, Finset.mul_sum]
        have hterm : ∀ k ∈ Finset.Icc 1 (m + 1),
            C g * (liftDeriv D).toFun (C (c k) * (liftDeriv D).toFun^[k] P) =
              C (g * D.toFun (c k)) * (liftDeriv D).toFun^[k] P +
              C (g * c k) * (liftDeriv D).toFun^[k + 1] P := by
          intro k _
          rw [(liftDeriv D).map_mul, liftDeriv_C, mul_add]
          simp only [Function.iterate_succ_apply', map_mul]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have h1 : ∑ k ∈ Finset.Icc 1 (m + 1), C (g * D.toFun (c k)) * (liftDeriv D).toFun^[k] P =
            ∑ k ∈ Finset.Icc 1 (m + 2),
              C (if k ≤ m + 1 then g * D.toFun (c k) else 0) * (liftDeriv D).toFun^[k] P := by
          rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp)]
          simp only [show ¬(m + 2 ≤ m + 1) by omega, ↓reduceIte, map_zero, zero_mul, zero_add]
          apply Finset.sum_congr rfl
          intro k hk
          have hkle : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
          simp [hkle]
        have h2 : ∑ k ∈ Finset.Icc 1 (m + 1), C (g * c k) * (liftDeriv D).toFun^[k + 1] P =
            ∑ k ∈ Finset.Icc 1 (m + 2),
              C (if 2 ≤ k then g * c (k - 1) else 0) * (liftDeriv D).toFun^[k] P := by
          rw [show Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp)]
          simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, map_zero, zero_mul, zero_add]
          refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          · intro k₁ _ k₂ _ h; omega
          · intro k hk; refine ⟨k - 1, ?_, ?_⟩
            · simp only [Finset.mem_Icc] at hk ⊢; omega
            · simp only [Finset.mem_Icc] at hk; omega
          · intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            simp [show 2 ≤ k + 1 by omega]
        rw [h1, h2, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp only [c', map_add, add_mul]

/-- Hochschild's formula in characteristic p:
    (g D)^p(a) = g^p D^p(a) + (g D)^(p-1)(g) D(a). -/
theorem hochschild_formula {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) S]
    (D : RingDeriv S) (g a : S) :
    (D.smul g).toFun^[p] a =
      g ^ p * D.toFun^[p] a + (D.smul g).toFun^[p - 1] g * D.toFun a := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let D' : RingDeriv (Polynomial S) := liftDeriv D
  let δ' : RingDeriv (Polynomial S) := D'.smul (C g)
  obtain ⟨c, hcp, hc⟩ := liftDeriv_smul_iter_expand D g p (by omega)
  have hD'kX : ∀ k : ℕ, 2 ≤ k → D'.toFun^[k] X = 0 := by
    intro k hk2
    have h1 := liftDeriv_iter_X_pow D k 1
    rw [pow_one] at h1
    change (liftDeriv D).toFun^[k] X = 0
    rw [h1, ← pow_one (X : Polynomial S), polyDeriv_iter_X_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
  have hc1 : c 1 = (D.smul g).toFun^[p - 1] g := by
    have hX := hc X
    have hLHS : δ'.toFun^[p] X = C ((D.smul g).toFun^[p - 1] g) := by
      have hp_eq : δ'.toFun^[p] X = δ'.toFun^[(p - 1) + 1] X := by
        rw [Nat.sub_add_cancel hp.one_le]
      rw [hp_eq, Function.iterate_succ_apply]
      have hδX : δ'.toFun X = C g := by
        change C g * (liftDeriv D).toFun X = C g
        rw [liftDeriv_X, mul_one]
      rw [hδX]
      exact liftDeriv_smul_iter_C D g g (p - 1)
    have hRHS : (∑ k ∈ Finset.Icc 1 p, C (c k) * D'.toFun^[k] X) = C (c 1) := by
      rw [show Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      have h1 : D'.toFun^[1] X = 1 := by
        rw [Function.iterate_one]
        exact liftDeriv_X D
      have hrest : ∑ k ∈ Finset.Icc 2 p, C (c k) * D'.toFun^[k] X = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [hD'kX k (Finset.mem_Icc.mp hk).1, mul_zero]
      rw [h1, mul_one, hrest, add_zero]
    rw [hLHS, hRHS] at hX
    exact (Polynomial.C_injective hX).symm
  let E : RingDeriv (Polynomial S) :=
    ((δ'.powPrime (p := p)).sub ((D'.powPrime (p := p)).smul (C (g ^ p)))).sub (D'.smul (C (c 1)))
  have hE_eq : ∀ P : Polynomial S,
      E.toFun P = ∑ k ∈ Finset.Icc 2 (p - 1), C (c k) * D'.toFun^[k] P := by
    intro P
    change δ'.toFun^[p] P - C (g ^ p) * D'.toFun^[p] P - C (c 1) * D'.toFun P = _
    rw [hc P]
    rw [show Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    rw [show Finset.Icc 2 p = insert p (Finset.Icc 2 (p - 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp; omega)]
    rw [hcp]
    simp only [Function.iterate_one]
    ring
  have hEX : E.toFun X = 0 := by
    rw [hE_eq X]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hD'kX k (Finset.mem_Icc.mp hk).1, mul_zero]
  have hEXpow : ∀ m : ℕ, E.toFun (X ^ m) = 0 := E.map_pow_zero_of_zero hEX
  have hcm : ∀ m ∈ Finset.Icc 2 (p - 1), c m = 0 := by
    intro m hm
    have hm_lt : m < p := by have := (Finset.mem_Icc.mp hm).2; omega
    have h0 : (E.toFun (X ^ m)).coeff 0 = 0 := by rw [hEXpow m, Polynomial.coeff_zero]
    rw [hE_eq (X ^ m), Polynomial.finsetSum_coeff] at h0
    have hsum : (∑ k ∈ Finset.Icc 2 (p - 1), (C (c k) * D'.toFun^[k] (X ^ m)).coeff 0) =
        c m * (Nat.factorial m : S) := by
      have hterm : ∀ k ∈ Finset.Icc 2 (p - 1),
          (C (c k) * D'.toFun^[k] (X ^ m)).coeff 0 =
            if k = m then c m * (Nat.factorial m : S) else 0 := by
        intro k _
        rw [Polynomial.coeff_C_mul, liftDeriv_iter_X_pow, polyDeriv_iter_X_pow_coeff_zero]
        split_ifs with hkm
        · subst hkm; rfl
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ m]
      simp [hm]
    rw [hsum] at h0
    have hndvd : ¬ p ∣ Nat.factorial m := by
      rw [hp.dvd_factorial]
      omega
    have hne : (Nat.factorial m : ZMod p) ≠ 0 := by
      intro hzero
      exact hndvd ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
    have hinv : (Nat.factorial m : ZMod p) * (Nat.factorial m : ZMod p)⁻¹ = 1 :=
      mul_inv_cancel₀ hne
    have hmul := congrArg (fun x => x * algebraMap (ZMod p) S (Nat.factorial m : ZMod p)⁻¹) h0
    simp only [zero_mul] at hmul
    rw [mul_assoc, ← map_natCast (algebraMap (ZMod p) S), ← map_mul, hinv, map_one, mul_one] at hmul
    exact hmul
  have hEC : E.toFun (C a) = 0 := by
    rw [hE_eq (C a)]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hcm k hk, map_zero, zero_mul]
  change δ'.toFun^[p] (C a) - C (g ^ p) * D'.toFun^[p] (C a) - C (c 1) * D'.toFun (C a) = 0 at hEC
  rw [liftDeriv_smul_iter_C, liftDeriv_iter_C, liftDeriv_C, hc1] at hEC
  have hsub : C ((D.smul g).toFun^[p] a - g ^ p * D.toFun^[p] a - (D.smul g).toFun^[p - 1] g * D.toFun a) = 0 := by
    simpa [map_sub, map_mul] using hEC
  have hzero : (D.smul g).toFun^[p] a - g ^ p * D.toFun^[p] a - (D.smul g).toFun^[p - 1] g * D.toFun a = 0 :=
    Polynomial.C_injective (by rw [hsub, map_zero])
  exact sub_eq_zero.mp (by rw [sub_sub] at hzero; exact hzero)

end Hochschild

/-! ### Section 3: Base Case in F_p[t] for Odd Primes p -/

section BasePoly

def cInt (p : ℕ) : ℤ := (-1 : ℤ) ^ ((p - 1) / 2) * (((p + 1) / 2 : ℕ) : ℤ)

lemma two_mul_cInt_mod (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) * (cInt p : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  obtain ⟨q, hq⟩ := hp.odd_of_ne_two hp2
  have hmul : 2 * ((p + 1) / 2) = p + 1 := by omega
  have hcast : ((2 * ((p + 1) / 2) : ℕ) : ZMod p) = 1 := by
    rw [hmul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  simp only [cInt, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  calc (2 : ZMod p) * ((-1 : ZMod p) ^ ((p - 1) / 2) * (((p + 1) / 2 : ℕ) : ZMod p))
      = (-1 : ZMod p) ^ ((p - 1) / 2) * ((2 * ((p + 1) / 2) : ℕ) : ZMod p) := by push_cast; ring
    _ = (-1 : ZMod p) ^ ((p - 1) / 2) := by rw [hcast, mul_one]

lemma cInt_coprime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    IsCoprime (cInt p) (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (cInt p : ZMod p) ≠ 0 := by
    intro h0
    have h1 := two_mul_cInt_mod p hp hp2
    rw [h0, mul_zero] at h1
    have h2 : (-1 : ZMod p) ^ ((p - 1) / 2) ≠ 0 := pow_ne_zero _ (by simp)
    exact h2 h1.symm
  have hndvd : ¬ (p : ℤ) ∣ cInt p := by
    intro hdvd
    exact hne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd)
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact (hprime.coprime_iff_not_dvd.mpr hndvd).symm

lemma choose_p_sub_two_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ m : ℕ, m ≤ p - 2 →
      (Nat.choose (p - 2) m : ZMod p) = (-1 : ZMod p) ^ m * ((m + 1 : ℕ) : ZMod p)
  | 0, _ => by simp
  | m + 1, hm => by
    have hp : p.Prime := Fact.out
    have ih := choose_p_sub_two_zmod p hp2 m (by omega)
    have hstep' : (m + 1) * Nat.choose (p - 2) (m + 1) = (p - 2 - m) * Nat.choose (p - 2) m := by
      have h1 := Nat.choose_succ_right_eq (p - 2) m
      linarith
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hstep'
    push_cast at hcast
    have hpm : ((p - 2 - m : ℕ) : ZMod p) = -((m + 2 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show p - 2 - m + (m + 2) = p by omega, ZMod.natCast_self]
    rw [hpm, ih] at hcast
    have hm1_lt : m + 1 < p := by omega
    have hm1_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have := Nat.le_of_dvd (Nat.succ_pos m) hdvd
      omega
    have hrhs : -((m + 2 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ m * ((m + 1 : ℕ) : ZMod p)) =
        ((m + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (m + 1) * ((m + 2 : ℕ) : ZMod p)) := by
      rw [pow_succ]; ring
    rw [hrhs] at hcast
    have hcast' : ((m + 1 : ℕ) : ZMod p) * (Nat.choose (p - 2) (m + 1) : ZMod p) =
        ((m + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (m + 1) * ((m + 2 : ℕ) : ZMod p)) := by
      simpa using hcast
    exact mul_left_cancel₀ hm1_ne hcast'

lemma polyDeriv_iter_p_eq_zero (p : ℕ) [Fact p.Prime] (P : Polynomial (ZMod p)) :
    (polyDeriv (ZMod p)).toFun^[p] P = 0 := by
  have hp : p.Prime := Fact.out
  refine Polynomial.induction_on' P ?_ ?_
  · intro P₁ P₂ h₁ h₂
    rw [(polyDeriv (ZMod p)).iter_add, h₁, h₂, add_zero]
  · intro m a
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hC : ∀ n : ℕ, (polyDeriv (ZMod p)).toFun^[n] (C a * X ^ m) =
        C a * (polyDeriv (ZMod p)).toFun^[n] (X ^ m) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        change Polynomial.derivative (C a * _) = C a * Polynomial.derivative _
        rw [Polynomial.derivative_C_mul]
    rw [hC, polyDeriv_iter_X_pow]
    have hdvd : p ∣ Nat.descFactorial m p := by
      have h1 : Nat.factorial p ∣ Nat.descFactorial m p := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact dvd_mul_right _ _
      exact dvd_trans (Nat.dvd_factorial hp.pos (le_refl p)) h1
    have h0 : ((Nat.descFactorial m p : ℕ) : Polynomial (ZMod p)) = 0 := by
      rw [← Polynomial.C_eq_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, map_zero]
    rw [h0, zero_mul, mul_zero]

lemma polyDeriv_iter_p_sub_one_base (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (polyDeriv (ZMod p)).toFun^[p - 1] ((1 + X ^ 2 : Polynomial (ZMod p)) ^ (p - 2)) =
      C (-(cInt p : ZMod p)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨q, hq⟩ := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [add_pow]
  rw [(polyDeriv (ZMod p)).iter_sum]
  have hterm : ∀ m ∈ Finset.range (p - 2 + 1),
      (polyDeriv (ZMod p)).toFun^[p - 1] (1 ^ m * (X ^ 2) ^ (p - 2 - m) * (Nat.choose (p - 2) m : Polynomial (ZMod p))) =
      if m = (p - 3) / 2 then C (-(cInt p : ZMod p)) else 0 := by
    intro m hm
    have hmle : m ≤ p - 2 := by have := Finset.mem_range.mp hm; omega
    set k := p - 2 - m
    have hkle : k ≤ p - 2 := by omega
    have hpow : (1 : Polynomial (ZMod p)) ^ m * (X ^ 2) ^ k * (Nat.choose (p - 2) m : Polynomial (ZMod p)) =
        C (Nat.choose (p - 2) m : ZMod p) * X ^ (2 * k) := by
      rw [one_pow, one_mul, ← pow_mul, Polynomial.C_eq_natCast, mul_comm]
    rw [hpow]
    have hC : ∀ n : ℕ, (polyDeriv (ZMod p)).toFun^[n] (C (Nat.choose (p - 2) m : ZMod p) * X ^ (2 * k)) =
        C (Nat.choose (p - 2) m : ZMod p) * (polyDeriv (ZMod p)).toFun^[n] (X ^ (2 * k)) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        change Polynomial.derivative (C _ * _) = C _ * Polynomial.derivative _
        rw [Polynomial.derivative_C_mul]
    rw [hC, polyDeriv_iter_X_pow]
    by_cases hmeq : m = (p - 3) / 2
    · rw [if_pos hmeq]
      have hk_eq : k = (p - 1) / 2 := by omega
      have h2k : 2 * k = p - 1 := by omega
      rw [h2k, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self, ← Polynomial.C_eq_natCast,
        ← map_mul, ZMod.wilsons_lemma p]
      have hsym : Nat.choose (p - 2) m = Nat.choose (p - 2) ((p - 1) / 2) := by
        rw [← Nat.choose_symm hmle]
        congr 1
      rw [hsym, choose_p_sub_two_zmod p hp2 ((p - 1) / 2) (by omega)]
      congr 1
      have hc : (cInt p : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) * ((((p - 1) / 2 + 1 : ℕ) : ZMod p)) := by
        simp only [cInt, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
        congr 2
        omega
      rw [hc]
      ring
    · rw [if_neg hmeq]
      have h2k_ne : 2 * k ≠ p - 1 := by omega
      by_cases hlt : 2 * k < p - 1
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        simp
      · have hdvd' : p ∣ Nat.descFactorial (2 * k) (p - 1) := by
          rw [Nat.descFactorial_eq_prod_range]
          have hmem : 2 * k - p ∈ Finset.range (p - 1) := by
            simp only [Finset.mem_range]; omega
          have h1 := Finset.dvd_prod_of_mem (fun i => 2 * k - i) hmem
          have h2 : 2 * k - (2 * k - p) = p := by omega
          rwa [h2] at h1
        have h0 : ((Nat.descFactorial (2 * k) (p - 1) : ℕ) : Polynomial (ZMod p)) = 0 := by
          rw [← Polynomial.C_eq_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd', map_zero]
        rw [h0, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ ((p - 3) / 2)]
  simp only [Finset.mem_range, show (p - 3) / 2 < p - 2 + 1 by omega, ↓reduceIte]

theorem base_poly_mod_p (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    let Dp : RingDeriv (Polynomial (ZMod p)) := (polyDeriv (ZMod p)).smul ((1 + X ^ 2) ^ 2)
    Dp.toFun^[p] X = C (cInt p : ZMod p) * (1 + X ^ 2) ^ p * Dp.toFun X := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  intro Dp
  set q : Polynomial (ZMod p) := 1 + X ^ 2
  set g : Polynomial (ZMod p) := q ^ (p - 2)
  have hgf : g * q ^ 2 = q ^ p := by
    rw [← pow_add, show p - 2 + 2 = p by omega]
  have hsmul_eq : Dp.smul g = (polyDeriv (ZMod p)).smul (q ^ p) := by
    apply RingDeriv.ext
    funext P
    change g * (q ^ 2 * (polyDeriv (ZMod p)).toFun P) = q ^ p * (polyDeriv (ZMod p)).toFun P
    rw [← mul_assoc, hgf]
  have hconst : (polyDeriv (ZMod p)).toFun (q ^ p) = 0 := by
    have hqp' : q ^ p = q ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_le]
    rw [hqp', (polyDeriv (ZMod p)).map_pow, Nat.sub_add_cancel hp.one_le]
    have h0 : ((p : ℕ) : Polynomial (ZMod p)) = 0 := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
    rw [h0, zero_mul, zero_mul]
  have hhoch := hochschild_formula (p := p) Dp g X
  rw [hsmul_eq] at hhoch
  rw [(polyDeriv (ZMod p)).smul_iter_of_const (q ^ p) hconst p X,
    polyDeriv_iter_p_eq_zero p X, mul_zero] at hhoch
  rw [(polyDeriv (ZMod p)).smul_iter_of_const (q ^ p) hconst (p - 1) g,
    polyDeriv_iter_p_sub_one_base p hp2] at hhoch
  have hgp : g ^ p = q ^ (p * (p - 2)) := by
    dsimp only [g]
    rw [← pow_mul, mul_comm]
  have hqp : (q ^ p) ^ (p - 1) = q ^ (p * (p - 2)) * q ^ p := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have : p - 2 + 1 = p - 1 := by omega
    calc p * (p - 1) = p * (p - 2 + 1) := by rw [this]
      _ = p * (p - 2) + p := by ring
  rw [hgp, hqp] at hhoch
  have hfac : q ^ (p * (p - 2)) * (Dp.toFun^[p] X - C (cInt p : ZMod p) * q ^ p * Dp.toFun X) = 0 := by
    have h1 : q ^ (p * (p - 2)) * Dp.toFun^[p] X +
        q ^ (p * (p - 2)) * q ^ p * C (-(cInt p : ZMod p)) * Dp.toFun X = 0 := hhoch.symm
    rw [map_neg] at h1
    linear_combination h1
  have hq_ne : q ≠ 0 := by
    intro h0
    have := congrArg (fun P : Polynomial (ZMod p) => P.coeff 0) h0
    simp [q] at this
  have hdiff : Dp.toFun^[p] X - C (cInt p : ZMod p) * q ^ p * Dp.toFun X = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hq_ne)
  exact sub_eq_zero.mp hdiff

end BasePoly

/-! ### Section 4: The Quadratic Extension R = S[y, t] / (t^2 - y^2 + 1) -/

structure QuadPoly (S : Type*) [CommRing S] where
  re : Polynomial S
  im : Polynomial S

namespace QuadPoly

variable {S : Type*} [CommRing S]

lemma ext {x y : QuadPoly S} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

instance : Zero (QuadPoly S) := ⟨⟨0, 0⟩⟩
instance : One (QuadPoly S) := ⟨⟨1, 0⟩⟩
instance : Add (QuadPoly S) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QuadPoly S) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (QuadPoly S) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (QuadPoly S) :=
  ⟨fun x y => ⟨x.re * y.re + x.im * y.im * (X ^ 2 - 1), x.re * y.im + x.im * y.re⟩⟩
instance : SMul ℕ (QuadPoly S) := ⟨fun n x => ⟨n • x.re, n • x.im⟩⟩
instance : SMul ℤ (QuadPoly S) := ⟨fun z x => ⟨z • x.re, z • x.im⟩⟩
instance : NatCast (QuadPoly S) := ⟨fun n => ⟨(n : Polynomial S), 0⟩⟩
instance : IntCast (QuadPoly S) := ⟨fun z => ⟨(z : Polynomial S), 0⟩⟩

@[simp] lemma zero_re : (0 : QuadPoly S).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadPoly S).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadPoly S).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadPoly S).im = 0 := rfl
@[simp] lemma add_re (x y : QuadPoly S) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QuadPoly S) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QuadPoly S) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QuadPoly S) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QuadPoly S) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QuadPoly S) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QuadPoly S) :
    (x * y).re = x.re * y.re + x.im * y.im * (X ^ 2 - 1) := rfl
@[simp] lemma mul_im (x y : QuadPoly S) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma nsmul_re (n : ℕ) (x : QuadPoly S) : (n • x).re = n • x.re := rfl
@[simp] lemma nsmul_im (n : ℕ) (x : QuadPoly S) : (n • x).im = n • x.im := rfl
@[simp] lemma zsmul_re (z : ℤ) (x : QuadPoly S) : (z • x).re = z • x.re := rfl
@[simp] lemma zsmul_im (z : ℤ) (x : QuadPoly S) : (z • x).im = z • x.im := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QuadPoly S).re = (n : Polynomial S) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QuadPoly S).im = 0 := rfl
@[simp] lemma intCast_re (z : ℤ) : (z : QuadPoly S).re = (z : Polynomial S) := rfl
@[simp] lemma intCast_im (z : ℤ) : (z : QuadPoly S).im = 0 := rfl

instance : CommRing (QuadPoly S) where
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero a := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' a := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := ext (by simp [add_smul]) (by simp [add_smul])
  zsmul_neg' n a := ext
    (by simp only [zsmul_re, neg_re, zsmul_eq_mul]; push_cast; ring)
    (by simp only [zsmul_im, neg_im, zsmul_eq_mul]; push_cast; ring)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := ext (by simp only [mul_re, mul_im]; ring) (by simp only [mul_re, mul_im]; ring)
  one_mul a := ext (by simp) (by simp)
  mul_one a := ext (by simp) (by simp)
  left_distrib a b c := ext (by simp only [add_re, add_im, mul_re]; ring)
    (by simp only [add_re, add_im, mul_im]; ring)
  right_distrib a b c := ext (by simp only [add_re, add_im, mul_re]; ring)
    (by simp only [add_re, add_im, mul_im]; ring)
  zero_mul a := ext (by simp) (by simp)
  mul_zero a := ext (by simp) (by simp)
  mul_comm a b := ext (by simp only [mul_re]; ring) (by simp only [mul_im]; ring)
  natCast_zero := ext (by simp) rfl
  natCast_succ n := ext (by simp) (by simp)
  intCast_ofNat n := ext (by simp) rfl
  intCast_negSucc n := ext (by simp) (by simp)

def ofPoly : Polynomial S →+* QuadPoly S where
  toFun P := ⟨P, 0⟩
  map_one' := rfl
  map_mul' P Q := ext (by simp) (by simp)
  map_zero' := rfl
  map_add' P Q := ext (by simp) (by simp)

def Y : QuadPoly S := ⟨X, 0⟩
def T : QuadPoly S := ⟨0, 1⟩

lemma Y_pow (k : ℕ) : (Y : QuadPoly S) ^ k = ⟨X ^ k, 0⟩ := by
  change (ofPoly X) ^ k = ofPoly (X ^ k)
  rw [map_pow]

lemma T_sq : (T : QuadPoly S) ^ 2 = Y ^ 2 - 1 := by
  apply ext <;> simp [T, Y, sq]

lemma eq_ofPoly_add_ofPoly_mul_T (x : QuadPoly S) :
    x = ofPoly x.re + ofPoly x.im * T := by
  apply ext <;> simp [ofPoly, T]

def D (S : Type*) [CommRing S] : RingDeriv (QuadPoly S) where
  toFun x :=
    ⟨X ^ 3 * (X ^ 2 - 1) * Polynomial.derivative x.im + X ^ 4 * x.im,
     X ^ 3 * Polynomial.derivative x.re⟩
  map_add x y := by
    apply ext
    · simp only [add_re, add_im, Polynomial.derivative_add]; ring
    · simp only [add_re, add_im, Polynomial.derivative_add]; ring
  map_mul x y := by
    apply ext
    · simp only [mul_re, mul_im, add_re, Polynomial.derivative_add, Polynomial.derivative_mul]
      ring
    · simp only [mul_re, mul_im, add_im, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
        Polynomial.C_eq_natCast]
      push_cast
      ring

lemma D_Y : (D S).toFun Y = Y ^ 3 * T := by
  rw [Y_pow]
  apply ext <;> simp [D, Y, T]

lemma D_T : (D S).toFun T = Y ^ 4 := by
  rw [Y_pow]
  apply ext <;> simp [D, T]

lemma D_Y_pow (k : ℕ) : (D S).toFun (Y ^ k) = ⟨0, (k : Polynomial S) * X ^ (k + 2)⟩ := by
  rw [Y_pow]
  apply ext
  · simp [D]
  · simp only [D, Polynomial.derivative_X_pow]
    cases k with
    | zero => simp
    | succ k =>
      have : X ^ 3 * ((↑(k + 1) : Polynomial S) * X ^ k) = (↑(k + 1) : Polynomial S) * X ^ (k + 1 + 2) := by
        rw [← mul_assoc, mul_comm (X ^ 3), mul_assoc, ← pow_add]
        congr 2; omega
      simpa [Polynomial.C_eq_natCast] using this

lemma D2_Y_pow (k : ℕ) :
    (D ℤ).toFun ((D ℤ).toFun (Y ^ k)) =
      ((k : ℤ) * (k + 3)) • (Y : QuadPoly ℤ) ^ (k + 6) -
      ((k : ℤ) * (k + 2)) • (Y : QuadPoly ℤ) ^ (k + 4) := by
  rw [D_Y_pow]
  apply ext
  · simp only [D, sub_re, zsmul_re, Y_pow]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Polynomial.C_eq_natCast, zsmul_eq_mul]
    have h1 : (X : Polynomial ℤ) ^ 3 * X ^ 2 * X ^ (k + 1) = X ^ (k + 6) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2 : (X : Polynomial ℤ) ^ 3 * X ^ (k + 1) = X ^ (k + 4) := by
      rw [← pow_add]; congr 1; omega
    have h3 : (X : Polynomial ℤ) ^ 4 * X ^ (k + 2) = X ^ (k + 6) := by
      rw [← pow_add]; congr 1; omega
    calc X ^ 3 * (X ^ 2 - 1) * ((k : Polynomial ℤ) * (((k + 2 : ℕ) : Polynomial ℤ) * X ^ (k + 1))) +
          X ^ 4 * ((k : Polynomial ℤ) * X ^ (k + 2))
        = (k : Polynomial ℤ) * ((k + 2 : ℕ) : Polynomial ℤ) * (X ^ 3 * X ^ 2 * X ^ (k + 1) - X ^ 3 * X ^ (k + 1)) +
          (k : Polynomial ℤ) * (X ^ 4 * X ^ (k + 2)) := by ring
      _ = (k : Polynomial ℤ) * ((k + 2 : ℕ) : Polynomial ℤ) * (X ^ (k + 6) - X ^ (k + 4)) +
          (k : Polynomial ℤ) * X ^ (k + 6) := by rw [h1, h2, h3]
      _ = (((k : ℤ) * (k + 3) : ℤ) : Polynomial ℤ) * X ^ (k + 6) -
          (((k : ℤ) * (k + 2) : ℤ) : Polynomial ℤ) * X ^ (k + 4) := by push_cast; ring
  · simp only [D, sub_im, zsmul_im, Y_pow, smul_zero, sub_self, Polynomial.derivative_zero, mul_zero]

/-- Evaluation at (y = 1, t = 0) as a ring homomorphism QuadPoly ℤ →+* ℤ. -/
def ev1 : QuadPoly ℤ →+* ℤ where
  toFun x := x.re.eval 1
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

lemma ev1_Y : ev1 Y = 1 := by simp [ev1, Y]

lemma ev1_iter_D_Y_pow : ∀ (n k : ℕ),
    ev1 ((D ℤ).toFun^[2 * n] (Y ^ k)) = OMA.S_oeis_a281184.A n k
  | 0, k => by simp [ev1, Y_pow, OMA.S_oeis_a281184.A]
  | n + 1, k => by
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2, Function.iterate_add_apply]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [D2_Y_pow, (D ℤ).iter_sub, (D ℤ).iter_zsmul, (D ℤ).iter_zsmul,
      map_sub, map_zsmul, map_zsmul, ev1_iter_D_Y_pow n (k + 6), ev1_iter_D_Y_pow n (k + 4)]
    simp [OMA.S_oeis_a281184.A]

/-- Reduction modulo m : QuadPoly ℤ →+* QuadPoly (ZMod m). -/
def red (m : ℕ) : QuadPoly ℤ →+* QuadPoly (ZMod m) where
  toFun x := ⟨x.re.map (Int.castRingHom (ZMod m)), x.im.map (Int.castRingHom (ZMod m))⟩
  map_one' := by apply ext <;> simp
  map_mul' x y := by
    apply ext <;> simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow]
  map_zero' := by apply ext <;> simp
  map_add' x y := by apply ext <;> simp [Polynomial.map_add]

lemma red_D (m : ℕ) (x : QuadPoly ℤ) :
    red m ((D ℤ).toFun x) = (D (ZMod m)).toFun (red m x) := by
  apply ext
  · simp [red, D, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.derivative_map]
  · simp [red, D, Polynomial.map_mul, Polynomial.map_pow, Polynomial.derivative_map]

lemma red_iter_D (m : ℕ) : ∀ (n : ℕ) (x : QuadPoly ℤ),
    red m ((D ℤ).toFun^[n] x) = (D (ZMod m)).toFun^[n] (red m x)
  | 0, _ => rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', red_D, red_iter_D m n x]

lemma red_Y (m : ℕ) : red m Y = Y := by
  apply ext <;> simp [red, Y]

lemma poly_map_zmod_eq_zero_iff (m : ℕ) (P : Polynomial ℤ) :
    P.map (Int.castRingHom (ZMod m)) = 0 ↔ ∃ Q : Polynomial ℤ, P = (m : ℤ) • Q := by
  constructor
  · intro h
    let Q : Polynomial ℤ := ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k / (m : ℤ))
    refine ⟨Q, ?_⟩
    ext k
    have hk := congrArg (fun R : Polynomial (ZMod m) => R.coeff k) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at hk
    have hdvd : (m : ℤ) ∣ P.coeff k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hk
    rw [Polynomial.coeff_smul, smul_eq_mul]
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' _ k]
    by_cases hmem : k ∈ P.support
    · rw [if_pos hmem, Int.mul_ediv_cancel' hdvd]
    · rw [if_neg hmem, mul_zero]
      exact Polynomial.notMem_support_iff.mp hmem
  · rintro ⟨Q, rfl⟩
    ext k
    simp only [Polynomial.coeff_map, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero,
      eq_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

lemma red_eq_zero_iff (m : ℕ) (x : QuadPoly ℤ) :
    red m x = 0 ↔ ∃ w : QuadPoly ℤ, x = (m : ℤ) • w := by
  constructor
  · intro h
    have hre : x.re.map (Int.castRingHom (ZMod m)) = 0 := congrArg QuadPoly.re h
    have him : x.im.map (Int.castRingHom (ZMod m)) = 0 := congrArg QuadPoly.im h
    obtain ⟨qre, hqre⟩ := (poly_map_zmod_eq_zero_iff m x.re).mp hre
    obtain ⟨qim, hqim⟩ := (poly_map_zmod_eq_zero_iff m x.im).mp him
    exact ⟨⟨qre, qim⟩, ext hqre hqim⟩
  · rintro ⟨w, rfl⟩
    apply ext
    · exact (poly_map_zmod_eq_zero_iff m ((m : ℤ) • w.re)).mpr ⟨w.re, rfl⟩
    · exact (poly_map_zmod_eq_zero_iff m ((m : ℤ) • w.im)).mpr ⟨w.im, rfl⟩

lemma int_torsion_free (m : ℤ) (x : QuadPoly ℤ) (hm : m ≠ 0) (hx : m • x = 0) : x = 0 := by
  apply ext
  · ext k
    have h := congrArg (fun P : Polynomial ℤ => P.coeff k) (congrArg QuadPoly.re hx)
    simp only [zsmul_re, zero_re, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hm
  · ext k
    have h := congrArg (fun P : Polynomial ℤ => P.coeff k) (congrArg QuadPoly.im hx)
    simp only [zsmul_im, zero_im, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hm

instance (p : ℕ) : Algebra (ZMod p) (QuadPoly (ZMod p)) :=
  (ofPoly.comp Polynomial.C).toAlgebra

lemma base_odd_mod_p (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ x : QuadPoly (ZMod p),
      (D (ZMod p)).toFun^[p] x =
        ofPoly (C (cInt p : ZMod p)) * Y ^ (2 * p) * (D (ZMod p)).toFun x := by
  have hp : p.Prime := Fact.out
  let Dq := D (ZMod p)
  let cQ : QuadPoly (ZMod p) := ofPoly (C (cInt p : ZMod p))
  let ι : Polynomial (ZMod p) →+* QuadPoly (ZMod p) :=
    Polynomial.eval₂RingHom (ofPoly.comp Polynomial.C) T
  let Dp : RingDeriv (Polynomial (ZMod p)) := (polyDeriv (ZMod p)).smul ((1 + X ^ 2) ^ 2)
  have hιC : ∀ a : ZMod p, ι (C a) = ofPoly (C a) := fun a => Polynomial.eval₂_C _ _
  have hιX : ι X = T := Polynomial.eval₂_X _ _
  have hιq : ι (1 + X ^ 2) = Y ^ 2 := by
    simp only [map_add, map_one, map_pow, hιX, T_sq]
    ring
  have hι_D : ∀ P : Polynomial (ZMod p), ι (Dp.toFun P) = Dq.toFun (ι P) := by
    intro P
    refine Polynomial.induction_on' P ?_ ?_
    · intro P₁ P₂ h₁ h₂
      rw [Dp.map_add, map_add, h₁, h₂, map_add, Dq.map_add]
    · intro k a
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hC : Dq.toFun (ofPoly (C a)) = 0 := by
        apply ext <;> simp [Dq, D, ofPoly]
      cases k with
      | zero =>
        change ι ((1 + X ^ 2) ^ 2 * Polynomial.derivative (C a * X ^ 0)) = Dq.toFun (ι (C a * X ^ 0))
        simp [hιC, hC]
      | succ k =>
        have hDp : Dp.toFun (C a * X ^ (k + 1)) =
            (1 + X ^ 2) ^ 2 * (C a * ((k + 1 : ℕ) : Polynomial (ZMod p)) * X ^ k) := by
          change (1 + X ^ 2) ^ 2 * Polynomial.derivative (C a * X ^ (k + 1)) = _
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
          simp only [Nat.add_sub_cancel]
          ring
        rw [hDp, map_mul, map_pow, hιq, map_mul, map_mul, hιC, map_natCast, map_pow, hιX]
        rw [map_mul, hιC, map_pow, hιX, Dq.map_mul, hC, zero_mul, zero_add, Dq.map_pow, D_T]
        have hY4 : (Y : QuadPoly (ZMod p)) ^ 4 = (Y ^ 2) ^ 2 := by ring
        rw [hY4]
        ring
  have hι_iter : ∀ (n : ℕ) (P : Polynomial (ZMod p)), ι (Dp.toFun^[n] P) = Dq.toFun^[n] (ι P) := by
    intro n
    induction n with
    | zero => intro P; rfl
    | succ n ih =>
      intro P
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hι_D, ih]
  let Δ : RingDeriv (QuadPoly (ZMod p)) :=
    (Dq.powPrime (p := p)).sub (Dq.smul (cQ * Y ^ (2 * p)))
  have hΔT : Δ.toFun T = 0 := by
    change Dq.toFun^[p] T - cQ * Y ^ (2 * p) * Dq.toFun T = 0
    have hX := congrArg ι (base_poly_mod_p p hp2)
    change ι (Dp.toFun^[p] X) = ι (C (cInt p : ZMod p) * (1 + X ^ 2) ^ p * Dp.toFun X) at hX
    rw [hι_iter, map_mul, map_mul, hιC, map_pow, hιq, ← pow_mul, hι_D, hιX] at hX
    exact sub_eq_zero.mpr hX
  have hΔY : Δ.toFun Y = 0 := by
    have hrel : (Y : QuadPoly (ZMod p)) ^ 2 = 1 + T ^ 2 := by rw [T_sq]; ring
    have h1 := congrArg Δ.toFun hrel
    rw [Δ.map_add, Δ.map_one, zero_add, Δ.map_pow Y 1, Δ.map_pow T 1, hΔT, mul_zero] at h1
    simp only [pow_one] at h1
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd
      have := hp.two_le
      omega
    have h2X : (2 : Polynomial (ZMod p)) * X ≠ 0 := by
      intro h0
      have := congrArg (fun P : Polynomial (ZMod p) => P.coeff 1) h0
      simp at this
      exact h2ne this
    have h2Y : ((2 : ℕ) : QuadPoly (ZMod p)) * Y = ⟨(2 : Polynomial (ZMod p)) * X, 0⟩ := by
      apply ext <;> simp [Y, two_mul]
    rw [h2Y] at h1
    apply ext
    · have hre := congrArg QuadPoly.re h1
      simp only [mul_re, zero_mul, add_zero, zero_re] at hre
      exact (mul_eq_zero.mp hre).resolve_left h2X
    · have him := congrArg QuadPoly.im h1
      simp only [mul_im, zero_mul, add_zero, zero_im] at him
      exact (mul_eq_zero.mp him).resolve_left h2X
  have hΔ_C : ∀ a : ZMod p, Δ.toFun (ofPoly (C a)) = 0 := by
    intro a
    change Dq.toFun^[p] (ofPoly (C a)) - cQ * Y ^ (2 * p) * Dq.toFun (ofPoly (C a)) = 0
    have h1 : Dq.toFun (ofPoly (C a)) = 0 := by apply ext <;> simp [Dq, D, ofPoly]
    have hiter : Dq.toFun^[p] (ofPoly (C a)) = Dq.toFun^[(p - 1) + 1] (ofPoly (C a)) := by
      rw [Nat.sub_add_cancel hp.one_le]
    rw [hiter, Function.iterate_succ_apply, h1, Dq.iter_zero, mul_zero, sub_self]
  have hΔ_ofPoly : ∀ P : Polynomial (ZMod p), Δ.toFun (ofPoly P) = 0 := by
    intro P
    refine Polynomial.induction_on' P ?_ ?_
    · intro P₁ P₂ h₁ h₂
      rw [map_add, Δ.map_add, h₁, h₂, add_zero]
    · intro k a
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Δ.map_mul, hΔ_C, zero_mul, zero_add]
      have hpow : ofPoly (X ^ k : Polynomial (ZMod p)) = Y ^ k := by rw [Y_pow]; rfl
      rw [hpow, Δ.map_pow_zero_of_zero hΔY, mul_zero]
  intro x
  have hΔx : Δ.toFun x = 0 := by
    rw [eq_ofPoly_add_ofPoly_mul_T x, Δ.map_add, Δ.map_mul, hΔ_ofPoly, hΔ_ofPoly, hΔT]
    simp
  exact sub_eq_zero.mp hΔx

lemma base_odd_int (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : QuadPoly ℤ) :
    ∃ w : QuadPoly ℤ,
      (D ℤ).toFun^[p] x - cInt p • (Y ^ (2 * p) * (D ℤ).toFun x) = (p : ℤ) • w := by
  rw [← red_eq_zero_iff p]
  rw [map_sub, red_iter_D, map_zsmul, map_mul, map_pow, red_Y, red_D]
  have h := base_odd_mod_p p hp2 (red p x)
  have hz : cInt p • (Y ^ (2 * p) * (D (ZMod p)).toFun (red p x)) =
      ofPoly (C (cInt p : ZMod p)) * Y ^ (2 * p) * (D (ZMod p)).toFun (red p x) := by
    rw [zsmul_eq_mul, mul_assoc]
    congr 1
  rw [hz, h, sub_self]

lemma deriv2_mod_two (P : Polynomial (ZMod 2)) :
    Polynomial.derivative (Polynomial.derivative P) = 0 := by
  ext k
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, Polynomial.coeff_zero]
  have heven : 2 ∣ (k + 1) * (k + 2) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨m + 1, by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨m + 1, by omega⟩ _
  have h0 : (((k + 1) * (k + 2) : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr heven
  calc P.coeff (k + 1 + 1) * (↑(k + 1) + 1) * (↑k + 1)
      = P.coeff (k + 1 + 1) * (((k + 1) * (k + 2) : ℕ) : ZMod 2) := by push_cast; ring
    _ = 0 := by rw [h0, mul_zero]

lemma D2_mod_two (x : QuadPoly (ZMod 2)) :
    (D (ZMod 2)).toFun ((D (ZMod 2)).toFun x) =
      ⟨X ^ 5 * Polynomial.derivative x.re, X ^ 5 * Polynomial.derivative x.im⟩ := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [show (2 : Polynomial (ZMod 2)) = C (2 : ZMod 2) from (map_ofNat Polynomial.C 2).symm,
      show (2 : ZMod 2) = 0 by decide, map_zero]
  have h4 : (4 : Polynomial (ZMod 2)) = 0 := by
    rw [show (4 : Polynomial (ZMod 2)) = 2 * 2 by norm_num, h2, zero_mul]
  have h3 : (3 : Polynomial (ZMod 2)) = 1 := by
    rw [show (3 : Polynomial (ZMod 2)) = 2 + 1 by norm_num, h2, zero_add]
  have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by linear_combination -h2
  apply ext
  · simp only [D, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      deriv2_mod_two, mul_zero, add_zero, Polynomial.C_eq_natCast]
    have hc3 : ((3 : ℕ) : Polynomial (ZMod 2)) = 1 := by simpa using h3
    rw [hc3]
    calc X ^ 3 * (X ^ 2 - 1) * (1 * X ^ 2 * Polynomial.derivative x.re) +
          X ^ 4 * (X ^ 3 * Polynomial.derivative x.re)
        = (2 * X ^ 7 + (-1) * X ^ 5) * Polynomial.derivative x.re := by ring
      _ = X ^ 5 * Polynomial.derivative x.re := by rw [h2, hneg1]; ring
  · simp only [D, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      deriv2_mod_two, mul_zero, add_zero, sub_zero, Polynomial.C_eq_natCast]
    have hc2 : ((2 : ℕ) : Polynomial (ZMod 2)) = 0 := by simpa using h2
    have hc3 : ((3 : ℕ) : Polynomial (ZMod 2)) = 1 := by simpa using h3
    have hc4 : ((4 : ℕ) : Polynomial (ZMod 2)) = 0 := by simpa using h4
    rw [hc2, hc3, hc4]
    calc X ^ 3 * ((1 * X ^ 2 * (X ^ 2 - 1) + X ^ 3 * (0 * X ^ 1)) * Polynomial.derivative x.im +
          (0 * X ^ 3 * x.im + X ^ 4 * Polynomial.derivative x.im))
        = (2 * X ^ 7 + (-1) * X ^ 5) * Polynomial.derivative x.im := by ring
      _ = X ^ 5 * Polynomial.derivative x.im := by rw [h2, hneg1]; ring

lemma base_two_int (x : QuadPoly ℤ) :
    ∃ w : QuadPoly ℤ,
      (D ℤ).toFun^[4] x - Y ^ 4 * (D ℤ).toFun^[2] x = (2 : ℤ) • w := by
  change ∃ w : QuadPoly ℤ, (D ℤ).toFun^[4] x - Y ^ 4 * (D ℤ).toFun^[2] x = ((2 : ℕ) : ℤ) • w
  rw [← red_eq_zero_iff 2]
  rw [map_sub, red_iter_D, map_mul, map_pow, red_Y, red_iter_D]
  have h5 : ((5 : ℕ) : Polynomial (ZMod 2)) = 1 := by
    rw [← Polynomial.C_eq_natCast, show ((5 : ℕ) : ZMod 2) = 1 by decide, map_one]
  have hD4 : (D (ZMod 2)).toFun^[4] (red 2 x) = Y ^ 4 * (D (ZMod 2)).toFun^[2] (red 2 x) := by
    have h22 : (4 : ℕ) = 2 + 2 := rfl
    rw [h22, Function.iterate_add_apply]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [D2_mod_two, D2_mod_two]
    apply ext
    · simp only [Y_pow, mul_re, zero_mul, add_zero, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow, deriv2_mod_two, mul_zero, add_zero, Polynomial.C_eq_natCast, h5]
      ring
    · simp only [Y_pow, mul_im, zero_mul, add_zero, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow, deriv2_mod_two, mul_zero, add_zero, Polynomial.C_eq_natCast, h5]
      ring
  rw [hD4, sub_self]

end QuadPoly

/-! ### Section 5: Universal p-Curvature Lifting Theorem (Abstract Ring R) -/

section AbstractLifting

variable {R : Type*} [CommRing R]

def ModM (m : ℤ) (x y : R) : Prop := ∃ w : R, x - y = m • w

def OpMod (m : ℤ) (F G : Module.End ℤ R) : Prop := ∀ x : R, ModM m (F x) (G x)

lemma ModM.refl (m : ℤ) (x : R) : ModM m x x := ⟨0, by simp⟩

lemma ModM.symm {m : ℤ} {x y : R} (h : ModM m x y) : ModM m y x := by
  obtain ⟨w, hw⟩ := h
  refine ⟨-w, ?_⟩
  rw [smul_neg, ← hw, neg_sub]

lemma ModM.trans {m : ℤ} {x y z : R} (h₁ : ModM m x y) (h₂ : ModM m y z) : ModM m x z := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  refine ⟨w₁ + w₂, ?_⟩
  rw [smul_add, ← hw₁, ← hw₂]
  abel

lemma ModM.add {m : ℤ} {x₁ y₁ x₂ y₂ : R} (h₁ : ModM m x₁ y₁) (h₂ : ModM m x₂ y₂) :
    ModM m (x₁ + x₂) (y₁ + y₂) := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  refine ⟨w₁ + w₂, ?_⟩
  rw [smul_add, ← hw₁, ← hw₂]
  abel

lemma ModM.sub {m : ℤ} {x₁ y₁ x₂ y₂ : R} (h₁ : ModM m x₁ y₁) (h₂ : ModM m x₂ y₂) :
    ModM m (x₁ - x₂) (y₁ - y₂) := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  refine ⟨w₁ - w₂, ?_⟩
  rw [smul_sub, ← hw₁, ← hw₂]
  abel

lemma ModM.neg {m : ℤ} {x y : R} (h : ModM m x y) : ModM m (-x) (-y) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨-w, ?_⟩
  rw [smul_neg, ← hw]
  abel

lemma ModM.mul_left {m : ℤ} (c : R) {x y : R} (h : ModM m x y) : ModM m (c * x) (c * y) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨c * w, ?_⟩
  rw [← mul_sub, hw, mul_smul_comm]

lemma ModM.mul_right {m : ℤ} (c : R) {x y : R} (h : ModM m x y) : ModM m (x * c) (y * c) := by
  rw [mul_comm x c, mul_comm y c]
  exact h.mul_left c

lemma ModM.zsmul {m : ℤ} (k : ℤ) {x y : R} (h : ModM m x y) : ModM m (k • x) (k • y) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨k • w, ?_⟩
  rw [← smul_sub, hw, smul_comm]

lemma ModM.of_dvd {m n : ℤ} (hdvd : m ∣ n) {x y : R} (h : ModM n x y) : ModM m x y := by
  obtain ⟨k, rfl⟩ := hdvd
  obtain ⟨w, hw⟩ := h
  exact ⟨k • w, by rw [hw, mul_smul]⟩

lemma ModM.map_linear {m : ℤ} (F : Module.End ℤ R) {x y : R} (h : ModM m x y) :
    ModM m (F x) (F y) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨F w, ?_⟩
  rw [← map_sub, hw, map_zsmul]

lemma ModM.sum {ι : Type*} {m : ℤ} (s : Finset ι) {f g : ι → R}
    (h : ∀ i ∈ s, ModM m (f i) (g i)) : ModM m (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ModM.refl m 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma ModM.zero_of_mul_zero {m₁ m₂ : ℤ} {x y : R}
    (hx : ModM m₁ x 0) (hy : ModM m₂ y 0) : ModM (m₁ * m₂) (x * y) 0 := by
  obtain ⟨wx, hwx⟩ := hx
  obtain ⟨wy, hwy⟩ := hy
  rw [sub_zero] at hwx hwy
  refine ⟨wx * wy, ?_⟩
  rw [sub_zero, hwx, hwy, mul_smul]
  simp only [zsmul_eq_mul]
  ring

lemma ModM.zero_of_dvd_nat_mul {m₁ m₂ : ℤ} {k : ℕ} {x : R}
    (hk : m₁ ∣ (k : ℤ)) (hx : ModM m₂ x 0) : ModM (m₁ * m₂) ((k : R) * x) 0 := by
  obtain ⟨q, hq⟩ := hk
  obtain ⟨w, hw⟩ := hx
  rw [sub_zero] at hw
  refine ⟨q • w, ?_⟩
  rw [sub_zero, hw, mul_smul]
  have h1 : (k : R) = ((k : ℤ) : R) := by simp
  rw [h1, hq]
  simp only [zsmul_eq_mul, Int.cast_mul]
  ring

lemma ModM.of_mod_nat {m₁ m₂ : ℤ} {a b : ℕ} {x : R}
    (hab : m₁ ∣ ((a : ℤ) - (b : ℤ))) (hx : ModM m₂ x 0) :
    ModM (m₁ * m₂) ((a : R) * x) ((b : R) * x) := by
  obtain ⟨q, hq⟩ := hab
  obtain ⟨w, hw⟩ := hx
  rw [sub_zero] at hw
  refine ⟨q • w, ?_⟩
  rw [← sub_mul, hw, mul_smul]
  simp only [zsmul_eq_mul]
  have hsub : (a : R) - (b : R) = ((m₁ * q : ℤ) : R) := by
    rw [← hq]; push_cast; rfl
  rw [hsub, Int.cast_mul]
  ring

lemma exists_linear_div
    (htf : ∀ (m : ℤ) (x : R), m ≠ 0 → m • x = 0 → x = 0)
    (m : ℤ) (hm : m ≠ 0) (F : Module.End ℤ R)
    (h : ∀ x : R, ∃ w : R, F x = m • w) :
    ∃ E : Module.End ℤ R, F = m • E := by
  classical
  let efun : R → R := fun x => Classical.choose (h x)
  have he : ∀ x : R, F x = m • efun x := fun x => Classical.choose_spec (h x)
  have hadd : ∀ x y : R, efun (x + y) = efun x + efun y := by
    intro x y
    apply sub_eq_zero.mp
    apply htf m _ hm
    rw [smul_sub, smul_add, ← he, ← he, ← he, map_add, sub_self]
  have hsmul : ∀ (z : ℤ) (x : R), efun (z • x) = z • efun x := by
    intro z x
    apply sub_eq_zero.mp
    apply htf m _ hm
    rw [smul_sub, ← he, smul_comm, ← he, map_zsmul, sub_self]
  let E : Module.End ℤ R :=
    { toFun := efun
      map_add' := hadd
      map_smul' := hsmul }
  refine ⟨E, ?_⟩
  ext x
  exact he x

def mulLeft (c : R) : Module.End ℤ R := LinearMap.mul ℤ R c

@[simp] lemma mulLeft_apply (c x : R) : mulLeft c x = c * x := rfl

lemma end_mul (F G : Module.End ℤ R) (x : R) : (F * G) x = F (G x) := rfl

lemma end_one (x : R) : (1 : Module.End ℤ R) x = x := rfl

/-- Choose congruence: (k * p^r choose j) mod p = (k choose i) if j = i * p^r else 0. -/
lemma choose_mul_prime_pow_zmod (p : ℕ) [Fact p.Prime] (r k j : ℕ) :
    (Nat.choose (k * p ^ r) j : ZMod p) =
      if p ^ r ∣ j then (Nat.choose k (j / p ^ r) : ZMod p) else 0 := by
  have hp : p.Prime := Fact.out
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpoly : ((1 + X : Polynomial (ZMod p)) ^ (p ^ r)) ^ k =
      (1 + X ^ (p ^ r) : Polynomial (ZMod p)) ^ k := by
    rw [add_pow_char_pow, one_pow]
  rw [← pow_mul, mul_comm (p ^ r) k] at hpoly
  have hcoeff := congrArg (fun P : Polynomial (ZMod p) => P.coeff j) hpoly
  have hLHS : ((1 + X : Polynomial (ZMod p)) ^ (k * p ^ r)).coeff j =
      (Nat.choose (k * p ^ r) j : ZMod p) := by
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (k * p ^ r + 1),
        (1 ^ i * X ^ (k * p ^ r - i) * (Nat.choose (k * p ^ r) i : Polynomial (ZMod p))).coeff j =
          if k * p ^ r - i = j then (Nat.choose (k * p ^ r) i : ZMod p) else 0 := by
      intro i _
      rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases h : k * p ^ r - i = j
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hj : j ≤ k * p ^ r
    · have h1 : ∑ i ∈ Finset.range (k * p ^ r + 1),
          (if k * p ^ r - i = j then (Nat.choose (k * p ^ r) i : ZMod p) else 0) =
          (Nat.choose (k * p ^ r) (k * p ^ r - j) : ZMod p) := by
        have hiff : ∀ i ∈ Finset.range (k * p ^ r + 1),
            (k * p ^ r - i = j) ↔ (i = k * p ^ r - j) := by
          intro i hi; have := Finset.mem_range.mp hi; omega
        have : ∀ i ∈ Finset.range (k * p ^ r + 1),
            (if k * p ^ r - i = j then (Nat.choose (k * p ^ r) i : ZMod p) else 0) =
            (if i = k * p ^ r - j then (Nat.choose (k * p ^ r) i : ZMod p) else 0) :=
          fun i hi => by simp [hiff i hi]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' _ (k * p ^ r - j)]
        simp only [Finset.mem_range, show k * p ^ r - j < k * p ^ r + 1 by omega, ↓reduceIte]
      rw [h1, Nat.choose_symm hj]
    · have hzero : ∑ i ∈ Finset.range (k * p ^ r + 1),
          (if k * p ^ r - i = j then (Nat.choose (k * p ^ r) i : ZMod p) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := Finset.mem_range.mp hi
        rw [if_neg (by omega)]
      rw [hzero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hRHS : ((1 + X ^ (p ^ r) : Polynomial (ZMod p)) ^ k).coeff j =
      if p ^ r ∣ j then (Nat.choose k (j / p ^ r) : ZMod p) else 0 := by
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (1 ^ i * (X ^ (p ^ r)) ^ (k - i) * (Nat.choose k i : Polynomial (ZMod p))).coeff j =
          if p ^ r * (k - i) = j then (Nat.choose k i : ZMod p) else 0 := by
      intro i _
      rw [one_pow, one_mul, ← pow_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases h : p ^ r * (k - i) = j
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hdvd
    · obtain ⟨q, hq⟩ := hdvd
      have hdiv : j / p ^ r = q := by rw [hq, Nat.mul_div_cancel_left q hpr_pos]
      rw [hdiv]
      by_cases hqk : q ≤ k
      · have hiff : ∀ i ∈ Finset.range (k + 1),
            (p ^ r * (k - i) = j) ↔ (i = k - q) := by
          intro i hi
          have := Finset.mem_range.mp hi
          rw [hq, mul_right_inj' hpr_pos.ne']
          omega
        have : ∀ i ∈ Finset.range (k + 1),
            (if p ^ r * (k - i) = j then (Nat.choose k i : ZMod p) else 0) =
            (if i = k - q then (Nat.choose k i : ZMod p) else 0) :=
          fun i hi => by simp [hiff i hi]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' _ (k - q)]
        simp only [Finset.mem_range, show k - q < k + 1 by omega, ↓reduceIte, Nat.choose_symm hqk]
      · have hzero : ∑ i ∈ Finset.range (k + 1),
            (if p ^ r * (k - i) = j then (Nat.choose k i : ZMod p) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have := Finset.mem_range.mp hi
          rw [if_neg]
          intro heq
          rw [hq, mul_right_inj' hpr_pos.ne'] at heq
          omega
        rw [hzero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      intro heq
      exact hdvd ⟨k - i, heq.symm⟩
  rw [hLHS, hRHS] at hcoeff
  exact hcoeff

lemma neg_one_pow_choose_p_sub_one (p : ℕ) [Fact p.Prime] :
    ∀ j : ℕ, j ≤ p - 1 →
      (p : ℤ) ∣ ((-1 : ℤ) ^ j * (Nat.choose (p - 1) j : ℤ) - 1) := by
  have hp : p.Prime := Fact.out
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj1 : j ≤ p - 1 := by omega
    have hpas : Nat.choose (p - 1) j + Nat.choose (p - 1) (j + 1) = Nat.choose p (j + 1) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
      conv_rhs => rw [hp1]
      exact (Nat.choose_succ_succ (p - 1) j).symm
    have hdvd : (p : ℤ) ∣ (Nat.choose p (j + 1) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (Nat.succ_ne_zero j) (by omega))
    have ih' := ih hj1
    have hcomb : (-1 : ℤ) ^ (j + 1) * (Nat.choose (p - 1) (j + 1) : ℤ) - 1 =
        (-1 : ℤ) ^ (j + 1) * (Nat.choose p (j + 1) : ℤ) +
        ((-1 : ℤ) ^ j * (Nat.choose (p - 1) j : ℤ) - 1) := by
      have : (Nat.choose (p - 1) (j + 1) : ℤ) = (Nat.choose p (j + 1) : ℤ) - (Nat.choose (p - 1) j : ℤ) := by
        omega
      rw [this, pow_succ]
      ring
    rw [hcomb]
    exact dvd_add (dvd_mul_of_dvd_right hdvd _) ih'

/-- Noncommutative binomial expansion modulo M^2 in any ring. -/
lemma noncomm_add_smul_pow {A : Type*} [Ring A] (B E : A) (M : ℤ) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ W : A, (B + M • E) ^ m - B ^ m -
        M • (∑ j ∈ Finset.range m, B ^ (m - 1 - j) * E * B ^ j) = (M * M) • W
  | 0, h => absurd h (by omega)
  | 1, _ => ⟨0, by simp⟩
  | m + 1, _ => by
    cases m with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      obtain ⟨W, hW⟩ := noncomm_add_smul_pow B E M (k + 1) (by omega)
      set S := ∑ j ∈ Finset.range (k + 1), B ^ (k - j) * E * B ^ j
      have hpow : (B + M • E) ^ (k + 1) = B ^ (k + 1) + M • S + (M * M) • W := by
        have h1 : (B + M • E) ^ (k + 1) - B ^ (k + 1) - M • S = (M * M) • W := by
          simpa only [Nat.add_sub_cancel] using hW
        have h2 := eq_add_of_sub_eq h1
        have h3 := eq_add_of_sub_eq h2
        rw [h3]
        abel
      refine ⟨W * (B + M • E) + S * E, ?_⟩
      have hsum : ∑ j ∈ Finset.range (k + 2), B ^ (k + 1 - j) * E * B ^ j =
          S * B + B ^ (k + 1) * E := by
        rw [Finset.sum_range_succ' (fun j => B ^ (k + 1 - j) * E * B ^ j) (k + 1)]
        simp only [Nat.sub_zero, pow_zero, mul_one]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        have h1 : k + 1 - (j + 1) = k - j := by omega
        rw [h1, pow_succ, ← mul_assoc]
      rw [show k + 1 + 1 - 1 = k + 1 by omega, hsum]
      rw [pow_succ (B + M • E) (k + 1), pow_succ B (k + 1), hpow]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_smul]
      abel

/-- Iterated commutator ad_B^n(E) expansion in any ring. -/
def ad {A : Type*} [Ring A] (B : A) : ℕ → A → A
  | 0, X => X
  | n + 1, X => B * ad B n X - ad B n X * B

lemma ad_expand {A : Type*} [Ring A] (B E : A) :
    ∀ n : ℕ, ad B n E =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) • (B ^ (n - j) * E * B ^ j)
  | 0 => by simp [ad]
  | n + 1 => by
    rw [ad, ad_expand B E n, Finset.mul_sum, Finset.sum_mul]
    have h1 : ∑ j ∈ Finset.range (n + 1),
        B * (((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) • (B ^ (n - j) * E * B ^ j)) =
        ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) • (B ^ (n + 1 - j) * E * B ^ j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ n := by have := Finset.mem_range.mp hj; omega
      rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ', show n - j + 1 = n + 1 - j by omega]
    have h2 : ∑ j ∈ Finset.range (n + 1),
        (((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) • (B ^ (n - j) * E * B ^ j)) * B =
        ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) • (B ^ (n - j) * E * B ^ (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_mul_assoc, mul_assoc, ← pow_succ]
    rw [h1, h2]
    rw [Finset.sum_range_succ' (fun j => ((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) • (B ^ (n + 1 - j) * E * B ^ j)) n]
    rw [Finset.sum_range_succ (fun j => ((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) • (B ^ (n - j) * E * B ^ (j + 1))) n]
    rw [Finset.sum_range_succ (fun j => ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ)) • (B ^ (n + 1 - j) * E * B ^ j)) (n + 1)]
    rw [Finset.sum_range_succ' (fun j => ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ)) • (B ^ (n + 1 - j) * E * B ^ j)) n]
    have hmid :
        (∑ j ∈ Finset.range n,
          ((-1 : ℤ) ^ (j + 1) * (Nat.choose n (j + 1) : ℤ)) • (B ^ (n + 1 - (j + 1)) * E * B ^ (j + 1))) -
        (∑ j ∈ Finset.range n,
          ((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) • (B ^ (n - j) * E * B ^ (j + 1))) =
        ∑ j ∈ Finset.range n,
          ((-1 : ℤ) ^ (j + 1) * (Nat.choose (n + 1) (j + 1) : ℤ)) • (B ^ (n + 1 - (j + 1)) * E * B ^ (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hsub : n + 1 - (j + 1) = n - j := by omega
      rw [hsub, ← sub_smul, Nat.choose_succ_succ, Nat.cast_add]
      congr 1
      rw [pow_succ]
      ring
    have hend1 : n + 1 - 0 = n + 1 := rfl
    have hend2 : n - n = 0 := Nat.sub_self n
    have hend3 : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
    simp only [hend1, hend2, hend3, pow_zero, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, mul_one, one_mul, one_smul]
    have hneg : -((-1 : ℤ) ^ n • (E * B ^ (n + 1))) = (-1 : ℤ) ^ (n + 1) • (E * B ^ (n + 1)) := by
      rw [← neg_smul, pow_succ]
      congr 1
      ring
    calc (∑ j ∈ Finset.range n, ((-1 : ℤ) ^ (j + 1) * (Nat.choose n (j + 1) : ℤ)) • (B ^ (n + 1 - (j + 1)) * E * B ^ (j + 1))) +
          B ^ (n + 1) * E -
          ((∑ j ∈ Finset.range n, ((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) • (B ^ (n - j) * E * B ^ (j + 1))) +
          (-1 : ℤ) ^ n • (E * B ^ (n + 1)))
        = ((∑ j ∈ Finset.range n, ((-1 : ℤ) ^ (j + 1) * (Nat.choose n (j + 1) : ℤ)) • (B ^ (n + 1 - (j + 1)) * E * B ^ (j + 1))) -
          (∑ j ∈ Finset.range n, ((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) • (B ^ (n - j) * E * B ^ (j + 1)))) +
          B ^ (n + 1) * E + -((-1 : ℤ) ^ n • (E * B ^ (n + 1))) := by abel
      _ = (∑ j ∈ Finset.range n, ((-1 : ℤ) ^ (j + 1) * (Nat.choose (n + 1) (j + 1) : ℤ)) • (B ^ (n + 1 - (j + 1)) * E * B ^ (j + 1))) +
          B ^ (n + 1) * E + (-1 : ℤ) ^ (n + 1) • (E * B ^ (n + 1)) := by rw [hmid, hneg]

lemma ad_zsmul {A : Type*} [Ring A] (B : A) (M : ℤ) :
    ∀ (n : ℕ) (X : A), ad B n (M • X) = M • ad B n X
  | 0, _ => rfl
  | n + 1, X => by
    rw [ad, ad, ad_zsmul B M n X, mul_smul_comm, smul_mul_assoc, smul_sub]

lemma ad_succ_inner {A : Type*} [Ring A] (B : A) :
    ∀ (n : ℕ) (X : A), ad B (n + 1) X = ad B n (B * X - X * B)
  | 0, _ => rfl
  | n + 1, X => by
    rw [ad, ad_succ_inner B n X, ad]

lemma D_iter_mem_ideal (DR : RingDeriv R) {m : ℤ} {c : R} (hc : ModM m (DR.toFun c) 0) :
    ∀ (j : ℕ), 1 ≤ j → ModM m (DR.toFun^[j] c) 0
  | 0, h => absurd h (by omega)
  | 1, _ => by simpa using hc
  | j + 1, _ => by
    cases j with
    | zero => simpa using hc
    | succ k =>
      rw [Function.iterate_succ_apply']
      have ih := D_iter_mem_ideal DR hc (k + 1) (by omega)
      have h1 := ih.map_linear DR.toLinearMap
      change ModM m (DR.toFun (DR.toFun^[k + 1] c)) (DR.toFun 0) at h1
      rwa [DR.map_zero] at h1

/-- Sublemma B1: Leibniz for L^k = D^(k * p^(e-1)) modulo p^(e+1) on h with D(h) in p^e R. -/
lemma sublemma_B1 (DR : RingDeriv R) (p : ℕ) [Fact p.Prime] (e : ℕ) {h : R}
    (hh : ModM ((p : ℤ) ^ e) (DR.toFun h) 0) (k : ℕ) (f : R) :
    let L := DR.toLinearMap ^ (p ^ (e - 1))
    ModM ((p : ℤ) ^ (e + 1))
      ((L ^ k) (h * f) - h * (L ^ k) f)
      (∑ i ∈ Finset.Icc 1 k, (Nat.choose k i : R) * (L ^ i) h * (L ^ (k - i)) f) := by
  have hp : p.Prime := Fact.out
  intro L
  have hLk : ∀ n x, (L ^ n) x = DR.toFun^[n * p ^ (e - 1)] x := by
    intro n x
    rw [DR.iter_eq_pow_linearMap, ← pow_mul, mul_comm]
  rw [hLk k (h * f), hLk k f, DR.iter_mul]
  rw [Finset.sum_range_succ' _ (k * p ^ (e - 1))]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq,
    Nat.sub_zero, add_sub_cancel_right]
  have hpe1 : (p : ℤ) ^ (e + 1) = (p : ℤ) * (p : ℤ) ^ e := by rw [pow_succ']
  rw [hpe1]
  have hsplit : ModM ((p : ℤ) * (p : ℤ) ^ e)
      (∑ j ∈ Finset.range (k * p ^ (e - 1)),
        (Nat.choose (k * p ^ (e - 1)) (j + 1) : R) * DR.toFun^[j + 1] h * DR.toFun^[k * p ^ (e - 1) - (j + 1)] f)
      (∑ j ∈ Finset.range (k * p ^ (e - 1)),
        if p ^ (e - 1) ∣ (j + 1) then
          (Nat.choose k ((j + 1) / p ^ (e - 1)) : R) * DR.toFun^[j + 1] h * DR.toFun^[k * p ^ (e - 1) - (j + 1)] f
        else 0) := by
    apply ModM.sum
    intro j _
    have hh_j : ModM ((p : ℤ) ^ e) (DR.toFun^[j + 1] h * DR.toFun^[k * p ^ (e - 1) - (j + 1)] f) 0 := by
      have := (D_iter_mem_ideal DR hh (j + 1) (Nat.succ_pos j)).mul_right (DR.toFun^[k * p ^ (e - 1) - (j + 1)] f)
      simpa using this
    have hch := choose_mul_prime_pow_zmod p (e - 1) k (j + 1)
    split_ifs with hdvd
    · rw [if_pos hdvd] at hch
      have hdiv_sub : (p : ℤ) ∣ ((Nat.choose (k * p ^ (e - 1)) (j + 1) : ℤ) - (Nat.choose k ((j + 1) / p ^ (e - 1)) : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [hch]
      simpa only [mul_assoc] using ModM.of_mod_nat hdiv_sub hh_j
    · rw [if_neg hdvd] at hch
      have hdiv : (p : ℤ) ∣ (Nat.choose (k * p ^ (e - 1)) (j + 1) : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hch)
      simpa only [mul_assoc] using ModM.zero_of_dvd_nat_mul hdiv hh_j
  refine hsplit.trans ?_
  have heq :
      (∑ j ∈ Finset.range (k * p ^ (e - 1)),
        if p ^ (e - 1) ∣ (j + 1) then
          (Nat.choose k ((j + 1) / p ^ (e - 1)) : R) * DR.toFun^[j + 1] h * DR.toFun^[k * p ^ (e - 1) - (j + 1)] f
        else 0) =
      ∑ i ∈ Finset.Icc 1 k, (Nat.choose k i : R) * (L ^ i) h * (L ^ (k - i)) f := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => (j + 1) / p ^ (e - 1)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hjr, ⟨q, hq⟩⟩ := hj
      have hpr_pos : 0 < p ^ (e - 1) := pow_pos hp.pos (e - 1)
      have hdiv : (j + 1) / p ^ (e - 1) = q := by rw [hq, Nat.mul_div_cancel_left q hpr_pos]
      rw [hdiv, Finset.mem_Icc]
      constructor
      · by_contra h0; have : q = 0 := by omega
        subst this; simp at hq
      · by_contra hgt
        have h1 : k + 1 ≤ q := by omega
        have h2 : (k + 1) * p ^ (e - 1) ≤ q * p ^ (e - 1) := Nat.mul_le_mul_right _ h1
        have h3 : q * p ^ (e - 1) = j + 1 := by rw [mul_comm, ← hq]
        have h4 : k * p ^ (e - 1) + p ^ (e - 1) ≤ j + 1 := by linarith
        omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_filter] at hj₁ hj₂
      have h1 := Nat.mul_div_cancel' hj₁.2
      have h2 := Nat.mul_div_cancel' hj₂.2
      rw [heq] at h1
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hpr_pos : 0 < p ^ (e - 1) := pow_pos hp.pos (e - 1)
      have hip_pos : 1 ≤ i * p ^ (e - 1) := Nat.mul_pos (by omega) hpr_pos
      refine ⟨i * p ^ (e - 1) - 1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        constructor
        · have : i * p ^ (e - 1) ≤ k * p ^ (e - 1) := Nat.mul_le_mul_right _ hi.2
          omega
        · rw [Nat.sub_add_cancel hip_pos]; exact dvd_mul_left _ _
      · rw [Nat.sub_add_cancel hip_pos, Nat.mul_div_cancel i hpr_pos]
    · intro j hj
      rw [Finset.mem_filter] at hj
      set i := (j + 1) / p ^ (e - 1)
      have hmul : i * p ^ (e - 1) = j + 1 := by
        rw [mul_comm]; exact Nat.mul_div_cancel' hj.2
      have hsub : (k - i) * p ^ (e - 1) = k * p ^ (e - 1) - (j + 1) := by
        rw [Nat.sub_mul, hmul]
      rw [hLk i h, hLk (k - i) f, hmul, hsub]
  rw [heq]
  exact ModM.refl _ _

/-- Sublemma B2: For h in p^e R, L(h * f) - h * L(f) = L(h) * f (mod p^(e+1)). -/
lemma sublemma_B2 (DR : RingDeriv R) (p : ℕ) [Fact p.Prime] (e : ℕ) {h : R}
    (hh : ModM ((p : ℤ) ^ e) h 0) (f : R) :
    let L := DR.toLinearMap ^ (p ^ (e - 1))
    ModM ((p : ℤ) ^ (e + 1)) (L (h * f) - h * L f) (L h * f) := by
  have hp : p.Prime := Fact.out
  intro L
  have hL : ∀ x, L x = DR.toFun^[p ^ (e - 1)] x := fun x => (DR.iter_eq_pow_linearMap _ _).symm
  rw [hL, hL, hL, DR.iter_mul]
  have hpr_pos : 0 < p ^ (e - 1) := pow_pos hp.pos (e - 1)
  have hrg : Finset.range (p ^ (e - 1)) = Finset.range (p ^ (e - 1) - 1 + 1) := by
    rw [Nat.sub_add_cancel hpr_pos]
  rw [Finset.sum_range_succ, hrg, Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self,
    Nat.sub_zero, Function.iterate_zero, id_eq]
  have hcancel :
      (∑ j ∈ Finset.range (p ^ (e - 1) - 1),
        (Nat.choose (p ^ (e - 1)) (j + 1) : R) * DR.toFun^[j + 1] h * DR.toFun^[p ^ (e - 1) - (j + 1)] f) +
      h * DR.toFun^[p ^ (e - 1)] f + DR.toFun^[p ^ (e - 1)] h * f - h * DR.toFun^[p ^ (e - 1)] f =
      (∑ j ∈ Finset.range (p ^ (e - 1) - 1),
        (Nat.choose (p ^ (e - 1)) (j + 1) : R) * DR.toFun^[j + 1] h * DR.toFun^[p ^ (e - 1) - (j + 1)] f) +
      DR.toFun^[p ^ (e - 1)] h * f := by ring
  rw [hcancel]
  have hpe1 : (p : ℤ) ^ (e + 1) = (p : ℤ) * (p : ℤ) ^ e := by rw [pow_succ']
  rw [hpe1]
  have hmid : ModM ((p : ℤ) * (p : ℤ) ^ e)
      (∑ j ∈ Finset.range (p ^ (e - 1) - 1),
        (Nat.choose (p ^ (e - 1)) (j + 1) : R) * DR.toFun^[j + 1] h * DR.toFun^[p ^ (e - 1) - (j + 1)] f) 0 := by
    rw [← Finset.sum_const_zero]
    apply ModM.sum
    intro j hj
    have hj_lt : j + 1 < p ^ (e - 1) := by have := Finset.mem_range.mp hj; omega
    have hch := choose_mul_prime_pow_zmod p (e - 1) 1 (j + 1)
    rw [one_mul] at hch
    have hndvd : ¬ p ^ (e - 1) ∣ (j + 1) := by
      intro hdvd
      have := Nat.le_of_dvd (Nat.succ_pos j) hdvd
      omega
    rw [if_neg hndvd] at hch
    have hdiv : (p : ℤ) ∣ (Nat.choose (p ^ (e - 1)) (j + 1) : ℤ) :=
      Int.natCast_dvd_natCast.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hch)
    have hh_j : ModM ((p : ℤ) ^ e) (DR.toFun^[j + 1] h * DR.toFun^[p ^ (e - 1) - (j + 1)] f) 0 := by
      have h1 : ModM ((p : ℤ) ^ e) (DR.toFun^[j + 1] h) 0 := by
        rw [DR.iter_eq_pow_linearMap]
        simpa using hh.map_linear (DR.toLinearMap ^ (j + 1))
      simpa using h1.mul_right (DR.toFun^[p ^ (e - 1) - (j + 1)] f)
    simpa only [mul_assoc] using ModM.zero_of_dvd_nat_mul hdiv hh_j
  simpa using hmid.add (ModM.refl _ (DR.toFun^[p ^ (e - 1)] h * f))

/-- Lemma C: (C * L)^m = C^m * L^m + C^(m-1) * sum_{i=1}^{m-1} choose(m, i+1) L^i(C) L^(m-i) (mod p^(e+1)). -/
lemma lemma_C_aux (DR : RingDeriv R) (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 1 ≤ e) (C : R)
    (hC : ModM ((p : ℤ) ^ e) (DR.toFun C) 0) :
    let L := DR.toLinearMap ^ (p ^ (e - 1))
    let B := mulLeft C * L
    ∀ m : ℕ, 1 ≤ m → ∀ f : R,
      ModM ((p : ℤ) ^ (e + 1))
        ((B ^ m) f)
        (C ^ m * (L ^ m) f +
          C ^ (m - 1) * ∑ i ∈ Finset.Icc 1 (m - 1), (Nat.choose m (i + 1) : R) * (L ^ i) C * (L ^ (m - i)) f)
  | 0, h, _ => absurd h (by omega)
  | 1, _, f => by simp [ModM.refl]
  | m + 1, _, f => by
    cases m with
    | zero => simp [ModM.refl]
    | succ k =>
      have hp : p.Prime := Fact.out
      let L := DR.toLinearMap ^ (p ^ (e - 1))
      let B := mulLeft C * L
      have ih := lemma_C_aux DR p e he C hC (k + 1) (by omega) (B f)
      have hpow : (B ^ (k + 2)) f = (B ^ (k + 1)) (B f) := by
        rw [pow_succ, end_mul]
      rw [hpow]
      refine ih.trans ?_
      have hLiC : ∀ i : ℕ, 1 ≤ i → ModM ((p : ℤ) ^ e) ((L ^ i) C) 0 := by
        intro i hi
        have h1 : (L ^ i) C = DR.toFun^[i * p ^ (e - 1)] C := by
          rw [DR.iter_eq_pow_linearMap, ← pow_mul, mul_comm]
        rw [h1]
        exact D_iter_mem_ideal DR hC _ (Nat.mul_pos hi (pow_pos hp.pos (e - 1)))
      have h1 : ModM ((p : ℤ) ^ (e + 1))
          (C ^ (k + 1) * (L ^ (k + 1)) (C * L f))
          (C ^ (k + 2) * (L ^ (k + 2)) f +
            C ^ (k + 1) * ∑ i ∈ Finset.Icc 1 (k + 1), (Nat.choose (k + 1) i : R) * (L ^ i) C * (L ^ (k + 2 - i)) f) := by
        have hb1 := sublemma_B1 DR p e hC (k + 1) (L f)
        have hb1' : ModM ((p : ℤ) ^ (e + 1))
            ((L ^ (k + 1)) (C * L f))
            (C * (L ^ (k + 1)) (L f) +
              ∑ i ∈ Finset.Icc 1 (k + 1), (Nat.choose (k + 1) i : R) * (L ^ i) C * (L ^ (k + 1 - i)) (L f)) := by
          obtain ⟨w, hw⟩ := hb1
          exact ⟨w, by rw [← hw]; ring⟩
        have hmul := hb1'.mul_left (C ^ (k + 1))
        have hrew1 : C ^ (k + 1) * (C * (L ^ (k + 1)) (L f) +
            ∑ i ∈ Finset.Icc 1 (k + 1), (Nat.choose (k + 1) i : R) * (L ^ i) C * (L ^ (k + 1 - i)) (L f)) =
            C ^ (k + 2) * (L ^ (k + 2)) f +
            C ^ (k + 1) * ∑ i ∈ Finset.Icc 1 (k + 1), (Nat.choose (k + 1) i : R) * (L ^ i) C * (L ^ (k + 2 - i)) f := by
          rw [mul_add, ← mul_assoc, ← pow_succ]
          have hL1 : (L ^ (k + 1)) (L f) = (L ^ (k + 2)) f := by rw [← end_mul, ← pow_succ]
          rw [hL1]
          congr 2
          apply Finset.sum_congr rfl
          intro i hi
          have hile : i ≤ k + 1 := (Finset.mem_Icc.mp hi).2
          have hLi : (L ^ (k + 1 - i)) (L f) = (L ^ (k + 2 - i)) f := by
            rw [show k + 2 - i = (k + 1 - i) + 1 by omega, pow_succ, end_mul]
          rw [hLi]
        rwa [hrew1] at hmul
      have h2 : ModM ((p : ℤ) ^ (e + 1))
          (C ^ k * ∑ i ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (i + 1) : R) * (L ^ i) C * (L ^ (k + 1 - i)) (C * L f))
          (C ^ (k + 1) * ∑ i ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (i + 1) : R) * (L ^ i) C * (L ^ (k + 2 - i)) f) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply ModM.sum
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hile : i ≤ k := (Finset.mem_Icc.mp hi).2
        have hcomm : ModM ((p : ℤ) ^ e) ((L ^ (k + 1 - i)) (C * L f) - C * (L ^ (k + 1 - i)) (L f)) 0 := by
          have hb1 := sublemma_B1 DR p e hC (k + 1 - i) (L f)
          have hsum0 : ModM ((p : ℤ) ^ e)
              (∑ j ∈ Finset.Icc 1 (k + 1 - i), (Nat.choose (k + 1 - i) j : R) * (L ^ j) C * (L ^ (k + 1 - i - j)) (L f)) 0 := by
            rw [← Finset.sum_const_zero]
            apply ModM.sum
            intro j hj
            have h1 := (hLiC j (Finset.mem_Icc.mp hj).1).mul_left (Nat.choose (k + 1 - i) j : R)
            have h2 := h1.mul_right ((L ^ (k + 1 - i - j)) (L f))
            simpa using h2
          exact (hb1.of_dvd ⟨p, by rw [pow_succ]⟩).trans hsum0
        have hprod := ModM.zero_of_mul_zero (hLiC i hi1) hcomm
        have hpe_dvd : (p : ℤ) ^ (e + 1) ∣ (p : ℤ) ^ e * (p : ℤ) ^ e := by
          rw [← pow_add]
          exact pow_dvd_pow (p : ℤ) (by omega)
        have hprod' := (hprod.of_dvd hpe_dvd).mul_left (C ^ k * (Nat.choose (k + 1) (i + 1) : R))
        have hLi : (L ^ (k + 1 - i)) (L f) = (L ^ (k + 2 - i)) f := by
          rw [show k + 2 - i = (k + 1 - i) + 1 by omega, pow_succ, end_mul]
        obtain ⟨w, hw⟩ := hprod'
        refine ⟨w, ?_⟩
        rw [mul_zero, sub_zero, hLi] at hw
        rw [← hw, pow_succ]
        ring
      have hcomb := h1.add h2
      have hsimp :
          (C ^ (k + 2) * (L ^ (k + 2)) f +
            C ^ (k + 1) * ∑ i ∈ Finset.Icc 1 (k + 1), (Nat.choose (k + 1) i : R) * (L ^ i) C * (L ^ (k + 2 - i)) f) +
          C ^ (k + 1) * ∑ i ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (i + 1) : R) * (L ^ i) C * (L ^ (k + 2 - i)) f =
          C ^ (k + 2) * (L ^ (k + 2)) f +
            C ^ (k + 1) * ∑ i ∈ Finset.Icc 1 (k + 1), (Nat.choose (k + 2) (i + 1) : R) * (L ^ i) C * (L ^ (k + 2 - i)) f := by
        rw [add_assoc, ← mul_add]
        congr 2
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hsum_eq :
            (∑ i ∈ Finset.Icc 1 k, (Nat.choose (k + 1) i : R) * (L ^ i) C * (L ^ (k + 2 - i)) f) +
            (∑ i ∈ Finset.Icc 1 k, (Nat.choose (k + 1) (i + 1) : R) * (L ^ i) C * (L ^ (k + 2 - i)) f) =
            ∑ i ∈ Finset.Icc 1 k, (Nat.choose (k + 2) (i + 1) : R) * (L ^ i) C * (L ^ (k + 2 - i)) f := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [Nat.choose_succ_succ (k + 1) i, Nat.cast_add]
          ring
        simp only [Nat.choose_self, Nat.cast_one]
        rw [← hsum_eq]
        ring
      have hB : B f = C * L f := rfl
      rw [hB, show k + 1 - 1 = k by omega]
      rw [hsimp] at hcomb
      simpa only [show k + 1 + 1 - 1 = k + 1 by omega] using hcomb

lemma lemma_C (DR : RingDeriv R) (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 1 ≤ e) (C : R)
    (hC : ModM ((p : ℤ) ^ e) (DR.toFun C) 0) :
    let L := DR.toLinearMap ^ (p ^ (e - 1))
    let B := mulLeft C * L
    ∀ f : R,
      ModM ((p : ℤ) ^ (e + 1))
        ((B ^ p) f)
        (C ^ p * (L ^ p) f + C ^ (p - 1) * (L ^ (p - 1)) C * L f) := by
  have hp : p.Prime := Fact.out
  intro L B f
  have haux := lemma_C_aux DR p e he C hC p hp.one_le f
  refine haux.trans ?_
  apply ModM.add (ModM.refl _ _)
  rw [show Finset.Icc 1 (p - 1) = insert (p - 1) (Finset.Icc 1 (p - 2)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hp.two_le; omega]
  rw [Finset.sum_insert (by simp; have := hp.two_le; omega)]
  have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have h2 : p - (p - 1) = 1 := by have := hp.two_le; omega
  rw [h1, h2, Nat.choose_self, Nat.cast_one, one_mul, pow_one, mul_add]
  have hpe1 : (p : ℤ) ^ (e + 1) = (p : ℤ) * (p : ℤ) ^ e := by rw [pow_succ']
  have hrest : ModM ((p : ℤ) ^ (e + 1))
      (C ^ (p - 1) * ∑ i ∈ Finset.Icc 1 (p - 2), (Nat.choose p (i + 1) : R) * (L ^ i) C * (L ^ (p - i)) f) 0 := by
    rw [hpe1]
    have hsum : ModM ((p : ℤ) * (p : ℤ) ^ e)
        (∑ i ∈ Finset.Icc 1 (p - 2), (Nat.choose p (i + 1) : R) * (L ^ i) C * (L ^ (p - i)) f) 0 := by
      rw [← Finset.sum_const_zero]
      apply ModM.sum
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi2 : i ≤ p - 2 := (Finset.mem_Icc.mp hi).2
      have hdvd : (p : ℤ) ∣ (Nat.choose p (i + 1) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
      have hLi : ModM ((p : ℤ) ^ e) ((L ^ i) C * (L ^ (p - i)) f) 0 := by
        have h1 : (L ^ i) C = DR.toFun^[i * p ^ (e - 1)] C := by
          rw [DR.iter_eq_pow_linearMap, ← pow_mul, mul_comm]
        rw [h1]
        simpa using (D_iter_mem_ideal DR hC _ (Nat.mul_pos hi1 (pow_pos hp.pos (e - 1)))).mul_right _
      simpa only [mul_assoc] using ModM.zero_of_dvd_nat_mul hdvd hLi
    simpa using hsum.mul_left (C ^ (p - 1))
  have := (ModM.refl ((p : ℤ) ^ (e + 1)) (C ^ (p - 1) * ((L ^ (p - 1)) C * L f))).add hrest
  simpa only [add_zero, mul_assoc] using this

/-- Universal lifting theorem for odd primes p >= 3. -/
theorem lift_odd (DR : RingDeriv R)
    (htf : ∀ (m : ℤ) (x : R), m ≠ 0 → m • x = 0 → x = 0)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (e : ℕ) (he : 1 ≤ e) (C : R)
    (hC : ModM ((p : ℤ) ^ e) (DR.toFun C) 0)
    (hstep : OpMod ((p : ℤ) ^ e) (DR.toLinearMap ^ (p ^ e)) (mulLeft C * DR.toLinearMap ^ (p ^ (e - 1)))) :
    OpMod ((p : ℤ) ^ (e + 1)) (DR.toLinearMap ^ (p ^ (e + 1))) (mulLeft (C ^ p) * DR.toLinearMap ^ (p ^ e)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let L : Module.End ℤ R := DR.toLinearMap ^ (p ^ (e - 1))
  let A : Module.End ℤ R := L ^ p
  let B : Module.End ℤ R := mulLeft C * L
  have hA_eq : A = DR.toLinearMap ^ (p ^ e) := by
    dsimp only [A, L]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel he]
  have hAp_eq : A ^ p = DR.toLinearMap ^ (p ^ (e + 1)) := by
    rw [hA_eq, ← pow_mul, ← pow_succ]
  rw [← hAp_eq, ← hA_eq]
  have hpe_ne : ((p : ℤ) ^ e) ≠ 0 := pow_ne_zero e (Int.natCast_ne_zero.mpr hp.ne_zero)
  obtain ⟨E, hE⟩ := exists_linear_div htf ((p : ℤ) ^ e) hpe_ne (A - B) (fun x => by
    rw [← hA_eq] at hstep
    exact hstep x)
  have hAB : A = B + ((p : ℤ) ^ e) • E := by
    have := eq_add_of_sub_eq hE
    simpa [add_comm] using this
  have hpe1 : (p : ℤ) ^ (e + 1) = (p : ℤ) * (p : ℤ) ^ e := by rw [pow_succ']
  have hpe_dvd_sq : (p : ℤ) ^ (e + 1) ∣ (p : ℤ) ^ e * (p : ℤ) ^ e := by
    rw [← pow_add]; exact pow_dvd_pow (p : ℤ) (by omega)
  have hLiC : ∀ i : ℕ, 1 ≤ i → ModM ((p : ℤ) ^ e) ((L ^ i) C) 0 := by
    intro i hi
    have h1 : (L ^ i) C = DR.toFun^[i * p ^ (e - 1)] C := by
      rw [DR.iter_eq_pow_linearMap, ← pow_mul, mul_comm]
    rw [h1]
    exact D_iter_mem_ideal DR hC _ (Nat.mul_pos hi (pow_pos hp.pos (e - 1)))
  have hcomm_AC : ∀ f : R, ModM ((p : ℤ) ^ (e + 1)) (A (C * f) - C * A f) (A C * f) := by
    intro f
    have hb1 := sublemma_B1 DR p e hC p f
    refine hb1.trans ?_
    rw [show Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp; omega)]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, end_one]
    have hrest : ModM ((p : ℤ) ^ (e + 1))
        (∑ i ∈ Finset.Icc 1 (p - 1), (Nat.choose p i : R) * (L ^ i) C * (L ^ (p - i)) f) 0 := by
      rw [hpe1, ← Finset.sum_const_zero]
      apply ModM.sum
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi2 : i < p := by have := (Finset.mem_Icc.mp hi).2; omega
      have hdvd : (p : ℤ) ∣ (Nat.choose p i : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hi2)
      have h1 : ModM ((p : ℤ) ^ e) ((L ^ i) C * (L ^ (p - i)) f) 0 := by
        simpa using (hLiC i hi1).mul_right ((L ^ (p - i)) f)
      simpa only [mul_assoc] using ModM.zero_of_dvd_nat_mul hdvd h1
    simpa only [add_zero] using (ModM.refl _ (A C * f)).add hrest
  have hBA : OpMod ((p : ℤ) ^ (e + 1)) (B * A - A * B) (mulLeft (-A C) * L) := by
    intro f
    have h1 : (B * A - A * B) f = -(A (C * L f) - C * A (L f)) := by
      change C * L (A f) - A (C * L f) = -(A (C * L f) - C * A (L f))
      have hLA : L (A f) = A (L f) := by
        dsimp only [A]
        rw [← end_mul, ← end_mul, ← pow_succ', ← pow_succ]
      rw [hLA]
      ring
    rw [h1]
    simpa [mulLeft_apply, end_mul] using (hcomm_AC (L f)).neg
  have had_step : ∀ h : R, ModM ((p : ℤ) ^ e) h 0 →
      OpMod ((p : ℤ) ^ (e + 1))
        (B * (mulLeft h * L) - (mulLeft h * L) * B)
        (mulLeft (C * L h) * L) := by
    intro h hh f
    change ModM _ (C * L (h * L f) - h * L (C * L f)) (C * L h * L f)
    have h1 := (sublemma_B2 DR p e hh (L f)).mul_left C
    have h2 : ModM ((p : ℤ) ^ (e + 1)) (h * (L (C * L f) - C * L (L f))) 0 := by
      have hb1 := sublemma_B1 DR p e hC 1 (L f)
      simp only [pow_one, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
        one_mul, Nat.sub_self, pow_zero, end_one] at hb1
      have hLC : ModM ((p : ℤ) ^ e) (L C * L f) 0 := by
        simpa using (hLiC 1 (le_refl 1)).mul_right (L f)
      have hcomm_e : ModM ((p : ℤ) ^ e) (L (C * L f) - C * L (L f)) 0 :=
        (hb1.of_dvd ⟨p, by rw [pow_succ]⟩).trans hLC
      exact (ModM.zero_of_mul_zero hh hcomm_e).of_dvd hpe_dvd_sq
    have hcomb := h1.sub h2
    obtain ⟨w, hw⟩ := hcomb
    refine ⟨w, ?_⟩
    rw [sub_zero] at hw
    rw [← hw]
    ring
  have had_iter : ∀ (k : ℕ) (h : R), ModM ((p : ℤ) ^ e) h 0 →
      OpMod ((p : ℤ) ^ (e + 1))
        (ad B k (mulLeft h * L))
        (mulLeft (C ^ k * (L ^ k) h) * L) := by
    intro k
    induction k with
    | zero =>
      intro h _ f
      simp [ad, ModM.refl]
    | succ k ih =>
      intro h hh f
      rw [ad]
      have hih := ih h hh
      have hcong : ModM ((p : ℤ) ^ (e + 1))
          ((B * ad B k (mulLeft h * L) - ad B k (mulLeft h * L) * B) f)
          ((B * (mulLeft (C ^ k * (L ^ k) h) * L) - (mulLeft (C ^ k * (L ^ k) h) * L) * B) f) := by
        have hL1 : ModM ((p : ℤ) ^ (e + 1))
            (B (ad B k (mulLeft h * L) f))
            (B ((mulLeft (C ^ k * (L ^ k) h) * L) f)) := (hih f).map_linear B
        have hR1 : ModM ((p : ℤ) ^ (e + 1))
            (ad B k (mulLeft h * L) (B f))
            ((mulLeft (C ^ k * (L ^ k) h) * L) (B f)) := hih (B f)
        exact hL1.sub hR1
      refine hcong.trans ?_
      have hLkh : ModM ((p : ℤ) ^ e) ((L ^ k) h) 0 := by
        simpa using hh.map_linear (L ^ k)
      have hu : ModM ((p : ℤ) ^ e) (C ^ k * (L ^ k) h) 0 := by
        simpa using hLkh.mul_left (C ^ k)
      refine (had_step (C ^ k * (L ^ k) h) hu f).trans ?_
      have hDCk : ModM ((p : ℤ) ^ e) (DR.toFun (C ^ k)) 0 := by
        cases k with
        | zero => simp [DR.map_one, ModM.refl]
        | succ m =>
          rw [DR.map_pow]
          simpa using hC.mul_left (((m + 1 : ℕ) : R) * C ^ m)
      have hLCk : ModM ((p : ℤ) ^ e) (L (C ^ k)) 0 := by
        have h1 : L (C ^ k) = DR.toFun^[p ^ (e - 1)] (C ^ k) := (DR.iter_eq_pow_linearMap _ _).symm
        rw [h1]
        exact D_iter_mem_ideal DR hDCk _ (pow_pos hp.pos (e - 1))
      have hL_prod : ModM ((p : ℤ) ^ (e + 1))
          (L (C ^ k * (L ^ k) h) - C ^ k * L ((L ^ k) h)) 0 := by
        have hb1 := sublemma_B1 DR p e hDCk 1 ((L ^ k) h)
        simp only [pow_one, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
          one_mul, Nat.sub_self, pow_zero, end_one] at hb1
        exact hb1.trans ((ModM.zero_of_mul_zero hLCk hLkh).of_dvd hpe_dvd_sq)
      have hL_prod' : ModM ((p : ℤ) ^ (e + 1)) (L (C ^ k * (L ^ k) h)) (C ^ k * (L ^ (k + 1)) h) := by
        obtain ⟨w, hw⟩ := hL_prod
        refine ⟨w, ?_⟩
        rw [sub_zero] at hw
        rw [pow_succ', end_mul]
        exact hw
      have hfin := (hL_prod'.mul_left C).mul_right (L f)
      simpa only [mulLeft_apply, end_mul, pow_succ', mul_assoc] using hfin
  have hstep8 : ModM ((p : ℤ) ^ (e + 1)) ((L ^ (p - 2)) (A C)) (C * (L ^ (p - 1)) C) := by
    have hcomm : (L ^ (p - 2)) (A C) = A ((L ^ (p - 2)) C) := by
      dsimp only [A]
      rw [← end_mul, ← end_mul, ← pow_add, ← pow_add, add_comm]
    rw [hcomm, hAB]
    change ModM _ (B ((L ^ (p - 2)) C) + ((p : ℤ) ^ e) • E ((L ^ (p - 2)) C)) (C * (L ^ (p - 1)) C)
    have hw : ModM ((p : ℤ) ^ e) ((L ^ (p - 2)) C) 0 := hLiC (p - 2) (by omega)
    obtain ⟨w₀, hw₀⟩ := hw
    rw [sub_zero] at hw₀
    have hE0 : ModM ((p : ℤ) ^ (e + 1)) (((p : ℤ) ^ e) • E ((L ^ (p - 2)) C)) 0 := by
      rw [hw₀, map_zsmul, smul_smul]
      exact (ModM.of_dvd hpe_dvd_sq ⟨E w₀, by simp⟩)
    have hBL : B ((L ^ (p - 2)) C) = C * (L ^ (p - 1)) C := by
      change C * L ((L ^ (p - 2)) C) = C * (L ^ (p - 1)) C
      congr 1
      rw [← end_mul, ← pow_succ', show p - 2 + 1 = p - 1 by omega]
    rw [hBL]
    simpa only [add_zero] using (ModM.refl _ (C * (L ^ (p - 1)) C)).add hE0
  have hlemma_D : ∀ f : R,
      ModM ((p : ℤ) ^ (e + 1)) ((A ^ p) f - (B ^ p) f) (-(C ^ (p - 1) * (L ^ (p - 1)) C * L f)) := by
    intro f
    obtain ⟨W, hW⟩ := noncomm_add_smul_pow B E ((p : ℤ) ^ e) p hp.one_le
    rw [← hAB] at hW
    have h1 : ModM ((p : ℤ) ^ (e + 1))
        ((A ^ p) f - (B ^ p) f)
        (((p : ℤ) ^ e) • (∑ j ∈ Finset.range p, (B ^ (p - 1 - j) * E * B ^ j) f)) := by
      have hWf : (A ^ p) f - (B ^ p) f - ((p : ℤ) ^ e) • (∑ j ∈ Finset.range p, (B ^ (p - 1 - j) * E * B ^ j) f) =
          ((p : ℤ) ^ e * (p : ℤ) ^ e) • (W f) := by
        have h := congrArg (fun T : Module.End ℤ R => T f) hW
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply] at h
        exact h
      exact ModM.of_dvd hpe_dvd_sq ⟨W f, hWf⟩
    refine h1.trans ?_
    have h2 : ModM ((p : ℤ) ^ (e + 1))
        (((p : ℤ) ^ e) • (∑ j ∈ Finset.range p, (B ^ (p - 1 - j) * E * B ^ j) f))
        (((p : ℤ) ^ e) • (ad B (p - 1) E f)) := by
      rw [ad_expand B E (p - 1)]
      have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      rw [hp_eq, LinearMap.sum_apply, Finset.smul_sum, Finset.smul_sum]
      apply ModM.sum
      intro j hj
      have hjle : j ≤ p - 1 := by have := Finset.mem_range.mp hj; omega
      have hdvd := neg_one_pow_choose_p_sub_one p j hjle
      obtain ⟨q, hq⟩ := hdvd
      set v := (B ^ (p - 1 - j) * E * B ^ j) f
      refine ⟨(-q) • v, ?_⟩
      simp only [LinearMap.smul_apply]
      calc ((p : ℤ) ^ e) • v - ((p : ℤ) ^ e) • (((-1 : ℤ) ^ j * (Nat.choose (p - 1) j : ℤ)) • v)
          = ((p : ℤ) ^ e) • ((1 - (-1 : ℤ) ^ j * (Nat.choose (p - 1) j : ℤ)) • v) := by
            rw [← smul_sub, sub_smul, one_smul]
        _ = ((p : ℤ) ^ e) • ((-( (p : ℤ) * q )) • v) := by
            congr 2; linarith
        _ = ((p : ℤ) ^ (e + 1)) • ((-q) • v) := by
            rw [hpe1, ← mul_smul, ← mul_smul]; congr 1; ring
    refine h2.trans ?_
    have h3 : ((p : ℤ) ^ e) • (ad B (p - 1) E f) = (ad B (p - 2) (B * A - A * B)) f := by
      have hp2_eq : p - 1 = (p - 2) + 1 := by omega
      rw [hp2_eq]
      have hinner : ((p : ℤ) ^ e) • ad B ((p - 2) + 1) E = ad B (p - 2) (B * A - A * B) := by
        rw [← ad_zsmul, ad_succ_inner]
        congr 1
        rw [hAB]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
        abel
      exact congrArg (fun T : Module.End ℤ R => T f) hinner
    rw [h3]
    have had_congr : ∀ (k : ℕ) (U V : Module.End ℤ R),
        OpMod ((p : ℤ) ^ (e + 1)) U V → OpMod ((p : ℤ) ^ (e + 1)) (ad B k U) (ad B k V) := by
      intro k
      induction k with
      | zero => intro U V h x; exact h x
      | succ k ih =>
        intro U V h x
        rw [ad, ad]
        exact ((ih U V h x).map_linear B).sub (ih U V h (B x))
    refine (had_congr (p - 2) _ _ hBA f).trans ?_
    have hAC0 : ModM ((p : ℤ) ^ e) (-A C) 0 := by
      simpa using (hLiC p hp.one_le).neg
    refine (had_iter (p - 2) (-A C) hAC0 f).trans ?_
    have hneg_pull : C ^ (p - 2) * (L ^ (p - 2)) (-A C) * L f =
        -(C ^ (p - 2) * (L ^ (p - 2)) (A C) * L f) := by
      rw [map_neg]; ring
    rw [end_mul, mulLeft_apply, hneg_pull]
    have hfin := ((hstep8.mul_left (C ^ (p - 2))).mul_right (L f)).neg
    have hpowC : C ^ (p - 2) * (C * (L ^ (p - 1)) C) * L f = C ^ (p - 1) * (L ^ (p - 1)) C * L f := by
      rw [← mul_assoc (C ^ (p - 2)) C, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
    rwa [hpowC] at hfin
  intro f
  have hC_f := lemma_C DR p e he C hC f
  have hD_f := hlemma_D f
  have hsum := hD_f.add hC_f
  obtain ⟨w, hw⟩ := hsum
  refine ⟨w, ?_⟩
  change (A ^ p) f - C ^ p * A f = ((p : ℤ) ^ (e + 1)) • w
  rw [← hw]
  ring

/-- Universal lifting theorem for p = 2. -/
theorem lift_two (DR : RingDeriv R)
    (htf : ∀ (m : ℤ) (x : R), m ≠ 0 → m • x = 0 → x = 0)
    (e : ℕ) (he : 1 ≤ e) (C : R)
    (hC : ModM ((2 : ℤ) ^ (e + 1)) (DR.toFun C) 0)
    (hstep : OpMod ((2 : ℤ) ^ e) (DR.toLinearMap ^ (2 ^ (e + 1))) (mulLeft C * DR.toLinearMap ^ (2 ^ e))) :
    OpMod ((2 : ℤ) ^ (e + 1)) (DR.toLinearMap ^ (2 ^ (e + 2))) (mulLeft (C ^ 2) * DR.toLinearMap ^ (2 ^ (e + 1))) := by
  let L : Module.End ℤ R := DR.toLinearMap ^ (2 ^ e)
  let A : Module.End ℤ R := L ^ 2
  let B : Module.End ℤ R := mulLeft C * L
  have hA_eq : A = DR.toLinearMap ^ (2 ^ (e + 1)) := by
    dsimp only [A, L]; rw [← pow_mul, ← pow_succ]
  have hA2_eq : A ^ 2 = DR.toLinearMap ^ (2 ^ (e + 2)) := by
    rw [hA_eq, ← pow_mul, ← pow_succ]
  rw [← hA2_eq, ← hA_eq]
  have h2e_ne : ((2 : ℤ) ^ e) ≠ 0 := by positivity
  obtain ⟨E, hE⟩ := exists_linear_div htf ((2 : ℤ) ^ e) h2e_ne (A - B) (fun x => by
    rw [← hA_eq] at hstep; exact hstep x)
  have hAB : A = B + ((2 : ℤ) ^ e) • E := by
    have := eq_add_of_sub_eq hE
    simpa [add_comm] using this
  have hcomm_LC : ∀ f : R, ModM ((2 : ℤ) ^ (e + 1)) (L (C * f)) (C * L f) := by
    intro f
    have hL : ∀ x, L x = DR.toFun^[2 ^ e] x := fun x => (DR.iter_eq_pow_linearMap _ _).symm
    rw [hL, hL, DR.iter_mul, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq, Nat.sub_zero]
    have hrest : ModM ((2 : ℤ) ^ (e + 1))
        (∑ j ∈ Finset.range (2 ^ e),
          (Nat.choose (2 ^ e) (j + 1) : R) * DR.toFun^[j + 1] C * DR.toFun^[2 ^ e - (j + 1)] f) 0 := by
      rw [← Finset.sum_const_zero]
      apply ModM.sum
      intro j _
      have h1 := (D_iter_mem_ideal DR hC (j + 1) (Nat.succ_pos j)).mul_left (Nat.choose (2 ^ e) (j + 1) : R)
      simpa [mul_assoc] using h1.mul_right (DR.toFun^[2 ^ e - (j + 1)] f)
    simpa using hrest.add (ModM.refl _ (C * DR.toFun^[2 ^ e] f))
  have hcomm_AC : ∀ f : R, ModM ((2 : ℤ) ^ (e + 1)) (A (C * f)) (C * A f) := by
    intro f
    have hA : ∀ x, A x = L (L x) := fun x => by dsimp only [A]; rw [sq, end_mul]
    rw [hA, hA]
    exact ((hcomm_LC f).map_linear L).trans (hcomm_LC (L f))
  have hB2 : ∀ f : R, ModM ((2 : ℤ) ^ (e + 1)) ((B ^ 2) f) (C ^ 2 * A f) := by
    intro f
    change ModM _ (C * L (C * L f)) (C ^ 2 * A f)
    have h1 := (hcomm_LC (L f)).mul_left C
    have h2 : C * (C * L (L f)) = C ^ 2 * A f := by
      dsimp only [A]; rw [sq, sq, end_mul, mul_assoc]
    rwa [h2] at h1
  intro f
  have h2e_dvd_sq : (2 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ e * (2 : ℤ) ^ e := by
    rw [← pow_add]; exact pow_dvd_pow 2 (by omega)
  have hA2_sub : (A ^ 2) f - (B ^ 2) f =
      ((B * A - A * B) f) + ((2 : ℤ) ^ (e + 1)) • (E (B f)) + ((2 : ℤ) ^ e * (2 : ℤ) ^ e) • ((E ^ 2) f) := by
    have hBA : B * A - A * B = ((2 : ℤ) ^ e) • (B * E - E * B) := by
      rw [hAB]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    have hA2 : A ^ 2 = B ^ 2 + ((2 : ℤ) ^ e) • (B * E + E * B) + ((2 : ℤ) ^ e * (2 : ℤ) ^ e) • (E ^ 2) := by
      rw [hAB, sq, sq, sq]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, mul_smul]
      abel
    have hcomb : A ^ 2 - B ^ 2 =
        (B * A - A * B) + ((2 : ℤ) ^ (e + 1)) • (E * B) + ((2 : ℤ) ^ e * (2 : ℤ) ^ e) • (E ^ 2) := by
      rw [hA2, hBA, pow_succ' (2 : ℤ) e, two_mul, add_smul]
      simp only [smul_add, smul_sub]
      abel
    exact congrArg (fun T : Module.End ℤ R => T f) hcomb
  have hBA0 : ModM ((2 : ℤ) ^ (e + 1)) ((B * A - A * B) f) 0 := by
    have h1 : (B * A - A * B) f = -(A (C * L f) - C * A (L f)) := by
      change C * L (A f) - A (C * L f) = -(A (C * L f) - C * A (L f))
      have hLA : L (A f) = A (L f) := by
        dsimp only [A]; rw [← end_mul, ← end_mul, ← pow_succ', ← pow_succ]
      rw [hLA]; ring
    rw [h1]
    obtain ⟨w, hw⟩ := hcomm_AC (L f)
    exact ⟨-w, by rw [sub_zero, smul_neg, ← hw]⟩
  have hA2_B2 : ModM ((2 : ℤ) ^ (e + 1)) ((A ^ 2) f) ((B ^ 2) f) := by
    obtain ⟨w₁, hw₁⟩ := hBA0
    obtain ⟨k, hk⟩ := h2e_dvd_sq
    refine ⟨w₁ + E (B f) + k • (E ^ 2) f, ?_⟩
    rw [hA2_sub, sub_zero] at *
    rw [hw₁, hk, mul_smul, smul_add, smul_add]
  exact hA2_B2.trans (hB2 f)

end AbstractLifting

/-! ### Section 6: Instantiating on QuadPoly ℤ, Prime-Power Periodicity, and CRT -/

section Periodicity

lemma D_Y_pow_mod (m : ℕ) (k : ℕ) :
    ModM (m : ℤ) ((QuadPoly.D ℤ).toFun ((QuadPoly.Y : QuadPoly ℤ) ^ (m * k))) 0 := by
  cases hm : m * k with
  | zero =>
    rw [pow_zero, (QuadPoly.D ℤ).map_one]
    exact ModM.refl _ 0
  | succ r =>
    rw [(QuadPoly.D ℤ).map_pow]
    have h1 : ((r + 1 : ℕ) : QuadPoly ℤ) = (m : ℤ) • ((k : ℤ) • (1 : QuadPoly ℤ)) := by
      rw [← hm]; simp
    refine ⟨((k : ℤ) • (1 : QuadPoly ℤ)) * QuadPoly.Y ^ r * (QuadPoly.D ℤ).toFun QuadPoly.Y, ?_⟩
    rw [sub_zero, h1, smul_mul_assoc, smul_mul_assoc]

lemma odd_prime_pow_op (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ e : ℕ, 1 ≤ e →
      OpMod ((p : ℤ) ^ e)
        ((QuadPoly.D ℤ).toLinearMap ^ (p ^ e))
        (mulLeft ((cInt p ^ (p ^ (e - 1))) • (QuadPoly.Y : QuadPoly ℤ) ^ (2 * p ^ e)) *
          (QuadPoly.D ℤ).toLinearMap ^ (p ^ (e - 1)))
  | 0, h => absurd h (by omega)
  | 1, _ => by
    intro x
    simp only [pow_one, Nat.sub_self, pow_zero, end_mul, mulLeft_apply,
      ← (QuadPoly.D ℤ).iter_eq_pow_linearMap]
    obtain ⟨w, hw⟩ := QuadPoly.base_odd_int p hp2 x
    refine ⟨w, ?_⟩
    rw [smul_mul_assoc]
    exact hw
  | e + 1, _ => by
    cases e with
    | zero =>
      intro x
      simp only [zero_add, pow_one, Nat.sub_self, pow_zero, end_mul, mulLeft_apply,
        ← (QuadPoly.D ℤ).iter_eq_pow_linearMap]
      obtain ⟨w, hw⟩ := QuadPoly.base_odd_int p hp2 x
      refine ⟨w, ?_⟩
      rw [smul_mul_assoc]
      exact hw
    | succ m =>
      have ih := odd_prime_pow_op p hp2 (m + 1) (by omega)
      set C : QuadPoly ℤ := (cInt p ^ (p ^ m)) • (QuadPoly.Y : QuadPoly ℤ) ^ (2 * p ^ (m + 1))
      have hC : ModM ((p : ℤ) ^ (m + 1)) ((QuadPoly.D ℤ).toFun C) 0 := by
        dsimp only [C]
        rw [(QuadPoly.D ℤ).map_zsmul, show 2 * p ^ (m + 1) = p ^ (m + 1) * 2 by ring]
        have h1 := (D_Y_pow_mod (p ^ (m + 1)) 2).zsmul (cInt p ^ (p ^ m))
        simpa [Nat.cast_pow] using h1
      have hlift := lift_odd (QuadPoly.D ℤ) QuadPoly.int_torsion_free p hp2 (m + 1) (by omega) C hC ih
      have hCp : C ^ p = (cInt p ^ (p ^ (m + 1))) • (QuadPoly.Y : QuadPoly ℤ) ^ (2 * p ^ (m + 2)) := by
        dsimp only [C]
        rw [_root_.smul_pow, ← pow_mul, ← pow_mul, ← pow_succ]
        have : 2 * p ^ (m + 1) * p = 2 * p ^ (m + 2) := by rw [pow_succ]; ring
        rw [this]
      simpa only [hCp, Nat.add_sub_cancel] using hlift

lemma two_pow_op :
    ∀ e : ℕ, 1 ≤ e →
      OpMod ((2 : ℤ) ^ e)
        ((QuadPoly.D ℤ).toLinearMap ^ (2 ^ (e + 1)))
        (mulLeft ((QuadPoly.Y : QuadPoly ℤ) ^ (2 ^ (e + 1))) *
          (QuadPoly.D ℤ).toLinearMap ^ (2 ^ e))
  | 0, h => absurd h (by omega)
  | 1, _ => by
    intro x
    simp only [pow_one, end_mul, mulLeft_apply, ← (QuadPoly.D ℤ).iter_eq_pow_linearMap]
    exact QuadPoly.base_two_int x
  | e + 1, _ => by
    cases e with
    | zero =>
      intro x
      simp only [zero_add, pow_one, end_mul, mulLeft_apply, ← (QuadPoly.D ℤ).iter_eq_pow_linearMap]
      exact QuadPoly.base_two_int x
    | succ m =>
      have ih := two_pow_op (m + 1) (by omega)
      set C : QuadPoly ℤ := (QuadPoly.Y : QuadPoly ℤ) ^ (2 ^ (m + 2))
      have hC : ModM ((2 : ℤ) ^ (m + 2)) ((QuadPoly.D ℤ).toFun C) 0 := by
        dsimp only [C]
        have h1 := D_Y_pow_mod (2 ^ (m + 2)) 1
        simpa only [mul_one, Nat.cast_pow, Nat.cast_ofNat] using h1
      have hlift := lift_two (QuadPoly.D ℤ) QuadPoly.int_torsion_free (m + 1) (by omega) C hC ih
      have hC2 : C ^ 2 = (QuadPoly.Y : QuadPoly ℤ) ^ (2 ^ (m + 3)) := by
        dsimp only [C]
        rw [← pow_mul, ← pow_succ]
      simpa only [hC2] using hlift

lemma iter_zmod_scale {f : ℕ → ℤ} {M c : ℤ} {N h : ℕ}
    (hstep : ∀ n : ℕ, N ≤ n → f (n + h) ≡ c * f n [ZMOD M]) :
    ∀ (t n : ℕ), N ≤ n → f (n + t * h) ≡ c ^ t * f n [ZMOD M]
  | 0, n, _ => by simp [Int.ModEq.refl]
  | t + 1, n, hn => by
    rw [add_mul, one_mul, ← add_assoc]
    have h1 := hstep (n + t * h) (by omega)
    have h2 := (iter_zmod_scale hstep t n hn).mul_left c
    rw [← mul_assoc, ← pow_succ'] at h2
    exact h1.trans h2

lemma iter_zmod_period {f : ℕ → ℤ} {M : ℤ} {N d : ℕ}
    (hstep : ∀ n : ℕ, N ≤ n → f (n + d) ≡ f n [ZMOD M]) (t n : ℕ) (hn : N ≤ n) :
    f (n + t * d) ≡ f n [ZMOD M] := by
  have h := iter_zmod_scale (c := 1) (fun m hm => by simpa using hstep m hm) t n hn
  simpa using h

lemma period_prime_pow (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (k₀ : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      OMA.S_oeis_a281184.A (n + (Nat.totient (p ^ e)) ^ 2) k₀ ≡
      OMA.S_oeis_a281184.A n k₀ [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨2 ^ (e - 1), fun n hn => ?_⟩
    have hstep : ∀ m : ℕ, 2 ^ (e - 1) ≤ m →
        OMA.S_oeis_a281184.A (m + 2 ^ (e - 1)) k₀ ≡
        OMA.S_oeis_a281184.A m k₀ [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
      intro m hm
      have h2e_eq : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he]
      have h2m : 2 ^ e ≤ 2 * m := by
        rw [h2e_eq]; exact Nat.mul_le_mul_left 2 hm
      set r := 2 * m - 2 ^ e
      have hr : 2 ^ e + r = 2 * m := Nat.add_sub_of_le h2m
      have hr2 : 2 ^ (e + 1) + r = 2 * (m + 2 ^ (e - 1)) := by
        have h1 : 2 ^ (e + 1) = 2 ^ e + 2 * 2 ^ (e - 1) := by
          rw [pow_succ', two_mul, h2e_eq]
        omega
      obtain ⟨w, hw⟩ := two_pow_op e he (((QuadPoly.D ℤ).toLinearMap ^ r) ((QuadPoly.Y : QuadPoly ℤ) ^ k₀))
      have hev := congrArg QuadPoly.ev1 hw
      simp only [map_sub, map_zsmul, end_mul, mulLeft_apply, map_mul, map_pow,
        QuadPoly.ev1_Y, one_pow, one_mul, smul_eq_mul] at hev
      rw [← end_mul, ← end_mul, ← pow_add, ← pow_add, hr, hr2,
        ← (QuadPoly.D ℤ).iter_eq_pow_linearMap, ← (QuadPoly.D ℤ).iter_eq_pow_linearMap,
        QuadPoly.ev1_iter_D_Y_pow, QuadPoly.ev1_iter_D_Y_pow] at hev
      rw [Int.modEq_iff_dvd]
      refine ⟨-QuadPoly.ev1 w, ?_⟩
      push_cast
      linarith
    have hphi : Nat.totient (2 ^ e) = 2 ^ (e - 1) := by
      rw [Nat.totient_prime_pow hp (by omega)]
      simp
    rw [hphi, sq]
    exact iter_zmod_period (f := fun m => OMA.S_oeis_a281184.A m k₀) hstep (2 ^ (e - 1)) n hn
  · refine ⟨p ^ (e - 1), fun n hn => ?_⟩
    have hphi : Nat.totient (p ^ e) = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp (by omega)
    obtain ⟨q, hq⟩ := hp.odd_of_ne_two hp2
    set h := p ^ (e - 1) * ((p - 1) / 2)
    have h2h : 2 * h = Nat.totient (p ^ e) := by
      rw [hphi]
      dsimp only [h]
      have : 2 * ((p - 1) / 2) = p - 1 := by omega
      calc 2 * (p ^ (e - 1) * ((p - 1) / 2)) = p ^ (e - 1) * (2 * ((p - 1) / 2)) := by ring
        _ = p ^ (e - 1) * (p - 1) := by rw [this]
    set ce : ℤ := cInt p ^ (p ^ (e - 1))
    have hstep : ∀ m : ℕ, p ^ (e - 1) ≤ m →
        OMA.S_oeis_a281184.A (m + h) k₀ ≡
        ce * OMA.S_oeis_a281184.A m k₀ [ZMOD ((p ^ e : ℕ) : ℤ)] := by
      intro m hm
      have h2m : p ^ (e - 1) ≤ 2 * m := by omega
      set r := 2 * m - p ^ (e - 1)
      have hr : p ^ (e - 1) + r = 2 * m := Nat.add_sub_of_le h2m
      have hr2 : p ^ e + r = 2 * (m + h) := by
        have hpe_eq : p ^ e = p ^ (e - 1) + 2 * h := by
          rw [h2h, hphi]
          calc p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
            _ = p ^ (e - 1) * (1 + (p - 1)) := by congr 1; omega
            _ = p ^ (e - 1) + p ^ (e - 1) * (p - 1) := by ring
        omega
      obtain ⟨w, hw⟩ := odd_prime_pow_op p hp2 e he (((QuadPoly.D ℤ).toLinearMap ^ r) ((QuadPoly.Y : QuadPoly ℤ) ^ k₀))
      have hev := congrArg QuadPoly.ev1 hw
      simp only [map_sub, map_zsmul, end_mul, mulLeft_apply, map_mul, map_pow,
        QuadPoly.ev1_Y, one_pow, mul_one, smul_eq_mul] at hev
      rw [← end_mul, ← end_mul, ← pow_add, ← pow_add, hr, hr2,
        ← (QuadPoly.D ℤ).iter_eq_pow_linearMap, ← (QuadPoly.D ℤ).iter_eq_pow_linearMap,
        QuadPoly.ev1_iter_D_Y_pow, QuadPoly.ev1_iter_D_Y_pow] at hev
      rw [Int.modEq_iff_dvd]
      refine ⟨-QuadPoly.ev1 w, ?_⟩
      push_cast
      linarith
    have hiter := iter_zmod_scale (f := fun m => OMA.S_oeis_a281184.A m k₀) hstep (2 * Nat.totient (p ^ e)) n hn
    have hmul_eq : 2 * Nat.totient (p ^ e) * h = (Nat.totient (p ^ e)) ^ 2 := by
      calc 2 * Nat.totient (p ^ e) * h = Nat.totient (p ^ e) * (2 * h) := by ring
        _ = Nat.totient (p ^ e) * Nat.totient (p ^ e) := by rw [h2h]
        _ = (Nat.totient (p ^ e)) ^ 2 := by rw [sq]
    rw [hmul_eq] at hiter
    have hcop : IsCoprime ce ((p ^ e : ℕ) : ℤ) := by
      dsimp only [ce]
      rw [Nat.cast_pow]
      exact ((cInt_coprime p hp hp2).pow_left).pow_right
    have heuler : ce ^ Nat.totient (p ^ e) ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
      have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      obtain ⟨u, v, huv⟩ := hcop
      have huv_z : (u : ZMod (p ^ e)) * (ce : ZMod (p ^ e)) = 1 := by
        have h1 := congrArg (fun z : ℤ => (z : ZMod (p ^ e))) huv
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
          add_zero, Int.cast_one] at h1
        exact h1
      let cu : (ZMod (p ^ e))ˣ :=
        ⟨(ce : ZMod (p ^ e)), (u : ZMod (p ^ e)), by rw [mul_comm]; exact huv_z, huv_z⟩
      have hpow_u : cu ^ Nat.totient (p ^ e) = 1 := by
        rw [← ZMod.card_units_eq_totient]
        exact pow_card_eq_one
      have hpow_z : ((ce ^ Nat.totient (p ^ e) : ℤ) : ZMod (p ^ e)) = ((1 : ℤ) : ZMod (p ^ e)) := by
        have hval : (cu : ZMod (p ^ e)) ^ Nat.totient (p ^ e) = 1 := by
          rw [← Units.val_pow_eq_pow_val, hpow_u, Units.val_one]
        rw [Int.cast_pow, Int.cast_one]
        exact hval
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hpow_z
    have hpow1 : ce ^ (2 * Nat.totient (p ^ e)) ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
      rw [mul_comm, pow_mul]
      simpa using heuler.pow 2
    exact hiter.trans (by simpa using hpow1.mul_right (OMA.S_oeis_a281184.A n k₀))

lemma period_all (k₀ : ℕ) : ∀ m : ℕ, 0 < m →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      OMA.S_oeis_a281184.A (n + (Nat.totient m) ^ 2) k₀ ≡
      OMA.S_oeis_a281184.A n k₀ [ZMOD (m : ℤ)] := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨0, fun n _ => ?_⟩
      simp [Int.modEq_one]
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      set e := m.factorization p
      have he : 1 ≤ e := hp.factorization_pos_of_dvd hm.ne' (Nat.minFac_dvd m)
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      set m' := m / p ^ e
      have hmul : p ^ e * m' = m := Nat.mul_div_cancel' hpe_dvd
      have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hpe_dvd) (pow_pos hp.pos e)
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hm'_lt : m' < m := by
        calc m' = 1 * m' := (one_mul m').symm
          _ < p ^ e * m' := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm'_pos
          _ = m := hmul
      have hcop : Nat.Coprime (p ^ e) m' := by
        have hndvd : ¬ p ∣ m' := by
          intro hdvd
          have h1 : p ^ (e + 1) ∣ m := by
            rw [← hmul, pow_succ]
            exact mul_dvd_mul_left (p ^ e) hdvd
          have h2 : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization hm.ne').mp h1
          omega
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      obtain ⟨N₁, hN₁⟩ := period_prime_pow p e hp he k₀
      obtain ⟨N₂, hN₂⟩ := ih m' hm'_lt hm'_pos
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hphi_mul : Nat.totient m = Nat.totient (p ^ e) * Nat.totient m' := by
        rw [← hmul, Nat.totient_mul hcop]
      have hsq : (Nat.totient m) ^ 2 = (Nat.totient (p ^ e)) ^ 2 * (Nat.totient m') ^ 2 := by
        rw [hphi_mul, mul_pow]
      have hmod1 : OMA.S_oeis_a281184.A (n + (Nat.totient m) ^ 2) k₀ ≡
          OMA.S_oeis_a281184.A n k₀ [ZMOD ((p ^ e : ℕ) : ℤ)] := by
        rw [hsq, mul_comm]
        exact iter_zmod_period (f := fun j => OMA.S_oeis_a281184.A j k₀) hN₁ ((Nat.totient m') ^ 2) n (le_of_max_le_left hn)
      have hmod2 : OMA.S_oeis_a281184.A (n + (Nat.totient m) ^ 2) k₀ ≡
          OMA.S_oeis_a281184.A n k₀ [ZMOD (m' : ℤ)] := by
        rw [hsq]
        exact iter_zmod_period (f := fun j => OMA.S_oeis_a281184.A j k₀) hN₂ ((Nat.totient (p ^ e)) ^ 2) n (le_of_max_le_right hn)
      have hmod : OMA.S_oeis_a281184.A (n + (Nat.totient m) ^ 2) k₀ ≡
          OMA.S_oeis_a281184.A n k₀ [ZMOD ((p ^ e : ℕ) : ℤ) * (m' : ℤ)] :=
        (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop)).mp ⟨hmod1, hmod2⟩
      rwa [← Nat.cast_mul, hmul] at hmod

end Periodicity

end

end OEISA281184

theorem OMA.solution : type_of% @OMA.S_oeis_a281184.main :=
  fun k hk => OEISA281184.period_all 3 k hk
