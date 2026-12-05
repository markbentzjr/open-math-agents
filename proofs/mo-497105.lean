import OMAStatements.S_mo_497105
import Mathlib

/-!
The answer to MathOverflow 497105 is no: for n = 591403862 the prime p = 1040942311 divides
both 2^n - 5 and 3^n - 7, so their gcd is not 1.

The two congruences 2^n = 5 and 3^n = 7 (mod p) are checked by the kernel through `powMod`,
a square-and-multiply modular power that is proved equal to `a ^ e % p`.
-/

/-- `powMod p f a e` is `a ^ e % p` when `e < 2 ^ f` (`f` is fuel: the number of bits of `e`). -/
def OMA.powMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | f + 1, a, e =>
    if e = 0 then 1 % p
    else if e % 2 = 1 then a * OMA.powMod p f (a * a % p) (e / 2) % p
    else OMA.powMod p f (a * a % p) (e / 2)

theorem OMA.powMod_eq (p : ℕ) : ∀ f a e : ℕ, e < 2 ^ f → OMA.powMod p f a e = a ^ e % p := by
  intro f
  induction f with
  | zero => intro a e he; simp at he; subst he; simp [OMA.powMod]
  | succ f ih =>
    intro a e he
    unfold OMA.powMod
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ f := by omega
      have key : a ^ e = a * (a * a) ^ (e / 2) := by
        conv_lhs => rw [← Nat.div_add_mod e 2, h1]
        rw [pow_succ, pow_mul, pow_two, mul_comm]
      rw [ih _ _ hlt, key, Nat.mul_mod a ((a * a) ^ (e / 2)), Nat.pow_mod (a * a),
        Nat.mul_mod a (_ % p), Nat.mod_mod]
    · have hlt : e / 2 < 2 ^ f := by omega
      have key : a ^ e = (a * a) ^ (e / 2) := by
        conv_lhs => rw [← Nat.div_add_mod e 2, show e % 2 = 0 by omega]
        rw [add_zero, pow_mul, pow_two]
      rw [ih _ _ hlt, key, Nat.pow_mod (a * a)]

/-- A congruence between naturals, read as a divisibility between integers. -/
theorem OMA.dvd_of_pow_mod (p a r N : ℕ) (h : a ^ N % p = r % p) :
    (p : ℤ) ∣ (a : ℤ) ^ N - (r : ℤ) := by
  have h' : r ≡ a ^ N [MOD p] := h.symm
  have := Nat.modEq_iff_dvd.mp h'
  simpa using this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497105.main) := by
  intro h
  have h1 := h 591403862 (by norm_num)
  have e2 : 2 ^ 591403862 % 1040942311 = 5 % 1040942311 := by
    rw [← OMA.powMod_eq 1040942311 30 2 591403862 (by norm_num)]; decide +kernel
  have e3 : 3 ^ 591403862 % 1040942311 = 7 % 1040942311 := by
    rw [← OMA.powMod_eq 1040942311 30 3 591403862 (by norm_num)]; decide +kernel
  have d2 := OMA.dvd_of_pow_mod _ _ _ _ e2
  have d3 := OMA.dvd_of_pow_mod _ _ _ _ e3
  simp only [Nat.cast_ofNat] at d2 d3
  have := Int.dvd_coe_gcd d2 d3
  rw [h1] at this
  norm_num at this
