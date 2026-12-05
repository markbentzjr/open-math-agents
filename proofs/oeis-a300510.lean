import OMAStatements.S_oeis_a300510

/-!
# A counterexample to Zhi-Wei Sun’s 2–5 conjecture

Joey Lu reported the witness and its coprime divisors in Counterexamples
to thirteen conjectures of Zhi-Wei Sun on representations of integers.
The mathematical criterion of Leonhard Euler is Theorem 1 of the paper
by Joshua Harrington, Lenny Jones and Alicia Lamarche on sums of two
squares in the ring of integers modulo n.
-/

namespace SunTwoFive

/-- Euler's two-square criterion descends to a divisor coprime to its complementary divisor. -/
theorem bad_factor {r d : ℕ} (hr : r ≠ 0) (hd : d ∣ r)
    (hc : d.Coprime (r / d)) (hmod : d % 4 = 3) (x y : ℕ) : r ≠ x^2+y^2 := by
  intro hrep
  have hprod : d * (r / d) = r := Nat.mul_div_cancel' hd
  have hnz : d ≠ 0 ∧ r / d ≠ 0 := mul_ne_zero_iff.mp (hprod.symm ▸ hr)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, d = a ^ 2 + b ^ 2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp hfour
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpdiv := Nat.dvd_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨hp'⟩
    have hpco : ¬ p ∣ r / d := hp'.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hpdiv)
    have hin : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp', hpdiv.trans hd, hr⟩
    have hev := Nat.eq_sq_add_sq_iff.mp ⟨x, y, hrep⟩ p hin hfour
    have hval : padicValNat p d = padicValNat p r := by
      calc
        _ = padicValNat p (d * (r / d)) := by
          rw [padicValNat.mul hnz.1 hnz.2, padicValNat.eq_zero_of_not_dvd hpco, add_zero]
        _ = _ := congrArg _ hprod
    rwa [hval]
  have table : ∀ i j : Fin 4, (i.val ^ 2 + j.val ^ 2) % 4 ≠ 3 := by decide
  apply table ⟨a % 4, Nat.mod_lt _ (by decide)⟩ ⟨b % 4, Nat.mod_lt _ (by decide)⟩
  calc
    _ = (a ^ 2 + b ^ 2) % 4 := ((Nat.mod_modEq a 4).pow 2).add ((Nat.mod_modEq b 4).pow 2)
    _ = 3 := hab ▸ hmod

end SunTwoFive

namespace SunTwoFive

def witness : ℕ := 80397893435

private def coefficient (second : Bool) : ℕ := if second then 5 else 2

/- Each entry is a divisor of the corresponding remainder. Exponents start at zero. -/
private def divisors : Bool → List ℕ
  | false =>
    [6463821268785616099223, 991, 23, 18127, 7, 727, 2200207, 7, 71, 19041129559, 7,
     127, 204895687, 7, 631, 47, 7, 14479, 127, 7, 463, 209887, 1319, 167, 23, 7, 1439,
     15887, 7, 4485599, 431, 7, 127, 79, 7, 23]
  | true =>
    [19, 31, 271, 59, 11, 739, 31, 15731, 400911691, 11, 30232991, 31, 71, 239, 11,
     151, 31, 479, 19, 11, 2659, 31, 20611, 811, 11, 5531, 31, 19, 5519, 11, 151, 31,
     59, 7699, 11, 153377219]

private theorem checked_rows : ∀ (second : Bool) (j : Fin 36),
    let r := witness^2 - 4^j.val * coefficient second
    let d := (divisors second)[j.val]?.getD 0
    r ≠ 0 ∧ d ∣ r ∧ d.Coprime (r / d) ∧ d % 4 = 3 := by
  decide +kernel

theorem all_rows (second : Bool) (k x y : ℕ)
    (h : 4^k * coefficient second + x^2 + y^2 = witness^2) :
    ∃ d, (x^2+y^2) ≠ 0 ∧ d ∣ (x^2+y^2) ∧ d.Coprime ((x^2+y^2) / d) ∧ d % 4 = 3 := by
  have hcoef : 2 ≤ coefficient second := by cases second <;> decide
  have hk : k < 36 := by
    by_contra! hlarge
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 4) hlarge
    have hh := Nat.mul_le_mul hpow hcoef
    have hcut : witness^2 < 4^36 * 2 := by decide
    omega
  have hrem : witness^2 - 4^k * coefficient second = x^2 + y^2 := by omega
  have hh := checked_rows second ⟨k, hk⟩
  dsimp only at hh
  rw [hrem] at hh
  exact ⟨_, hh⟩

theorem divisor_of_representation (m k x y : ℕ) (h : OMA.S_oeis_a300510.P witness m k x y) :
    ∃ d, (x^2+y^2) ≠ 0 ∧ d ∣ (x^2+y^2) ∧ d.Coprime ((x^2+y^2) / d) ∧ d % 4 = 3 := by
  obtain ⟨hm, _, he⟩ := h
  rcases hm with rfl | rfl
  · exact all_rows false k x y he
  · exact all_rows true k x y he

end SunTwoFive

open OMA.S_oeis_a300510 SunTwoFive in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a300510.main) := by
  intro claim
  have hpos : 0 < a witness := (claim witness (by decide)).1 (by decide)
  unfold a at hpos
  obtain ⟨⟨m, k, x, y⟩, h⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  obtain ⟨d, hr, hd, hc, hmod⟩ := divisor_of_representation m k x y h
  exact bad_factor hr hd hc hmod x y rfl
