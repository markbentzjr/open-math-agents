import OMAStatements.S_mo_405893
import Mathlib

/-!
Take `x = 5√3`, of norm `-75 ≡ 1` and with `x^2 = 75 ≡ -1` modulo `19`, so `x^10 ≡ -1`.
Every unit of `ℤ[√3]` has norm `1` (norm `-1` is impossible modulo `3`), hence is `±ε^j` with
`ε = 2 + √3` the fundamental solution of `a^2 - 3 b^2 = 1` (Mathlib's Pell theory). Since
`ε^5 = 362 + 209√3 ≡ 1` modulo `19`, every unit `u` satisfies `u^10 ≡ 1`. A congruence
`x ≡ u` would give `-1 ≡ 1`, that is `19 ∣ 2` in `ℤ[√3]`, which is false.
-/

namespace OMA.P405893

open Pell

abbrev Q := ℤ√3 ⧸ Ideal.span {(19 : ℤ√3)}

/-- The fundamental solution `2 + √3`. -/
def ε : Solution₁ 3 := Solution₁.mk 2 1 (by norm_num)

lemma ε_fund : IsFundamental ε := by
  refine ⟨by simp [ε], by simp [ε], fun {b} hb => ?_⟩
  simp only [ε, Solution₁.x_mk]
  omega

/-- Reduction modulo `19` of a solution, as a unit of the quotient ring. -/
noncomputable def red : Solution₁ 3 →* Qˣ :=
  MonoidHom.toHomUnits
    ((Ideal.Quotient.mk (Ideal.span {(19 : ℤ√3)})).toMonoidHom.comp (unitary (ℤ√3)).subtype)

lemma red_coe (s : Solution₁ 3) :
    ((red s : Qˣ) : Q) = Ideal.Quotient.mk _ (s : ℤ√3) := rfl

lemma red_ε_pow5 : red ε ^ 5 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, red_coe, ← map_pow, Units.val_one, ← map_one (Ideal.Quotient.mk _),
    Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨⟨19, 11⟩, ?_⟩
  have : ((ε : Solution₁ 3) : ℤ√3) = ⟨2, 1⟩ := rfl
  rw [this]
  ext <;> simp [pow_succ, Zsqrtd.ext_iff] <;> norm_num

lemma red_zpow10 (n : ℤ) : red (ε ^ n) ^ 10 = 1 := by
  rw [map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    show ((10 : ℕ) : ℤ) = ((5 : ℕ) : ℤ) * 2 by norm_num, zpow_mul, zpow_natCast, red_ε_pow5]
  simp

lemma red_pow10 (s : Solution₁ 3) : red s ^ 10 = 1 := by
  obtain ⟨n, hn | hn⟩ := ε_fund.eq_zpow_or_neg_zpow s
  · rw [hn]; exact red_zpow10 n
  · rw [hn, ← map_pow, Even.neg_pow (by decide), map_pow]; exact red_zpow10 n

/-- Every unit of `ℤ[√3]` has norm `1`. -/
lemma norm_unit (u : (ℤ√3)ˣ) : (u : ℤ√3).norm = 1 := by
  have h := (Zsqrtd.isUnit_iff_norm_isUnit (u : ℤ√3)).1 u.isUnit
  rcases Int.isUnit_iff.1 h with h | h
  · exact h
  · exfalso
    rw [Zsqrtd.norm_def] at h
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at h3
    generalize ((u : ℤ√3).re : ZMod 3) = a at h3
    generalize ((u : ℤ√3).im : ZMod 3) = b at h3
    revert a b; decide

/-- A unit of `ℤ[√3]` as a Pell solution. -/
def toSol (u : (ℤ√3)ˣ) : Solution₁ 3 :=
  ⟨u, by
    have h := norm_unit u
    have h' : (u : ℤ√3) * star (u : ℤ√3) = 1 := by
      rw [← Zsqrtd.norm_eq_mul_conj, h]; rfl
    exact Unitary.mem_iff_self_mul_star.2 h'⟩

end OMA.P405893

open OMA.P405893 in
theorem OMA.solution : type_of% @OMA.S_mo_405893.main := by
  intro h
  obtain ⟨u, hu⟩ := h ⟨0, 5⟩ (by
    rw [Zsqrtd.norm_def]; norm_num [Int.ModEq])
  have hx : (Ideal.Quotient.mk (Ideal.span {(19 : ℤ√3)}) ⟨0, 5⟩) ^ 10 = -1 := by
    rw [← map_pow, ← map_one (Ideal.Quotient.mk _), ← map_neg, Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    refine ⟨⟨124897204, 0⟩, ?_⟩
    ext <;> simp [pow_succ] <;> norm_num
  have hu' : Ideal.Quotient.mk (Ideal.span {(19 : ℤ√3)}) ⟨0, 5⟩ =
      Ideal.Quotient.mk (Ideal.span {(19 : ℤ√3)}) (u : ℤ√3) :=
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hu)
  have h10 := congrArg Units.val (red_pow10 (toSol u))
  rw [Units.val_pow_eq_pow_val, red_coe, Units.val_one] at h10
  change (Ideal.Quotient.mk _ (u : ℤ√3)) ^ 10 = 1 at h10
  rw [← hu', hx, ← map_one (Ideal.Quotient.mk _), ← map_neg, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h10
  obtain ⟨c, hc⟩ := h10
  have := congrArg Zsqrtd.re hc
  simp at this
  omega
