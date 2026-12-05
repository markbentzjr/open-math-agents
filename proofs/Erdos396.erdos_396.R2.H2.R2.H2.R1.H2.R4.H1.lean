import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H1`

For an odd prime `p > 2` and `n` satisfying `2 * (n % p) < p`, we prove
`(∃ j ≥ 2, p ^ j ≤ 2 * (n % p ^ j)) ↔ (∃ r ≥ 1, p < 2 * ((n / p ^ r) % p))`
using the base-`p` digit decomposition `n % p ^ (r + 1) = n % p ^ r + p ^ r * ((n / p ^ r) % p)`
and the least carry position `Nat.find`.
-/

private lemma mod_pow_succ_eq (n p r : ℕ) :
    n % p ^ (r + 1) = n % p ^ r + p ^ r * ((n / p ^ r) % p) := by
  have h1 : n = n % p ^ r + p ^ r * (n / p ^ r) := (Nat.mod_add_div n (p ^ r)).symm
  have h2 : n / p ^ r = (n / p ^ r) % p + p * ((n / p ^ r) / p) :=
    (Nat.mod_add_div (n / p ^ r) p).symm
  have h3 : n = (n % p ^ r + p ^ r * ((n / p ^ r) % p)) + p ^ (r + 1) * ((n / p ^ r) / p) := by
    calc n = n % p ^ r + p ^ r * (n / p ^ r) := h1
      _ = n % p ^ r + p ^ r * ((n / p ^ r) % p + p * ((n / p ^ r) / p)) :=
            congrArg (fun x => n % p ^ r + p ^ r * x) h2
      _ = (n % p ^ r + p ^ r * ((n / p ^ r) % p)) + p ^ (r + 1) * ((n / p ^ r) / p) := by
            rw [pow_succ]; ring
  rcases eq_or_ne p 0 with rfl | hp0
  · cases r with
    | zero => simp [Nat.mod_one]
    | succ r => simp
  · have hlt : n % p ^ r + p ^ r * ((n / p ^ r) % p) < p ^ (r + 1) := by
      have hm1 : n % p ^ r < p ^ r := Nat.mod_lt n (Nat.pow_pos (Nat.pos_of_ne_zero hp0))
      have hm2 : (n / p ^ r) % p + 1 ≤ p := Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)
      calc n % p ^ r + p ^ r * ((n / p ^ r) % p)
          < p ^ r + p ^ r * ((n / p ^ r) % p) := Nat.add_lt_add_right hm1 _
        _ = p ^ r * ((n / p ^ r) % p + 1) := by ring
        _ ≤ p ^ r * p := Nat.mul_le_mul_left _ hm2
        _ = p ^ (r + 1) := (pow_succ p r).symm
    conv_lhs => rw [h3]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hlt

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4.H1 := by
  classical
  intro n p hp hp2 h0
  constructor
  · intro hex
    have hex1 : ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
      rcases hex with ⟨j, hj2, hcj⟩
      exact ⟨j, by omega, hcj⟩
    let j0 := Nat.find hex1
    have hj0_spec : 1 ≤ j0 ∧ p ^ j0 ≤ 2 * (n % p ^ j0) := Nat.find_spec hex1
    have hj0_ne1 : j0 ≠ 1 := by
      intro h1
      have hbad := hj0_spec.2
      rw [h1, pow_one] at hbad
      omega
    have hj0_ge2 : 2 ≤ j0 := by omega
    let r := j0 - 1
    have hr1 : 1 ≤ r := by omega
    have hj0_eq : j0 = r + 1 := by omega
    have hlt_min : 2 * (n % p ^ r) < p ^ r := by
      by_contra hge
      push_neg at hge
      exact Nat.find_min hex1 (show r < j0 by omega) ⟨hr1, hge⟩
    have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
      rw [← hj0_eq]
      exact hj0_spec.2
    rw [mod_pow_succ_eq] at hcarry
    refine ⟨r, hr1, ?_⟩
    by_contra hle
    push_neg at hle
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have h2d_le : 2 * ((n / p ^ r) % p) ≤ p - 1 := by
      rcases hp_odd with ⟨m, hm⟩
      omega
    have hbound : 2 * (n % p ^ r + p ^ r * ((n / p ^ r) % p)) < p ^ (r + 1) := by
      have hmul : p ^ r * (2 * ((n / p ^ r) % p)) ≤ p ^ r * (p - 1) :=
        Nat.mul_le_mul_left _ h2d_le
      have hpr_eq : p ^ r + p ^ r * (p - 1) = p ^ (r + 1) := by
        calc p ^ r + p ^ r * (p - 1) = p ^ r * (1 + (p - 1)) := by ring
          _ = p ^ r * p := by rw [Nat.add_sub_of_le (by omega)]
          _ = p ^ (r + 1) := (pow_succ p r).symm
      calc 2 * (n % p ^ r + p ^ r * ((n / p ^ r) % p))
          = 2 * (n % p ^ r) + p ^ r * (2 * ((n / p ^ r) % p)) := by ring
        _ < p ^ r + p ^ r * (p - 1) := by omega
        _ = p ^ (r + 1) := hpr_eq
    omega
  · rintro ⟨r, hr1, hdig⟩
    refine ⟨r + 1, by omega, ?_⟩
    rw [mod_pow_succ_eq]
    have h1 : p ^ (r + 1) ≤ p ^ r * (2 * ((n / p ^ r) % p)) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left (p ^ r) (by omega)
    calc p ^ (r + 1)
        ≤ p ^ r * (2 * ((n / p ^ r) % p)) := h1
      _ ≤ 2 * (n % p ^ r) + p ^ r * (2 * ((n / p ^ r) % p)) := Nat.le_add_left _ _
      _ = 2 * (n % p ^ r + p ^ r * ((n / p ^ r) % p)) := by ring
