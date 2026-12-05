import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R1
-- Credit: @weed1231
-- Write n = q * a + r with r < q; then 2 n / q = 2 a + 2 r / q and 2 r / q is 1 exactly when q ≤ 2 r.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1.H1 := by
  intro n q hq
  have hr : n % q < q := Nat.mod_lt n hq
  have hdm : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by
    have := Nat.div_add_mod n q
    nlinarith
  have hdiv : (2 * n) / q = 2 * (n % q) / q + 2 * (n / q) := by
    rw [hdm, Nat.add_mul_div_left _ _ hq]
  rw [hdiv]
  constructor
  · intro h
    by_contra hc
    have : 2 * (n % q) / q = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · intro h
    have : 1 ≤ 2 * (n % q) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    omega
