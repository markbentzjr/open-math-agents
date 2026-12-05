import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H2 := by
  intro n p j hp hj2 hcarry
  set q := p ^ j
  have hq : 0 < q := pow_pos hp.pos j
  have hpow : p ^ 2 ≤ q := Nat.pow_le_pow_right hp.pos hj2
  have hmod_le : n % q ≤ n := Nat.mod_le n q
  have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
  constructor
  · omega
  · have hmul : (2 * (n / q) + 1) * q ≤ 2 * n := by
      have : (2 * (n / q) + 1) * q = 2 * (q * (n / q)) + q := by ring
      omega
    have hle : 2 * (n / q) + 1 ≤ (2 * n) / q := (Nat.le_div_iff_mul_le hq).mpr hmul
    omega
