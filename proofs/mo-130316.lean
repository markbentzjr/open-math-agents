import OMAStatements.S_mo_130316

/-!
# Arithmetic obstruction to 3^a - 2^b

A new kernel-checked parity and modular argument, without external axioms.
Credit: @jaredwilder
-/

theorem OMA.solution : type_of% @OMA.S_mo_130316.main := by
  intro a b n ha hb he
  have odd3 : (3 ^ a) % 2 = 1 := Nat.odd_iff.mp ((by norm_num : Odd (3 : ℕ)).pow)
  have even2 : (2 ^ b) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have ha3 : (3 : ℕ) ∣ 3 ^ a := dvd_pow_self 3 (by omega)
  have hn3 : ¬ (3 : ℕ) ∣ 2 ^ b := by
    intro h
    have hprime : Nat.Prime 3 := by norm_num
    have h' := hprime.dvd_of_dvd_pow h
    norm_num at h'
  constructor
  · omega
  · intro h0
    have hd : 3 ∣ n := Nat.dvd_of_mod_eq_zero h0
    have hsum : 3 ∣ 2 ^ b + n := by rw [← he]; exact ha3
    have hsub : 3 ∣ (2 ^ b + n) - n := Nat.dvd_sub hsum hd
    exact hn3 (by simpa using hsub)
