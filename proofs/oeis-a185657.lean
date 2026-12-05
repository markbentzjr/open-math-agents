import OMAStatements.S_oeis_a185657

-- Problem: A185657: Numbers n such that (n^2 + n + 41) / 43 is prime.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The residue of n^2 + n + 41 modulo 43 depends only on n mod 43, and among the 43 residues
only 1 and 41 make it 0 (n^2 + n + 41 = (n - 1)(n - 41) mod 43). -/

namespace OMA.P_oeis_a185657

theorem res : ∀ r : Fin 43, (r.val ^ 2 + r.val + 41) % 43 = 0 → r.val = 1 ∨ r.val = 41 := by
  decide

end OMA.P_oeis_a185657

theorem OMA.solution : type_of% @OMA.S_oeis_a185657.main := by
  intro n hn
  obtain ⟨_, hdvd, _⟩ := hn
  have hn' : n = 43 * (n / 43) + n % 43 := (Nat.div_add_mod n 43).symm
  generalize n / 43 = q at hn'
  generalize hr : n % 43 = r at hn'
  have e : n ^ 2 + n + 41 = (r ^ 2 + r + 41) + 43 * (43 * q ^ 2 + 2 * q * r + q) := by
    rw [hn']; ring
  have h2 : (r ^ 2 + r + 41) % 43 = 0 := by
    have h := Nat.mod_eq_zero_of_dvd hdvd
    rw [e, Nat.add_mul_mod_self_left] at h
    exact h
  have hrl : r < 43 := by rw [← hr]; exact Nat.mod_lt _ (by norm_num)
  exact OMA.P_oeis_a185657.res ⟨r, hrl⟩ h2
