import OMAStatements.S_oeis_a340615
import Mathlib

namespace OMA.S_oeis_a340615

theorem kk_small (m : ℝ) (hm : 1 < m) (n : ℕ) (hn : n ≤ 4) : kk m n = n := by
  unfold kk
  have h5 : (0 : ℝ) < m * 5 := by positivity
  have : ⌊((n : ℝ) + 1) / (m * 5)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero, div_lt_one h5]
    have : (n : ℝ) ≤ 4 := by exact_mod_cast hn
    nlinarith
  omega

end OMA.S_oeis_a340615

theorem OMA.solution : type_of% @OMA.S_oeis_a340615.main := by
  intro m hm hb
  have h1 := OMA.S_oeis_a340615.kk_small m hm 1 (by norm_num)
  have h4 := OMA.S_oeis_a340615.kk_small m hm 4 (by norm_num)
  have : OMA.S_oeis_a340615.f m 1 = OMA.S_oeis_a340615.f m 4 := by
    simp [OMA.S_oeis_a340615.f, h1, h4]
  have := hb.1 this
  omega
