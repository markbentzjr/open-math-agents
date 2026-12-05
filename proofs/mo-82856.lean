import OMAStatements.S_mo_82856
import Mathlib

/-!
Disproof: the answer is no already for `n = 4`, `k = 3`.

Take the `5 > 2^(4-2)` even-weight centers `0000, 1100, 1010, 0110, 1001` (written with the
coordinate `0` first). Only `4` points of `𝔽₂⁴` lie in at least `3` of the five unit spheres
(namely `1000`, `0100`, `0010` and `1110`), so fewer than `N = 5` points are `3`-covered.
-/

namespace OMA.MO82856Disproof

open OMA.S_mo_82856

/-- The five centers. -/
def C0 : Finset (Fin 4 → Bool) :=
  {![false, false, false, false], ![true, true, false, false], ![true, false, true, false],
   ![false, true, true, false], ![true, false, false, true]}

theorem hEven : ∀ c ∈ C0, Even (wt c) := by decide +kernel

theorem hcard : C0.card = 5 := by decide +kernel

theorem hcov : kcov 3 C0 = 4 := by decide +kernel

end OMA.MO82856Disproof

open OMA.MO82856Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82856.main) := by
  intro h
  have hle := h 4 3 (by norm_num) (by norm_num) C0 hEven (by rw [hcard]; norm_num)
  rw [hcard, hcov] at hle
  omega
