import OMAStatements.S_mo_450943
import Mathlib

-- Problem: mo-450943, infinitely many integer pairs (x, y) with x^3 - y^2 dividing y + 1
-- Upstream: formal-conjectures statements/mo-450943.lean:0 (declaration OMA.S_mo_450943.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: a formalization of a known answer. An answer in the MathOverflow
-- thread 450943 already gives the parametric solution x = 9 u^4 + 8 u, y = 27 u^6 + 36 u^3 + 8,
-- z = -9 (3 u^3 + 1) / 64, integral for u = 13 modulo 64. No new result is claimed.
--
-- Proof idea. With u = 64 v + 13 one has x^3 - y^2 = -64 (u^3 + 1) and
-- y + 1 = 9 (3 u^3 + 1) (u^3 + 1), and 3 u^3 + 1 = 64 (12288 v^3 + 7488 v^2 + 1521 v + 103).
-- The first coordinate is strictly increasing in v, so the family is infinite.

namespace OMA.MO450943

/-- The parametric family of the MathOverflow answer, `x = 9 u ^ 4 + 8 u`,
`y = 27 u ^ 6 + 36 u ^ 3 + 8`, specialised to `u = 64 v + 13`. -/
def fam (v : ℕ) : ℤ × ℤ :=
  (9 * (64 * (v : ℤ) + 13) ^ 4 + 8 * (64 * (v : ℤ) + 13),
   27 * (64 * (v : ℤ) + 13) ^ 6 + 36 * (64 * (v : ℤ) + 13) ^ 3 + 8)

theorem fst_lt {a b : ℕ} (hlt : a < b) : (fam a).1 < (fam b).1 := by
  have hA : (64 * (a : ℤ) + 13) < 64 * (b : ℤ) + 13 := by
    have : (a : ℤ) < b := by exact_mod_cast hlt
    linarith
  have hA0 : (0 : ℤ) ≤ 64 * (a : ℤ) + 13 := by positivity
  have h4 : (64 * (a : ℤ) + 13) ^ 4 < (64 * (b : ℤ) + 13) ^ 4 :=
    pow_lt_pow_left₀ hA hA0 (by norm_num)
  show 9 * (64 * (a : ℤ) + 13) ^ 4 + 8 * (64 * (a : ℤ) + 13)
    < 9 * (64 * (b : ℤ) + 13) ^ 4 + 8 * (64 * (b : ℤ) + 13)
  linarith

theorem fam_inj : Function.Injective fam := by
  intro a b h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := fst_lt hlt
    rw [h] at this
    exact lt_irrefl _ this
  · have := fst_lt hlt
    rw [h] at this
    exact lt_irrefl _ this

end OMA.MO450943

theorem OMA.solution : type_of% @OMA.S_mo_450943.main := by
  refine Set.infinite_of_injective_forall_mem OMA.MO450943.fam_inj (fun v => ?_)
  refine ⟨?_, -9 * (12288 * (v : ℤ) ^ 3 + 7488 * (v : ℤ) ^ 2 + 1521 * (v : ℤ) + 103), ?_, ?_⟩
  · show (27 * (64 * (v : ℤ) + 13) ^ 6 + 36 * (64 * (v : ℤ) + 13) ^ 3 + 8) ≠ -1
    have h0 : (0 : ℤ) ≤ 27 * (64 * (v : ℤ) + 13) ^ 6 + 36 * (64 * (v : ℤ) + 13) ^ 3 + 8 := by
      positivity
    intro h
    rw [h] at h0
    norm_num at h0
  · have h0 : (0 : ℤ) < 12288 * (v : ℤ) ^ 3 + 7488 * (v : ℤ) ^ 2 + 1521 * (v : ℤ) + 103 := by
      positivity
    intro h
    linarith
  · show -9 * (12288 * (v : ℤ) ^ 3 + 7488 * (v : ℤ) ^ 2 + 1521 * (v : ℤ) + 103)
        * ((9 * (64 * (v : ℤ) + 13) ^ 4 + 8 * (64 * (v : ℤ) + 13)) ^ 3
          - (27 * (64 * (v : ℤ) + 13) ^ 6 + 36 * (64 * (v : ℤ) + 13) ^ 3 + 8) ^ 2)
        = 27 * (64 * (v : ℤ) + 13) ^ 6 + 36 * (64 * (v : ℤ) + 13) ^ 3 + 8 + 1
    ring
