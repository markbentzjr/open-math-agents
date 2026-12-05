import FormalConjectures.OEIS.«107247»

-- SPDX-License-Identifier: Apache-2.0
-- Original proof: HudZah; preceding proof record: romechenko.

open OeisA107247

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OeisA107247.known_prime_and_semiprimes := by
  have large : (a 27).IsSemiprime := by
    rw [show a 27 = 71 * 5045088967 by decide +kernel]
    exact Nat.Prime.mul_isAlmostPrime_two (by decide) (by norm_num)
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, large⟩ <;>
    (change _ ≠ 0 ∧ (Nat.primeFactorsList _).length = 2; decide +kernel)
