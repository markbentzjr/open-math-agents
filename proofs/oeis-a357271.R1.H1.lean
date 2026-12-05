import OMAReductions.R_oeis_a357271_R1
import Mathlib

-- Step oeis-a357271.R1.H1: an instance of the stable marriage problem of order 6 with exactly 48
-- stable matchings. The instance is the Latin instance of the symmetric group S3: list its elements
-- as permutations of {0, 1, 2} in lexicographic order and fix the order g = (0, 1, 3, 2, 4, 5) of them;
-- man m ranks woman m * g_r at place r, and woman m * g_r ranks man m at place 5 - r. The count of
-- stable matchings is checked by the kernel over all 720 permutations of Fin 6 (the instance was found
-- by trying the Latin instances of Z6 and S3 for every order of the group elements).

namespace OMAa357271H1

open OMA.S_oeis_a357271

/-- The ranks that the men give the women: `menR m w` is the rank of woman `w` for man `m`. -/
noncomputable def menR : Fin 6 → Equiv.Perm (Fin 6) := ![
  Equiv.ofBijective ![0, 1, 3, 2, 4, 5] (by decide),
  Equiv.ofBijective ![1, 0, 4, 5, 3, 2] (by decide),
  Equiv.ofBijective ![3, 2, 0, 1, 5, 4] (by decide),
  Equiv.ofBijective ![4, 5, 1, 0, 2, 3] (by decide),
  Equiv.ofBijective ![2, 3, 5, 4, 0, 1] (by decide),
  Equiv.ofBijective ![5, 4, 2, 3, 1, 0] (by decide)]

/-- The ranks that the women give the men: `womenR w m` is the rank of man `m` for woman `w`. -/
noncomputable def womenR : Fin 6 → Equiv.Perm (Fin 6) := ![
  Equiv.ofBijective ![5, 4, 2, 1, 3, 0] (by decide),
  Equiv.ofBijective ![4, 5, 3, 0, 2, 1] (by decide),
  Equiv.ofBijective ![2, 1, 5, 4, 0, 3] (by decide),
  Equiv.ofBijective ![3, 0, 4, 5, 1, 2] (by decide),
  Equiv.ofBijective ![1, 2, 0, 3, 5, 4] (by decide),
  Equiv.ofBijective ![0, 3, 1, 2, 4, 5] (by decide)]

noncomputable def inst : Instance 6 := (menR, womenR)

noncomputable instance stableDec : DecidablePred (IsStable inst) := fun μ => by
  unfold IsStable
  infer_instance

theorem card_stable : (Finset.univ.filter (IsStable inst)).card = 48 := by decide +kernel

end OMAa357271H1

open OMAa357271H1 in
theorem OMA.solution : OMA.R_oeis_a357271_R1.H1 := by
  refine ⟨inst, ?_⟩
  unfold OMA.S_oeis_a357271.numStable
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_stable
