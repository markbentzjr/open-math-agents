import OMAStatements.S_oeis_a303932

/-!
Refutation of A303932 Conjecture 1 at n = 128779073185, i.e. 2n = 257558146370.
For each of the 38 * 24 pairs (k, m) with 2^k + 3^m < 2n, the number v = 2n - 2^k - 3^m
either has an explicit divisor d with 1 < d < v (so it is not prime), or lies in a residue
class modulo 44 for which quadratic reciprocity shows that 11 is not a square modulo v.
-/

namespace SunA303932

/-- The even number 2n. -/
def N : ℕ := 257558146370

/-- Odd residues r modulo 44, prime to 11, with Legendre symbol (11/r) = -1. -/
def bad (r : ℕ) : Bool := [3, 13, 15, 17, 21, 23, 27, 29, 31, 41].contains r

/-- Row k, column m: a proper divisor of N - 2^k - 3^m, or 0 when the residue test applies. -/
def divs : List (List ℕ) := [
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3],
  [3, 0, 0, 13, 5, 0, 13, 7, 0, 11, 113, 0, 0, 7, 11, 0, 5, 1709, 0, 7, 5, 0, 0, 97],
  [0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3],
  [0, 11, 5, 0, 0, 7, 5, 0, 23, 15797, 0, 7, 271, 0, 0, 127219, 11, 0, 5, 23, 0, 11, 5, 0],
  [0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0],
  [3, 113, 37, 0, 0, 0, 0, 0, 5, 7, 17, 43, 5, 0, 0, 0, 0, 0, 347, 997, 5, 7, 184633, 0],
  [11, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3],
  [3, 7, 0, 11, 53, 0, 0, 7, 11, 0, 5, 13, 0, 7, 5, 0, 0, 13, 5, 0, 13, 18121, 0, 11],
  [7121, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3],
  [0, 0, 157, 251, 5, 7, 131, 0, 0, 0, 0, 0, 5, 97373, 257, 37, 5, 0, 0, 0, 0, 0, 29, 7],
  [61, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0],
  [3, 0, 0, 7, 11, 0, 5, 593, 0, 7, 5, 0, 0, 61, 5, 0, 11467, 283, 0, 11, 67, 0, 0, 61],
  [0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3],
  [0, 7, 263, 0, 0, 1951, 11, 0, 5, 13, 0, 11, 5, 0, 0, 13, 5, 0, 13, 7, 0, 11, 137, 0],
  [0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0],
  [3, 17, 5, 0, 0, 0, 0, 0, 467, 19, 5, 7, 43, 0, 0, 0, 0, 0, 5, 89, 96973, 37, 5, 0],
  [11, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3],
  [3, 19, 0, 7, 5, 0, 0, 47, 5, 0, 101, 135977, 0, 11, 1901, 0, 0, 79, 11, 0, 5, 7, 0, 11],
  [37, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3],
  [0, 0, 5, 8867, 85091, 13, 5, 0, 0, 0, 0, 0, 353, 7, 5, 18397, 19037, 0, 0, 0, 0, 0, 5, 13],
  [1061, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0],
  [3, 0, 0, 59, 5, 0, 19, 257, 0, 11, 17, 0, 0, 41, 11, 0, 5, 7, 0, 11, 5, 0, 0, 7],
  [0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3],
  [0, 11, 5, 0, 0, 29, 5, 0, 1693, 7, 0, 11, 73, 0, 0, 7, 11, 0, 5, 193, 0, 7, 5, 0],
  [0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0],
  [3, 7, 29, 0, 0, 0, 0, 0, 5, 13, 227, 101, 5, 0, 0, 0, 0, 0, 13, 7, 5, 13, 43, 0],
  [11, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3],
  [3, 1409, 0, 11, 8443, 0, 0, 137, 11, 0, 5, 7, 0, 11, 5, 0, 0, 7, 5, 0, 131641, 17, 0, 7],
  [391627, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3],
  [0, 0, 18671, 7, 5, 173, 79, 0, 0, 0, 0, 0, 5, 521, 9791, 7, 5, 0, 0, 0, 0, 0, 47, 107],
  [19, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0],
  [3, 0, 0, 2749, 11, 0, 5, 7, 0, 11, 5, 0, 0, 7, 5, 0, 19, 13, 0, 7, 13, 0, 0, 13],
  [0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3],
  [0, 11, 146987, 0, 0, 7, 11, 0, 5, 19, 0, 7, 5, 0, 0, 14207, 5, 0, 179, 59, 0, 11, 198463, 0],
  [0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0],
  [3, 19, 5, 0, 0, 0, 0, 0, 29, 7, 5, 3511, 359, 0, 0, 0, 0, 0, 5, 19, 73, 7, 5, 0],
  [11, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 3]]

def good (v d : ℕ) : Bool :=
  (decide (1 < d) && decide (d < v) && v % d == 0) || bad (v % 44)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table : (List.range 38).all (fun k => (List.range 24).all (fun m =>
    good (N - 2 ^ k - 3 ^ m) ((divs.getD k []).getD m 0))) = true := by
  decide

theorem isSq11 (x : ZMod 11) :
    IsSquare x ↔ x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9 := by
  constructor
  · rintro ⟨r, rfl⟩
    revert r
    decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨3, by decide⟩

theorem sq11_iff (a : ℕ) :
    IsSquare ((a : ℕ) : ZMod 11) ↔ a % 11 ∈ [0, 1, 3, 4, 5, 9] := by
  rw [← ZMod.natCast_mod a 11, isSq11]
  have hb : a % 11 < 11 := Nat.mod_lt _ (by norm_num)
  generalize a % 11 = b at hb ⊢
  interval_cases b <;> decide

theorem not_sq_of_bad (p : ℕ) (hp : p.Prime) (hb : bad (p % 44) = true) :
    ¬ IsSquare (11 : ZMod p) := by
  haveI := Fact.mk hp
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h4 : p % 4 = (p % 44) % 4 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
  have h11 : p % 11 = (p % 44) % 11 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
  have hlt : p % 44 < 44 := Nat.mod_lt _ (by norm_num)
  have hne : p ≠ 11 := by
    rintro rfl
    revert hb
    decide
  have e11 : (11 : ZMod p) = ((11 : ℕ) : ZMod p) := by norm_cast
  rw [e11]
  generalize p % 44 = r at hb h4 h11 hlt
  interval_cases r <;> simp [bad] at hb <;> norm_num at h4 h11
  all_goals first
    | (rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num), sq11_iff, h11]
       decide)
    | (rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by norm_num) hne, not_not,
         sq11_iff, h11]
       decide)

theorem no_rep (p k m : ℕ) : ¬ OMA.S_oeis_a303932.P 128779073185 p k m := by
  rintro ⟨hp, _, hsq, heq⟩
  have hk : k < 38 := by
    by_contra hk
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hk)
    norm_num at h
    generalize 2 ^ k = A at h heq
    generalize 3 ^ m = B at heq
    omega
  have hm : m < 24 := by
    by_contra hm
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 3) (not_lt.mp hm)
    norm_num at h
    generalize 3 ^ m = B at h heq
    generalize 2 ^ k = A at heq
    omega
  have hall := table
  simp only [List.all_eq_true, List.mem_range] at hall
  have hg := hall k hk m hm
  have hv : N - 2 ^ k - 3 ^ m = p := by
    unfold N
    generalize 2 ^ k = A at heq ⊢
    generalize 3 ^ m = B at heq ⊢
    omega
  rw [hv] at hg
  generalize (divs.getD k []).getD m 0 = d at hg
  unfold good at hg
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  rcases hg with ⟨⟨h1, h2⟩, h3⟩ | hb
  · have hd : d ∣ p := Nat.dvd_of_mod_eq_zero h3
    rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega
  · exact not_sq_of_bad p hp hb hsq

end SunA303932

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303932.main) := by
  intro h
  have hpos := h 128779073185 (by norm_num)
  have hempty : {t : ℕ × ℕ × ℕ | OMA.S_oeis_a303932.P 128779073185 t.1 t.2.1 t.2.2} = ∅ := by
    ext ⟨p, k, m⟩
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact SunA303932.no_rep p k m
  unfold OMA.S_oeis_a303932.a at hpos
  rw [hempty, Set.ncard_empty] at hpos
  exact lt_irrefl 0 hpos
