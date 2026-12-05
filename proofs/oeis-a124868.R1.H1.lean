import OMAReductions.R_oeis_a124868_R1
import Mathlib

/-!
# Step H1 of oeis-a124868.R1

Every even m with 16 <= m <= 10000 is p + q with primes 3 < p < q. The kernel checks, for each
such m, that some prime p from an explicit list of primes up to 173 satisfies p < m - p with
m - p prime. Primality is checked by a Boolean trial division by the odd numbers up to the
square root, proved sound against Nat.prime_def_le_sqrt. The range is split into five blocks.
-/

namespace OMA.HelpersA124868

/-- Trial division by `d, d + 2, ...` while `d * d ≤ q`. -/
def trial (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if q < d * d then true else if q % d = 0 then false else trial q fuel (d + 2)

def primeB (q : ℕ) : Bool := 3 ≤ q && q % 2 != 0 && trial q 60 3

def small : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

def okm (m : ℕ) : Bool := small.any (fun p => p < m - p && primeB p && primeB (m - p))

def checkRange (a n : ℕ) : Bool := (List.range' a n).all (fun j => okm (2 * j))

theorem trial_sound (q : ℕ) : ∀ fuel d, trial q fuel d = true → ∀ e, d ≤ e → e * e ≤ q →
    e % 2 = 1 → d % 2 = 1 → ¬ e ∣ q := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [trial] at h
  | succ fuel ih =>
    intro d h e hde hee he hd hdiv
    simp only [trial] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with h3 | h3
      · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 2) h e (by omega) hee he (by omega) hdiv

theorem primeB_sound (q : ℕ) (h : primeB q = true) : q.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h3, hodd⟩, ht⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, ?_⟩
  intro m hm2 hms hdiv
  have hmm : m * m ≤ q := Nat.le_sqrt.mp hms
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have : 2 ∣ q := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdiv
    omega
  · exact trial_sound q 60 3 ht m (by omega) hmm h1 rfl hdiv

theorem small_gt (p : ℕ) (hp : p ∈ small) : 3 < p := by
  simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hp
  omega

theorem block (a n : ℕ) (h : checkRange a n = true) :
    ∀ j, a ≤ j → j < a + n → okm (2 * j) = true := by
  intro j h1 h2
  unfold checkRange at h
  rw [List.all_eq_true] at h
  exact h j (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem c1 : checkRange 8 1000 = true := by decide +kernel
theorem c2 : checkRange 1008 1000 = true := by decide +kernel
theorem c3 : checkRange 2008 1000 = true := by decide +kernel
theorem c4 : checkRange 3008 1000 = true := by decide +kernel
theorem c5 : checkRange 4008 993 = true := by decide +kernel

theorem step : OMA.R_oeis_a124868_R1.H1 := by
  intro m hm h16 h10
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := by obtain ⟨r, hr⟩ := hm; exact ⟨r, by omega⟩
  have hok : okm (2 * j) = true := by
    rcases (show j < 1008 ∨ (1008 ≤ j ∧ j < 2008) ∨ (2008 ≤ j ∧ j < 3008) ∨
        (3008 ≤ j ∧ j < 4008) ∨ 4008 ≤ j by omega) with h | h | h | h | h
    · exact block 8 1000 c1 j (by omega) (by omega)
    · exact block 1008 1000 c2 j h.1 (by omega)
    · exact block 2008 1000 c3 j h.1 (by omega)
    · exact block 3008 1000 c4 j h.1 (by omega)
    · exact block 4008 993 c5 j h (by omega)
  unfold okm at hok
  rw [List.any_eq_true] at hok
  obtain ⟨p, hp, hcond⟩ := hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨hlt, hpp⟩, hqp⟩ := hcond
  exact ⟨p, 2 * j - p, primeB_sound p hpp, primeB_sound _ hqp, small_gt p hp, hlt, by omega⟩

end OMA.HelpersA124868

theorem OMA.solution : OMA.R_oeis_a124868_R1.H1 :=
  OMA.HelpersA124868.step
