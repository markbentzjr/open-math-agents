import OMAStatements.S_arxiv_2309_07280
import Mathlib

-- Proof of Theorem 2.3 of Louwsma and Martino, Rational numbers with odd greedy expansion of
-- fixed length (arXiv:2309.07280), following the source's argument: with r = n x1 - d, the first
-- greedy denominator is x1 exactly when 0 < r < 2n, the remainder is the odd unit fraction 1/x2
-- exactly when r divides n x1^2, and for r coprime to n this means radHalf r divides x1.

namespace OMA.Proof_arxiv_2309_07280

open OMA.S_arxiv_2309_07280

theorem radHalf_pos (r : ℕ) : 0 < radHalf r := by
  unfold radHalf
  exact Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)

theorem radHalf_factorization (r p : ℕ) :
    (radHalf r).factorization p = (r.factorization p + 1) / 2 := by
  unfold radHalf
  rw [Nat.factorization_prod
    (fun q hq => (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _).ne')]
  rw [Finset.sum_apply']
  by_cases hp : p ∈ r.primeFactors
  · rw [Finset.sum_eq_single p]
    · rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow]
      simp
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
      simp [Finsupp.single_apply, hqp]
    · intro h
      exact absurd hp h
  · have h0 : r.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      rw [Nat.mem_primeFactors] at hp
      tauto
    rw [h0]
    refine Finset.sum_eq_zero (fun q hq => ?_)
    have hqp : q ≠ p := fun h => hp (h ▸ hq)
    rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
    simp [Finsupp.single_apply, hqp]

theorem dvd_sq_iff (r x : ℕ) (hr : r ≠ 0) : r ∣ x ^ 2 ↔ radHalf r ∣ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  rw [← Nat.factorization_le_iff_dvd hr (by positivity),
    ← Nat.factorization_le_iff_dvd (radHalf_pos r).ne' hx.ne']
  simp only [Finsupp.le_def, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    radHalf_factorization]
  constructor
  · intro h p
    have := h p
    omega
  · intro h p
    have := h p
    omega

theorem radHalf_odd (r : ℕ) (hr : Odd r) : Odd (radHalf r) := by
  unfold radHalf
  apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
  intro p hp
  apply Odd.pow
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  rcases hp'.eq_two_or_odd' with h2 | ho
  · subst h2
    exact absurd (even_iff_two_dvd.mpr hpd) (Nat.not_even_iff_odd.mpr hr)
  · exact ho

theorem le_iff (n d x : ℕ) (hd : 0 < d) (hx : 0 < x) :
    (1 : ℚ) / x ≤ (n : ℚ) / d ↔ d ≤ n * x := by
  rw [div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hd), one_mul]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

theorem eq_iff (n d x y : ℕ) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    (n : ℚ) / d - 1 / (x : ℚ) = 1 / (y : ℚ) ↔ ((n : ℚ) * x - d) * y = d * x := by
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [div_sub_div _ _ hd0 hx0, div_eq_div_iff (mul_ne_zero hd0 hx0) hy0]
  constructor
  · intro h
    linarith
  · intro h
    linarith

theorem odd_of_coprime_even (n d : ℕ) (hev : Even n) (hcop : Nat.Coprime n d) : Odd d := by
  rcases Nat.even_or_odd d with h | h
  · have h1 : 2 ∣ n := even_iff_two_dvd.mp hev
    have h2 : 2 ∣ d := even_iff_two_dvd.mp h
    have h3 := Nat.dvd_gcd h1 h2
    rw [hcop] at h3
    omega
  · exact h

theorem forward (n : ℕ) (hev : Even n) (d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime n d)
    (hl : OddGreedyLengthTwo ((n : ℚ) / d)) :
    ∃ r t : ℕ, Odd r ∧ r < 2 * n ∧ Nat.Coprime r n ∧
      (d : ℤ) = (n : ℤ) * radHalf r * (1 + 2 * t) - r := by
  obtain ⟨x1, x2, ⟨hx1odd, hle, hmin⟩, hx2odd, heq⟩ := hl
  have hx1 : 0 < x1 := hx1odd.pos
  have hx2 : 0 < x2 := hx2odd.pos
  have hdodd := odd_of_coprime_even n d hev hcop
  have hdle : d ≤ n * x1 := (le_iff n d x1 hd hx1).mp hle
  have hEq := (eq_iff n d x1 x2 hd hx1 hx2).mp heq
  set r := n * x1 - d with hrdef
  have hsum : r + d = n * x1 := by omega
  have hsumz : (r : ℤ) + d = n * x1 := by exact_mod_cast hsum
  have hEz : (r : ℤ) * x2 = d * x1 := by
    have h1 : (r : ℚ) = (n : ℚ) * x1 - d := by
      have : (r : ℚ) + d = (n : ℚ) * x1 := by exact_mod_cast hsum
      linarith
    have h2 : (r : ℚ) * x2 = d * x1 := by
      rw [h1]
      exact hEq
    exact_mod_cast h2
  have hE : r * x2 = d * x1 := by exact_mod_cast hEz
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, zero_mul] at hE
      have : 0 < d * x1 := Nat.mul_pos hd hx1
      omega
    · exact h
  have hrodd : Odd r := by
    have he : Even (r + d) := by rw [hsum]; exact hev.mul_right x1
    rcases Nat.even_or_odd r with h | h
    · exact absurd (by simpa [Nat.even_add, h] using he) (Nat.not_even_iff_odd.mpr hdodd)
    · exact h
  have hrlt : r < 2 * n := by
    obtain ⟨m, hm⟩ := hx1odd
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have : x1 = 1 := by omega
      subst this
      omega
    · have hyodd : Odd (2 * (m - 1) + 1) := ⟨m - 1, rfl⟩
      have hnot : ¬ ((1 : ℚ) / ((2 * (m - 1) + 1 : ℕ) : ℚ) ≤ (n : ℚ) / d) := by
        intro h
        have := hmin _ hyodd h
        omega
      rw [le_iff n d _ hd (by omega)] at hnot
      have hx1y : x1 = (2 * (m - 1) + 1) + 2 := by omega
      have hmul : n * x1 = n * (2 * (m - 1) + 1) + 2 * n := by rw [hx1y]; ring
      omega
  have hrcop : Nat.Coprime r n := by
    have h1 := Nat.gcd_dvd_left r n
    have h2 := Nat.gcd_dvd_right r n
    have h3 : Nat.gcd r n ∣ r + d := by rw [hsum]; exact Dvd.dvd.mul_right h2 x1
    have hg : Nat.gcd r n ∣ d := (Nat.dvd_add_right h1).mp h3
    have h4 := Nat.dvd_gcd h2 hg
    rw [hcop] at h4
    exact Nat.dvd_one.mp h4
  have hdvdz : (r : ℤ) ∣ (n : ℤ) * x1 ^ 2 :=
    ⟨x2 + x1, by linear_combination (-(x1 : ℤ)) * hsumz - hEz⟩
  have hdvd : r ∣ n * x1 ^ 2 := by exact_mod_cast hdvdz
  have hsq : r ∣ x1 ^ 2 := by
    first
    | exact hrcop.dvd_of_dvd_mul_left hdvd
    | exact hrcop.dvd_of_dvd_mul_right hdvd
    | exact hrcop.dvd_of_dvd_mul_left (by rwa [mul_comm] at hdvd)
    | exact hrcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at hdvd)
  have hR : radHalf r ∣ x1 := (dvd_sq_iff r x1 hrpos.ne').mp hsq
  obtain ⟨m, hm⟩ := hR
  have hmodd : Odd m := by
    rw [hm] at hx1odd
    exact Nat.Odd.of_mul_right hx1odd
  obtain ⟨t, ht⟩ := hmodd
  refine ⟨r, t, hrodd, hrlt, hrcop, ?_⟩
  have hx1z : (x1 : ℤ) = radHalf r * (1 + 2 * t) := by
    rw [hm, ht]
    push_cast
    ring
  rw [hx1z] at hsumz
  linarith

theorem backward (n : ℕ) (hev : Even n) (d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime n d)
    (h : ∃ r t : ℕ, Odd r ∧ r < 2 * n ∧ Nat.Coprime r n ∧
      (d : ℤ) = (n : ℤ) * radHalf r * (1 + 2 * t) - r) :
    OddGreedyLengthTwo ((n : ℚ) / d) := by
  obtain ⟨r, t, hrodd, hrlt, hrcop, hdeq⟩ := h
  have hdodd := odd_of_coprime_even n d hev hcop
  have hrpos : 0 < r := hrodd.pos
  set x1 := radHalf r * (1 + 2 * t) with hx1def
  have hx1odd : Odd x1 := (radHalf_odd r hrodd).mul ⟨t, by ring⟩
  have hx1 : 0 < x1 := hx1odd.pos
  have hsumz : (r : ℤ) + d = n * x1 := by
    rw [hdeq, hx1def]
    push_cast
    ring
  have hsum : r + d = n * x1 := by exact_mod_cast hsumz
  have hsq : r ∣ x1 ^ 2 := (dvd_sq_iff r x1 hrpos.ne').mpr (dvd_mul_right _ _)
  obtain ⟨s, hs⟩ := hsq
  have hsz : (x1 : ℤ) ^ 2 = r * s := by exact_mod_cast hs
  have hEz : (r : ℤ) * (n * s - x1) = d * x1 := by
    linear_combination (-(n : ℤ)) * hsz + (-(x1 : ℤ)) * hsumz
  have hpos : (0 : ℤ) < n * s - x1 := by
    have h1 : (0 : ℤ) < d * x1 := by positivity
    have h2 : (0 : ℤ) < r := by exact_mod_cast hrpos
    by_contra hc
    push_neg at hc
    have : (r : ℤ) * (n * s - x1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.le hc
    linarith
  have hle' : x1 ≤ n * s := by
    have : (x1 : ℤ) < n * s := by linarith
    exact_mod_cast this.le
  set x2 := n * s - x1 with hx2def
  have hx2z : (x2 : ℤ) = n * s - x1 := by
    rw [hx2def, Nat.cast_sub hle']
    push_cast
    ring
  have hE : r * x2 = d * x1 := by
    have : (r : ℤ) * x2 = d * x1 := by rw [hx2z]; exact hEz
    exact_mod_cast this
  have hx2odd : Odd x2 := by
    have : Odd (r * x2) := by rw [hE]; exact hdodd.mul hx1odd
    exact Nat.Odd.of_mul_right this
  have hx2 : 0 < x2 := hx2odd.pos
  refine ⟨x1, x2, ⟨hx1odd, ?_, ?_⟩, hx2odd, ?_⟩
  · rw [le_iff n d x1 hd hx1]
    omega
  · intro y hyodd hy
    rw [le_iff n d y hd hyodd.pos] at hy
    by_contra hlt
    push_neg at hlt
    obtain ⟨a, ha⟩ := hyodd
    obtain ⟨b, hb⟩ := hx1odd
    have hy2 : y + 2 ≤ x1 := by omega
    have hmul : n * (y + 2) ≤ n * x1 := Nat.mul_le_mul_left n hy2
    have hexp : n * (y + 2) = n * y + 2 * n := by ring
    omega
  · rw [eq_iff n d x1 x2 hd hx1 hx2]
    have h1 : (r : ℚ) * x2 = d * x1 := by exact_mod_cast hE
    have h2 : (r : ℚ) + d = n * x1 := by exact_mod_cast hsum
    have h3 : (r : ℚ) = (n : ℚ) * x1 - d := by linarith
    rw [← h3]
    exact h1

end OMA.Proof_arxiv_2309_07280

open OMA.Proof_arxiv_2309_07280 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07280.main := by
  intro n _ hev d hd hcop
  exact ⟨forward n hev d hd hcop, backward n hev d hd hcop⟩
