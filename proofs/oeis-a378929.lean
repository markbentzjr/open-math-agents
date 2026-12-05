import OMAStatements.S_oeis_a378929
import Mathlib

/-!
# OEIS A378929: every orbit of n -> n*d(n)/gcd(n, d(n))^2 is eventually periodic

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Invariant: for even K >= 2, if x divides K! then d(x) divides K! and f(x) divides K!. Let E_q be the
exponent of the prime q in K!, E_q = sum_a floor(K/q^a) < K/(q-1). (1) Threshold bound: for t >= 2,
the number C_t of primes q <= K with E_q + 1 >= t is at most floor(K/t) (for t = 2 there are at most
K/2 primes up to K; for larger t compare the largest of r+1 qualifying primes, at least 2r+1, with
the bound E_q < K/(q-1), treating K = 6, 8 with t = 3 separately). (2) If x | K! with exponents e_q
<= E_q, then d(x) = prod (e_q + 1) and for every prime p, v_p(d(x)) = sum_q v_p(e_q+1) <= sum_a
C_(p^a) <= sum_a floor(K/p^a) = E_p; hence d(x) | K!. (3) With g = gcd(x, d(x)), v_p(f(x)) = |v_p(x)
- v_p(d(x))| <= E_p, so f(x) | K!. (4) Take K = 2n: all iterates of n are divisors of K!, a finite
set, so two iterates coincide and the orbit is periodic from the first of them.
-/

open OMA.S_oeis_a378929

namespace OMA.A378929Proof

-- Send 2 to 0 and every odd prime q to q / 2.
lemma prime_card_le (S : Finset ℕ) (r : ℕ)
    (hp : ∀ q ∈ S, Nat.Prime q) (hb : ∀ q ∈ S, q ≤ 2 * r) :
    S.card ≤ r := by
  classical
  let g : ℕ → ℕ := fun q => if q = 2 then 0 else q / 2
  have hm : ∀ q ∈ S, g q ∈ Finset.range r := by
    intro q hq
    have hq2 := (hp q hq).two_le
    have hqo := (hp q hq).eq_two_or_odd
    have hqb := hb q hq
    simp only [Finset.mem_range, g]
    split_ifs <;> omega
  have hi : Set.InjOn g S := by
    intro q hq z hz he
    have hq2 := (hp q hq).two_le
    have hz2 := (hp z hz).two_le
    have hqo := (hp q hq).eq_two_or_odd
    have hzo := (hp z hz).eq_two_or_odd
    dsimp [g] at he
    split_ifs at he <;> omega
  simpa using Finset.card_le_card_of_injOn g hm hi

-- Two equal values in a finite orbit give a positive period.
lemma finite_orbit (n : ℕ) (S : Finset ℕ) (hn : n ∈ S)
    (hc : ∀ x ∈ S, f x ∈ S) :
    ∃ s t : ℕ, 0 < t ∧ ∀ k : ℕ, orbit n (s + k + t) = orbit n (s + k) := by
  have hm : ∀ k, orbit n k ∈ S := by
    intro k
    induction k with
    | zero => exact hn
    | succ k ih => exact hc _ ih
  obtain ⟨a, ha, b, hb, hab, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (S.card + 1)) (t := S) (f := orbit n)
      (by simp) (fun k _ => hm k)
  have step : ∀ i j, i < j → orbit n i = orbit n j →
      ∃ s t : ℕ, 0 < t ∧ ∀ k : ℕ, orbit n (s + k + t) = orbit n (s + k) := by
    intro i j hij heq
    refine ⟨i, j - i, Nat.sub_pos_of_lt hij, ?_⟩
    intro k
    induction k with
    | zero => simpa [Nat.add_sub_of_le hij.le] using heq.symm
    | succ k ih =>
      calc
        orbit n (i + (k + 1) + (j - i)) = f (orbit n (i + k + (j - i))) := by
          rw [show i + (k + 1) + (j - i) = (i + k + (j - i)) + 1 by omega]
          rfl
        _ = f (orbit n (i + k)) := congrArg f ih
        _ = orbit n (i + (k + 1)) := by rw [← Nat.add_assoc]; rfl
  rcases lt_or_gt_of_ne hab with h | h
  · exact step a b h he
  · exact step b a h he.symm

lemma factorial_exp_bound {K q : ℕ} (hK : K ≠ 0) (hq : q.Prime) :
    (q - 1) * K.factorial.factorization q < K := by
  let : Fact q.Prime := ⟨hq⟩
  rw [Nat.factorization_def _ hq]
  exact sub_one_mul_padicValNat_factorial_lt_of_ne_zero q hK

lemma factorial_exp_succ_le {K q : ℕ} (hK : K ≠ 0) (hq : q.Prime) :
    K.factorial.factorization q + 1 ≤ K := by
  have hb := factorial_exp_bound hK hq
  have hm := Nat.mul_le_mul_right (K.factorial.factorization q)
    (show 1 ≤ q - 1 by have := hq.two_le; omega)
  exact Nat.succ_le_of_lt (by simpa only [one_mul] using (hm.trans_lt hb))

-- For K at least 10 the exceptional small factorials are unnecessary.
-- This bounds any set of primes whose factorial exponents reach the threshold.
lemma threshold_card_le (K t : ℕ) (hK : 10 ≤ K) (heven : K % 2 = 0)
    (ht : 2 ≤ t) (S : Finset ℕ)
    (hp : ∀ q ∈ S, q.Prime) (hb : ∀ q ∈ S, q ≤ K)
    (he : ∀ q ∈ S, t ≤ K.factorial.factorization q + 1) :
    S.card ≤ K / t := by
  by_cases ht2 : t = 2
  · subst t
    apply prime_card_le S (K / 2) hp
    intro q hq
    have := hb q hq
    omega
  have ht3 : 3 ≤ t := by omega
  have hdiv : K < (K / t + 1) * t := by
    have hm := Nat.mod_lt K (show 0 < t by omega)
    have hd := Nat.mod_add_div K t
    nlinarith
  generalize hr : K / t = r at *
  clear hr
  apply prime_card_le S r hp
  intro q hq
  have hq2 := (hp q hq).two_le
  have heq := he q hq
  have hbound := factorial_exp_bound (show K ≠ 0 by omega) (hp q hq)
  have hthreshold : (q - 1) * (t - 1) < K := by
    have hm := Nat.mul_le_mul_left (q - 1) (show t - 1 ≤ K.factorial.factorization q by omega)
    omega
  by_cases hr0 : r = 0
  · have := factorial_exp_succ_le (show K ≠ 0 by omega) (hp q hq)
    simp only [hr0, zero_add, one_mul] at hdiv
    omega
  by_cases hr1 : r = 1
  · simp only [hr1] at hdiv ⊢
    have hKbound : K ≤ 2 * (t - 1) := by omega
    by_contra hqbig
    have hm := Nat.mul_le_mul_right (t - 1) (show 2 ≤ q - 1 by omega)
    omega
  have hr2 : 2 ≤ r := by omega
  have hprod : (r + 1) * t ≤ 2 * r * (t - 1) := by
    have htSub : t - 1 + 1 = t := by omega
    have hrSub : r - 1 + 1 = r := by omega
    by_cases hr3 : 3 ≤ r
    · have hm := Nat.mul_le_mul_left (r - 1) ht3
      nlinarith
    · have hr : r = 2 := by omega
      have ht4 : 4 ≤ t := by
        by_contra h
        have htEq : t = 3 := by omega
        rw [hr, htEq] at hdiv
        omega
      rw [hr]
      omega
  by_contra hqbig
  have hm := Nat.mul_le_mul_right (t - 1) (show 2 * r ≤ q - 1 by omega)
  omega

-- Divide both factors by their gcd, then use their coprimality.
lemma f_dvd_of_dvd {x M : ℕ} (hM : M ≠ 0) (hx : x ∣ M) (hd : d x ∣ M) :
    f x ∣ M := by
  have hx0 : x ≠ 0 := ne_zero_of_dvd_ne_zero hM hx
  have hg : 0 < Nat.gcd x (d x) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx0)
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hleft : x / Nat.gcd x (d x) ∣ M :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x (d x))).trans hx
  have hright : d x / Nat.gcd x (d x) ∣ M :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x (d x))).trans hd
  simpa only [f, Nat.div_mul_div_comm (Nat.gcd_dvd_left x (d x))
    (Nat.gcd_dvd_right x (d x)), pow_two] using hcop.mul_dvd_of_dvd_of_dvd hleft hright

-- Count prime-power divisibilities in each exponent plus one, interchange
-- the finite sums, and apply the threshold bound and Legendre formula.
lemma d_dvd_factorial {K x : ℕ} (hK : 10 ≤ K) (heven : K % 2 = 0)
    (hx : x ∣ K.factorial) : d x ∣ K.factorial := by
  classical
  have hK0 : K ≠ 0 := by omega
  have hx0 : x ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero K) hx
  have hfac : ∀ q, x.factorization q ≤ K.factorial.factorization q :=
    (Nat.factorization_le_iff_dvd hx0 (Nat.factorial_ne_zero K)).mpr hx
  have heBound : ∀ q ∈ x.primeFactors, x.factorization q + 1 ≤ K := by
    intro q hq
    exact (Nat.add_le_add_right (hfac q) 1).trans
      (factorial_exp_succ_le hK0 (Nat.prime_of_mem_primeFactors hq))
  have hd0 : d x ≠ 0 := by
    rw [d, Nat.card_divisors hx0]
    exact Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero _)
  apply (Nat.factorization_prime_le_iff_dvd hd0 (Nat.factorial_ne_zero K)).mp
  intro p hp
  rw [d, Nat.card_divisors hx0, Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero _)]
  calc
    ∑ q ∈ x.primeFactors, (x.factorization q + 1).factorization p =
        ∑ q ∈ x.primeFactors, ∑ a ∈ Finset.Ico 1 K,
          if p ^ a ∣ x.factorization q + 1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega)
        ((heBound q hq).trans_lt (Nat.lt_pow_self hp.one_lt))]
      simp [Finset.sum_boole]
    _ = ∑ a ∈ Finset.Ico 1 K, ∑ q ∈ x.primeFactors,
          if p ^ a ∣ x.factorization q + 1 then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ a ∈ Finset.Ico 1 K, K / p ^ a := by
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.sum_boole]
      apply threshold_card_le K (p ^ a) hK heven
      · calc
          2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos (Finset.mem_Ico.mp ha).1
      · intro q hq
        exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      · intro q hq
        have hqmem := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1
        exact hqmem.1.dvd_factorial.mp (hqmem.2.1.trans hx)
      · intro q hq
        have hpow := Nat.le_of_dvd (show 0 < x.factorization q + 1 by omega)
          (Finset.mem_filter.mp hq).2
        exact hpow.trans (Nat.add_le_add_right (hfac q) 1)
    _ = K.factorial.factorization p :=
      (Nat.factorization_factorial hp (Nat.log_lt_self p hK0)).symm

end OMA.A378929Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a378929.main := by
  -- The larger even bound avoids K = 6 and K = 8 in the threshold argument.
  intro n hn
  apply OMA.A378929Proof.finite_orbit n (Nat.factorial (2 * n + 10)).divisors
  · exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (by omega) (by omega),
      Nat.factorial_ne_zero _⟩
  · intro x hx
    have hxd := (Nat.mem_divisors.mp hx).1
    exact Nat.mem_divisors.mpr ⟨OMA.A378929Proof.f_dvd_of_dvd
      (Nat.factorial_ne_zero _) hxd
      (OMA.A378929Proof.d_dvd_factorial (by omega) (by omega) hxd),
      Nat.factorial_ne_zero _⟩


