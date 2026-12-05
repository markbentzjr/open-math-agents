import OMAStatements.S_oeis_a121217

namespace GcdTwoProof

open OMA.S_oeis_a121217

def Sset (n : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧ 1 < Nat.gcd x (a (n - 2))}

theorem a_small (n : ℕ) (h : n ≤ 3) : a n = n := by
  rw [a]
  rw [dif_pos h]

theorem a_def (n : ℕ) (h : 4 ≤ n) : a n = sInf (Sset n) := by
  rw [a]
  rw [dif_neg (by omega)]
  rfl

theorem le_sum (N i : ℕ) (hi : i < N) : a i ≤ ∑ t ∈ Finset.range N, a t :=
  Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

theorem gcd_gt_one_of_dvd {q x y : ℕ} (hq : 2 ≤ q) (hx : q ∣ x) (hy : q ∣ y) (hy0 : 0 < y) :
    1 < Nat.gcd x y := by
  have h1 : q ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
  have h2 : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x hy0
  have := Nat.le_of_dvd h2 h1
  omega

theorem basic : ∀ n, 2 ≤ n → 2 ≤ a n ∧ (4 ≤ n → a n ∈ Sset n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 4 with h | h
    · refine ⟨?_, fun h4 => by omega⟩
      rw [a_small n (by omega)]
      exact hn
    · have hprev := (ih (n - 2) (by omega) (by omega)).1
      have hne : (Sset n).Nonempty := by
        refine ⟨a (n - 2) * ((∑ t ∈ Finset.range n, a t) + 1), by positivity, ?_, ?_⟩
        · intro i _ hi
          have h1 := le_sum n i i.isLt
          have h2 : 1 * ((∑ t ∈ Finset.range n, a t) + 1)
              ≤ a (n - 2) * ((∑ t ∈ Finset.range n, a t) + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · exact gcd_gt_one_of_dvd hprev (Dvd.intro _ rfl) (dvd_refl _) (by omega)
      have hmem : a n ∈ Sset n := by
        rw [a_def n h]
        exact Nat.sInf_mem hne
      refine ⟨?_, fun _ => hmem⟩
      have h1 := hmem.1
      have h2 := hmem.2.1 ⟨1, by omega⟩ (by norm_num)
      have h3 : a 1 = 1 := a_small 1 (by norm_num)
      have h4 : a 1 ≠ a n := h2
      omega

theorem a_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [a_small n (by omega)]
    exact hn
  · have := (basic n h).1
    omega

theorem a_ne {i n : ℕ} (hi : 0 < i) (h : i < n) : a i ≠ a n := by
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · rw [a_small n (by omega), a_small i (by omega)]
    omega
  · exact ((basic n (by omega)).2 h4).2.1 ⟨i, h⟩ hi

theorem a_inj (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact a_ne hi h1 h
  · exact a_ne hj h1 h.symm

theorem a_gcd (n : ℕ) (h : 4 ≤ n) : 1 < Nat.gcd (a n) (a (n - 2)) :=
  ((basic n (by omega)).2 h).2.2

theorem a_min (n x : ℕ) (h : 4 ≤ n) (hx : 0 < x) (hnew : ∀ i, 0 < i → i < n → a i ≠ x)
    (hg : 1 < Nat.gcd x (a (n - 2))) : a n ≤ x := by
  rw [a_def n h]
  exact Nat.sInf_le ⟨hx, fun i hi => hnew i hi i.isLt, hg⟩

/-- If a prime divides infinitely many terms, every positive multiple of it occurs. -/
theorem propagate (q : ℕ) (hq : q.Prime) (hinf : ∀ N, ∃ n, N ≤ n ∧ q ∣ a n)
    (v : ℕ) (hv : 0 < v) (hqv : q ∣ v) : ∃ n, 0 < n ∧ a n = v := by
  by_contra hcon
  push Not at hcon
  have hS : {n | 2 ≤ n ∧ q ∣ a n}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨n, hn, hd⟩ := hinf (B + 2)
    have := hB (show n ∈ {n | 2 ≤ n ∧ q ∣ a n} from ⟨by omega, hd⟩)
    omega
  have hinj : Set.InjOn (fun n => a (n + 2)) {n | 2 ≤ n ∧ q ∣ a n} := by
    intro i _ j _ hij
    have := a_inj (i + 2) (j + 2) (by omega) (by omega) hij
    omega
  apply hS.image hinj
  apply (Set.finite_Iio v).subset
  rintro y ⟨n, ⟨hn2, hd⟩, rfl⟩
  have hg : 1 < Nat.gcd v (a (n + 2 - 2)) := by
    have e : n + 2 - 2 = n := by omega
    rw [e]
    exact gcd_gt_one_of_dvd hq.two_le hqv hd (a_pos n (by omega))
  have h1 := a_min (n + 2) v (by omega) hv (fun i hi _ => hcon i hi) hg
  have h2 := hcon (n + 2) (by omega)
  show a (n + 2) < v
  omega

/-- Some prime divides infinitely many terms. -/
theorem exists_inf_prime : ∃ q : ℕ, q.Prime ∧ ∀ N, ∃ n, N ≤ n ∧ q ∣ a n := by
  by_contra hcon
  push Not at hcon
  have hB' : ∀ q : ℕ, ∃ B, q.Prime → ∀ n, B ≤ n → ¬ q ∣ a n := by
    intro q
    by_cases hq : q.Prime
    · obtain ⟨N, hN⟩ := hcon q hq
      exact ⟨N, fun _ n hn => hN n hn⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose B hB using hB'
  obtain ⟨Bmax, hBmax⟩ : ∃ Bmax : ℕ → ℕ, Bmax = fun K => ∑ q ∈ Finset.range (K + 1), B q :=
    ⟨_, rfl⟩
  have hBle : ∀ K q, q ≤ K → B q ≤ Bmax K := by
    intro K q hqK
    rw [hBmax]
    exact Finset.single_le_sum (f := fun q => B q) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  -- even terms are bounded
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ t ∈ Finset.range (B 2), a t := ⟨_, rfl⟩
  have heven : ∀ i, 2 ∣ a i → a i ≤ E := by
    intro i hi
    have hlt : i < B 2 := by
      by_contra hc
      exact hB 2 Nat.prime_two i (by omega) hi
    rw [hE]
    exact le_sum (B 2) i hlt
  -- every prime > 3 dividing a term divides an early term
  have hearly : ∀ p : ℕ, p.Prime → 3 < p → ∀ n, 0 < n → p ∣ a n →
      ∃ n', 0 < n' ∧ n' < Bmax E + 2 ∧ p ∣ a n' := by
    intro p hp hp3 n hn hpn
    classical
    have hex : ∃ n, 0 < n ∧ p ∣ a n := ⟨n, hn, hpn⟩
    have hspec := Nat.find_spec hex
    have hmin : ∀ m, m < Nat.find hex → ¬ (0 < m ∧ p ∣ a m) := fun m hm => Nat.find_min hex hm
    generalize Nat.find hex = n0 at hspec hmin
    obtain ⟨hn0, hpn0⟩ := hspec
    have hn4 : 4 ≤ n0 := by
      by_contra hc
      rw [a_small n0 (by omega)] at hpn0
      have := Nat.le_of_dvd hn0 hpn0
      omega
    have hg := a_gcd n0 hn4
    obtain ⟨q, hqdef⟩ : ∃ q, q = Nat.minFac (Nat.gcd (a n0) (a (n0 - 2))) := ⟨_, rfl⟩
    have hqp : q.Prime := by
      rw [hqdef]
      exact Nat.minFac_prime (by omega)
    have hqg : q ∣ Nat.gcd (a n0) (a (n0 - 2)) := by
      rw [hqdef]
      exact Nat.minFac_dvd _
    have hqx : q ∣ a n0 := dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqy : q ∣ a (n0 - 2) := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hqne : q ≠ p := by
      rintro rfl
      exact hmin (n0 - 2) (by omega) ⟨by omega, hqy⟩
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hqp).2 (Ne.symm hqne)
    have hpq : p * q ∣ a n0 := hcop.mul_dvd_of_dvd_of_dvd hpn0 hqx
    have hx0 := a_pos n0 hn0
    have hle := Nat.le_of_dvd hx0 hpq
    have h2q : 2 * q < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hqp.pos
    have hused : ∃ i, 0 < i ∧ i < n0 ∧ a i = 2 * q := by
      by_contra hc
      push Not at hc
      have hg2 : 1 < Nat.gcd (2 * q) (a (n0 - 2)) :=
        gcd_gt_one_of_dvd hqp.two_le (Dvd.intro_left 2 rfl) hqy (a_pos _ (by omega))
      have := a_min n0 (2 * q) hn4 (by have := hqp.pos; omega) hc hg2
      omega
    obtain ⟨i, _, _, hai⟩ := hused
    have hqE : q ≤ E := by
      have := heven i (by rw [hai]; exact Dvd.intro q rfl)
      omega
    have hBq := hBle E q hqE
    refine ⟨n0, hn0, ?_, hpn0⟩
    by_contra hc
    exact hB q hqp (n0 - 2) (by omega) hqy
  -- all prime divisors of terms are bounded
  obtain ⟨Pst, hPst⟩ : ∃ Pst, Pst = ∏ i ∈ Finset.Ico 1 (Bmax E + 2), a i := ⟨_, rfl⟩
  have hPpos : 0 < Pst := by
    rw [hPst]
    apply Finset.prod_pos
    intro i hi
    exact a_pos i (by have := Finset.mem_Ico.1 hi; omega)
  have hbound : ∀ p : ℕ, p.Prime → ∀ n, 0 < n → p ∣ a n → p ≤ Pst + 3 := by
    intro p hp n hn hpn
    rcases Nat.lt_or_ge 3 p with h3 | h3
    · obtain ⟨n', hn'0, hn'lt, hpn'⟩ := hearly p hp h3 n hn hpn
      have hdvd : p ∣ Pst := by
        rw [hPst]
        exact dvd_trans hpn' (Finset.dvd_prod_of_mem (fun i => a i)
          (Finset.mem_Ico.2 ⟨hn'0, hn'lt⟩))
      have := Nat.le_of_dvd hPpos hdvd
      omega
    · omega
  -- contradiction at a late index
  obtain ⟨N, hN⟩ : ∃ N, N = Bmax (Pst + 3) + 2 := ⟨_, rfl⟩
  have h2 := (basic N (by omega)).1
  have hqp : (Nat.minFac (a N)).Prime := Nat.minFac_prime (by omega)
  have hqd : Nat.minFac (a N) ∣ a N := Nat.minFac_dvd _
  have hqb := hbound _ hqp N (by omega) hqd
  have hBq := hBle (Pst + 3) _ hqb
  exact hB _ hqp N (by omega) hqd

theorem surj (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ a n = m := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ m from hm) with h1 | h1
  · exact ⟨1, by norm_num, by rw [a_small 1 (by norm_num)]; exact h1⟩
  · obtain ⟨q, hq, hinf⟩ := exists_inf_prime
    have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hpm : Nat.minFac m ∣ m := Nat.minFac_dvd m
    apply propagate (Nat.minFac m) hp ?_ m hm hpm
    intro N
    obtain ⟨n, hn0, hn⟩ := propagate q hq hinf
      (q * (Nat.minFac m * ((∑ t ∈ Finset.range N, a t) + 1)))
      (Nat.mul_pos hq.pos (Nat.mul_pos hp.pos (by omega))) (Dvd.intro _ rfl)
    refine ⟨n, ?_, ?_⟩
    · by_contra hc
      have h3 := le_sum N n (by omega)
      have h4 : 1 * (1 * ((∑ t ∈ Finset.range N, a t) + 1))
          ≤ q * (Nat.minFac m * ((∑ t ∈ Finset.range N, a t) + 1)) :=
        Nat.mul_le_mul hq.pos (Nat.mul_le_mul_right _ hp.pos)
      omega
    · rw [hn]
      exact Dvd.dvd.mul_left (Dvd.intro _ rfl) q

end GcdTwoProof

theorem OMA.solution : type_of% @OMA.S_oeis_a121217.main :=
  ⟨GcdTwoProof.surj, GcdTwoProof.a_inj⟩
