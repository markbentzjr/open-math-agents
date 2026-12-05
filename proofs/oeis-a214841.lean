import OMAStatements.S_oeis_a214841

-- Problem: Practical numbers in the representation n = p + q/2 (OEIS A214841)
-- Upstream: formal-conjectures statements/oeis-a214841.lean:0 (declaration OMA.S_oeis_a214841.main)
-- Credit: Daniel Whorlow (@draonbioetl)

namespace OMA.P_oeis_a214841

open Finset
open OMA.S_oeis_a214841 (practical)

private def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

private def covers (m B : ℕ) : Prop :=
  ∀ x ≤ B, ∃ s : Finset ℕ, s ⊆ m.divisors ∧ x = ∑ i ∈ s, i

private def partLt (n p : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.filter (· < p), q ^ n.factorization q

private def stewart (n : ℕ) : Prop :=
  0 < n ∧ ∀ p, p.Prime → p ∣ n → p ≤ sigma (partLt n p) + 1

private lemma le_sigma {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
  unfold sigma
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)

private lemma sigma_mono_of_dvd {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : sigma a ≤ sigma b := by
  unfold sigma
  apply Finset.sum_le_sum_of_subset
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans h, hb.ne'⟩

private lemma gcd_mul_gcd_eq_of_dvd_mul {d a b : ℕ} (h : Nat.Coprime a b) (hd : d ∣ a * b) :
    Nat.gcd d a * Nat.gcd d b = d := by
  have h1 : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
  have h2 : Nat.gcd d b ∣ d := Nat.gcd_dvd_left d b
  have hcop : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
    (h.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
  have hdvd1 : Nat.gcd d a * Nat.gcd d b ∣ d := hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hdvd2 : d ∣ Nat.gcd d a * Nat.gcd d b := by
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_right d d) (dvd_mul_left d a))
      (Nat.dvd_gcd (dvd_mul_right d b) hd)
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b := by
  by_cases ha : a = 0
  · subst ha; simp [sigma]
  by_cases hb : b = 0
  · subst hb; simp [sigma]
  unfold sigma
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
    exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, mul_ne_zero ha hb⟩
  · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    have h₁' := Finset.mem_product.mp h₁
    have h₂' := Finset.mem_product.mp h₂
    have hx₁ : x₁ ∣ a := (Nat.mem_divisors.mp h₁'.1).1
    have hy₁ : y₁ ∣ b := (Nat.mem_divisors.mp h₁'.2).1
    have hx₂ : x₂ ∣ a := (Nat.mem_divisors.mp h₂'.1).1
    have hy₂ : y₂ ∣ b := (Nat.mem_divisors.mp h₂'.2).1
    have hcop12 : Nat.Coprime x₁ y₂ := (h.coprime_dvd_left hx₁).coprime_dvd_right hy₂
    have hcop21 : Nat.Coprime x₂ y₁ := (h.coprime_dvd_left hx₂).coprime_dvd_right hy₁
    have hx12 : x₁ ∣ x₂ := hcop12.dvd_of_dvd_mul_right ⟨y₁, by linarith⟩
    have hx21 : x₂ ∣ x₁ := hcop21.dvd_of_dvd_mul_right ⟨y₂, by linarith⟩
    have hx : x₁ = x₂ := Nat.dvd_antisymm hx12 hx21
    have hxpos : 0 < x₁ := Nat.pos_of_dvd_of_pos hx₁ (Nat.pos_of_ne_zero ha)
    have hy : y₁ = y₂ := mul_left_cancel₀ hxpos.ne' (by simpa [hx] using heq)
    exact Prod.ext hx hy
  · intro d hd
    have hd1 : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩
    · exact gcd_mul_gcd_eq_of_dvd_mul h hd1
  · intro _ _; rfl

private lemma sigma_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = p + 1 := by
  have h := sigma_prime_pow hp 1
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

private lemma sigma_two_pow (k : ℕ) : sigma (2 ^ k) + 1 = 2 ^ (k + 1) := by
  rw [sigma_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    omega

private lemma two_mul_sigma_three_pow (j : ℕ) : 2 * sigma (3 ^ j) + 1 = 3 ^ (j + 1) := by
  rw [sigma_prime_pow Nat.prime_three]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add]
    have : 3 ^ (j + 1 + 1) = 3 * 3 ^ (j + 1) := by ring
    omega

private lemma geom_sum_mul_pred (p k : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ Finset.range (k + 1), p ^ i) + 1 = p ^ (k + 1) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (p - 1) * p ^ (k + 1) + 1 * p ^ (k + 1) = (p - 1 + 1) * p ^ (k + 1) := by ring
    rw [one_mul, Nat.sub_add_cancel hp] at h1
    have h2 : p ^ (k + 1 + 1) = p * p ^ (k + 1) := by ring
    omega

private lemma covers_one : covers 1 1 := by
  intro x hx
  interval_cases x
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma covers_mul_prime_pow {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hnd : ¬ p ∣ m)
    (hcov : covers m (sigma m)) (hle : p ≤ sigma m + 1) (e : ℕ) :
    covers (m * p ^ e) (sigma (m * p ^ e)) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hcop_e : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
    have hcop_e1 : Nat.Coprime m (p ^ (e + 1)) :=
      (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (e + 1)
    have hsig_e : sigma (m * p ^ e) = sigma m * sigma (p ^ e) := sigma_mul_of_coprime hcop_e
    have hsig_e1 : sigma (m * p ^ (e + 1)) = sigma (m * p ^ e) + p ^ (e + 1) * sigma m := by
      rw [sigma_mul_of_coprime hcop_e1, hsig_e, sigma_prime_pow hp (e + 1), sigma_prime_pow hp e,
        Finset.sum_range_succ, mul_add, mul_comm (sigma m) (p ^ (e + 1))]
    have hpe1_le : p ^ (e + 1) ≤ sigma (m * p ^ e) + 1 := by
      rw [hsig_e, sigma_prime_pow hp e]
      have h1 : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) ≤
          sigma m * (∑ i ∈ Finset.range (e + 1), p ^ i) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 := geom_sum_mul_pred p e hp.one_lt.le
      omega
    intro x hx
    rw [hsig_e1] at hx
    let q := min (sigma m) (x / p ^ (e + 1))
    let r := x - q * p ^ (e + 1)
    have hpe_pos : 0 < p ^ (e + 1) := pow_pos hp.pos _
    have hq_le : q ≤ sigma m := min_le_left _ _
    have hqp_le : q * p ^ (e + 1) ≤ x := by
      calc q * p ^ (e + 1) ≤ (x / p ^ (e + 1)) * p ^ (e + 1) :=
            Nat.mul_le_mul_right _ (min_le_right _ _)
        _ ≤ x := Nat.div_mul_le_self x _
    have hr_le : r ≤ sigma (m * p ^ e) := by
      by_cases hdiv : x / p ^ (e + 1) ≤ sigma m
      · have hqeq : q = x / p ^ (e + 1) := min_eq_right hdiv
        have hdm := Nat.div_add_mod x (p ^ (e + 1))
        have hqm : q * p ^ (e + 1) = p ^ (e + 1) * (x / p ^ (e + 1)) := by rw [hqeq, mul_comm]
        have hreq : r = x % p ^ (e + 1) := by
          change x - q * p ^ (e + 1) = x % p ^ (e + 1)
          omega
        rw [hreq]
        have hlt := Nat.mod_lt x hpe_pos
        omega
      · have hqeq : q = sigma m := min_eq_left (by omega)
        have hqm : q * p ^ (e + 1) = p ^ (e + 1) * sigma m := by rw [hqeq, mul_comm]
        change x - q * p ^ (e + 1) ≤ sigma (m * p ^ e)
        omega
    obtain ⟨sq, hsq_sub, hsq_sum⟩ := hcov q hq_le
    obtain ⟨sr, hsr_sub, hsr_sum⟩ := ih r hr_le
    let sq' := sq.image (fun d => d * p ^ (e + 1))
    have hdisj : Disjoint sq' sr := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [sq', Finset.mem_image] at ha1
      obtain ⟨d, _, rfl⟩ := ha1
      have hdvd : d * p ^ (e + 1) ∣ m * p ^ e := (Nat.mem_divisors.mp (hsr_sub ha2)).1
      have hpe1_dvd : p ^ (e + 1) ∣ m * p ^ e := dvd_trans (dvd_mul_left _ _) hdvd
      have : p ^ (e + 1) ∣ p ^ e := hcop_e1.symm.dvd_of_dvd_mul_left hpe1_dvd
      have hle' := Nat.le_of_dvd (pow_pos hp.pos e) this
      have hlt' : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
      omega
    refine ⟨sq' ∪ sr, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp only [sq', Finset.mem_image] at ha
        obtain ⟨d, hd, rfl⟩ := ha
        have hd' := (Nat.mem_divisors.mp (hsq_sub hd)).1
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right hd' _, mul_ne_zero hm.ne' hpe_pos.ne'⟩
      · have hd' := (Nat.mem_divisors.mp (hsr_sub ha)).1
        have hpow : p ^ e ∣ p ^ (e + 1) := pow_dvd_pow p (Nat.le_succ e)
        exact Nat.mem_divisors.mpr
          ⟨dvd_trans hd' (mul_dvd_mul_left m hpow), mul_ne_zero hm.ne' hpe_pos.ne'⟩
    · rw [Finset.sum_union hdisj]
      have hsum_sq' : ∑ i ∈ sq', i = q * p ^ (e + 1) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_mul, ← hsq_sum]
        · intro a _ b _ hab
          exact mul_right_cancel₀ hpe_pos.ne' hab
      rw [hsum_sq', ← hsr_sum]
      change x = q * p ^ (e + 1) + (x - q * p ^ (e + 1))
      omega

private lemma prod_primeFactors_eq_self {n : ℕ} (hn : 0 < n) :
    ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
  have h := Nat.prod_factorization_pow_eq_self hn.ne'
  rwa [Finsupp.prod, Nat.support_factorization] at h

private lemma partLt_dvd (n p : ℕ) (hn : 0 < n) : partLt n p ∣ n := by
  unfold partLt
  conv_rhs => rw [← prod_primeFactors_eq_self hn]
  exact Finset.prod_dvd_prod_of_subset (n.primeFactors.filter (· < p)) n.primeFactors
    (fun q => q ^ n.factorization q) (Finset.filter_subset _ _)

private lemma finset_prod_pos_nat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 0 < f x) : 0 < ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_pos (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma prime_dvd_finset_prod {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  induction s using Finset.induction_on with
  | empty =>
    simp at hdvd
    exact absurd hdvd hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

private lemma partLt_pos (n p : ℕ) : 0 < partLt n p := by
  unfold partLt
  apply finset_prod_pos_nat
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact pow_pos hqp.pos _

private lemma partLt_dvd_mul (m a p : ℕ) (hm : 0 < m) (ha : 0 < a) :
    partLt m p ∣ partLt (m * a) p := by
  unfold partLt
  have hsub : m.primeFactors.filter (· < p) ⊆ (m * a).primeFactors.filter (· < p) := by
    intro q hq
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq ⊢
    exact ⟨⟨hq.1.1, dvd_mul_of_dvd_left hq.1.2.1 a, mul_ne_zero hm.ne' ha.ne'⟩, hq.2⟩
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  apply Finset.prod_dvd_prod_of_dvd
  intro q _
  apply pow_dvd_pow
  rw [Nat.factorization_mul hm.ne' ha.ne']
  exact Nat.le_add_right _ _

private lemma partLt_eq_self_of_all_lt {n p : ℕ} (hn : 0 < n) (hall : ∀ q ∈ n.primeFactors, q < p) :
    partLt n p = n := by
  unfold partLt
  rw [Finset.filter_true_of_mem hall]
  exact prod_primeFactors_eq_self hn

private lemma stewart_covers : ∀ k n : ℕ, n.primeFactors.card = k → stewart n → covers n (sigma n) := by
  intro k
  induction k with
  | zero =>
    intro n hcard ⟨hn, _⟩
    have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hn1 : n = 1 := by
      have hprod := prod_primeFactors_eq_self hn
      rw [hemp, Finset.prod_empty] at hprod
      exact hprod.symm
    subst hn1
    simpa [sigma] using covers_one
  | succ k ih =>
    intro n hcard ⟨hn, hst⟩
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    let p := n.primeFactors.max' hne
    have hp_mem : p ∈ n.primeFactors := Finset.max'_mem _ hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    let m := partLt n p
    have hm_pos : 0 < m := partLt_pos n p
    have hfilt : n.primeFactors.filter (· < p) = n.primeFactors.erase p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro ⟨hq, hlt⟩
        exact ⟨hlt.ne, hq⟩
      · intro ⟨hne', hq⟩
        exact ⟨hq, lt_of_le_of_ne (Finset.le_max' _ q hq) hne'⟩
    have hn_eq : n = m * p ^ n.factorization p := by
      have hprod := prod_primeFactors_eq_self hn
      rw [← Finset.mul_prod_erase _ _ hp_mem, mul_comm] at hprod
      dsimp only [m, partLt]
      rw [hfilt]
      exact hprod.symm
    have hnd : ¬ p ∣ m := by
      intro hdvd
      dsimp only [m, partLt] at hdvd
      obtain ⟨q, hq, hq_dvd⟩ := prime_dvd_finset_prod hp _ _ hdvd
      have hq_filt := Finset.mem_filter.mp hq
      have hqp := Nat.prime_of_mem_primeFactors hq_filt.1
      have hpq : p ∣ q := hp.dvd_of_dvd_pow hq_dvd
      have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
      omega
    have hm_pf : m.primeFactors = n.primeFactors.erase p := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_erase]
      constructor
      · intro ⟨hq, hqm, _⟩
        have hqn : q ∣ n := dvd_trans hqm (partLt_dvd n p hn)
        have hqne : q ≠ p := by
          rintro rfl
          exact hnd hqm
        exact ⟨hqne, hq, hqn, hn.ne'⟩
      · intro ⟨hqne, hq, hqn, _⟩
        have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
        have hq_in : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqne, hqmem⟩
        have hfac : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
        have hqm : q ∣ m := by
          dsimp only [m, partLt]
          rw [hfilt]
          exact dvd_trans (dvd_pow_self q hfac.ne') (Finset.dvd_prod_of_mem _ hq_in)
        exact ⟨hq, hqm, hm_pos.ne'⟩
    have hm_card : m.primeFactors.card = k := by
      rw [hm_pf, Finset.card_erase_of_mem hp_mem, hcard]
      simp
    have hm_fac : ∀ q ∈ m.primeFactors, m.factorization q = n.factorization q := by
      intro q hq
      have hq' := Finset.mem_erase.mp (hm_pf ▸ hq)
      have hqn : n.factorization q = (m * p ^ n.factorization p).factorization q :=
        congrArg (fun t => t.factorization q) hn_eq
      rw [Nat.factorization_mul hm_pos.ne' (pow_pos hp.pos _).ne'] at hqn
      have hqp0 : (p ^ n.factorization p).factorization q = 0 := by
        rw [Nat.Prime.factorization_pow hp]
        simp [hq'.1.symm]
      simp only [Finsupp.coe_add, Pi.add_apply, hqp0, add_zero] at hqn
      exact hqn.symm
    have hm_stewart : stewart m := by
      refine ⟨hm_pos, fun q hq hqm => ?_⟩
      have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, hm_pos.ne'⟩
      have hq_er := Finset.mem_erase.mp (hm_pf ▸ hqmem)
      have hq_lt : q < p := lt_of_le_of_ne (Finset.le_max' _ q hq_er.2) hq_er.1
      have hpart_eq : partLt m q = partLt n q := by
        unfold partLt
        have hset : m.primeFactors.filter (· < q) = n.primeFactors.filter (· < q) := by
          rw [hm_pf]
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · intro ⟨⟨_, hr⟩, hlt⟩; exact ⟨hr, hlt⟩
          · intro ⟨hr, hlt⟩; exact ⟨⟨by omega, hr⟩, hlt⟩
        rw [hset]
        apply Finset.prod_congr rfl
        intro r hr
        have hr_m : r ∈ m.primeFactors := (Finset.mem_filter.mp (hset ▸ hr)).1
        rw [hm_fac r hr_m]
      rw [hpart_eq]
      exact hst q hq (dvd_trans hqm (partLt_dvd n p hn))
    have hm_cov : covers m (sigma m) := ih m hm_card hm_stewart
    have hple : p ≤ sigma m + 1 := hst p hp hp_dvd
    rw [hn_eq]
    exact covers_mul_prime_pow hm_pos hp hnd hm_cov hple (n.factorization p)

private lemma stewart_practical {n : ℕ} (h : stewart n) : practical n := by
  refine ⟨h.1, fun m hm => ?_⟩
  exact stewart_covers n.primeFactors.card n rfl h m (le_trans hm (le_sigma h.1))

private lemma stewart_one : stewart 1 :=
  ⟨by decide, fun p hp h1 => absurd (Nat.dvd_one.mp h1) hp.ne_one⟩

private lemma stewart_mul_of_le {m a : ℕ} (hm : stewart m) (ha : 1 ≤ a) (hle : a ≤ sigma m + 1) :
    stewart (m * a) := by
  have hm_pos : 0 < m := hm.1
  have ha_pos : 0 < a := by omega
  refine ⟨mul_pos hm_pos ha_pos, fun p hp hdvd => ?_⟩
  have hmono : sigma (partLt m p) ≤ sigma (partLt (m * a) p) :=
    sigma_mono_of_dvd (partLt_dvd_mul m a p hm_pos ha_pos) (partLt_pos _ _)
  by_cases hpm : p ∣ m
  · exact le_trans (hm.2 p hp hpm) (Nat.add_le_add_right hmono 1)
  · have hpa : p ∣ a := (hp.dvd_mul.mp hdvd).resolve_left hpm
    have hp_le_a : p ≤ a := Nat.le_of_dvd ha_pos hpa
    let S := m.primeFactors.filter (p < ·)
    by_cases hS : S.Nonempty
    · let q := S.min' hS
      have hq_S : q ∈ S := Finset.min'_mem S hS
      have hq_mem : q ∈ m.primeFactors := (Finset.mem_filter.mp hq_S).1
      have hp_lt_q : p < q := (Finset.mem_filter.mp hq_S).2
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
      have hpart_eq : partLt m q = partLt m p := by
        unfold partLt
        congr 1
        ext r
        simp only [Finset.mem_filter]
        constructor
        · intro ⟨hr, hlt⟩
          refine ⟨hr, ?_⟩
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact hpm (Nat.dvd_of_mem_primeFactors hr)
          · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hr, hgt⟩
            have hqle : q ≤ r := Finset.min'_le S r hrS
            omega
        · intro ⟨hr, hlt⟩
          exact ⟨hr, lt_trans hlt hp_lt_q⟩
      have hq_le : q ≤ sigma (partLt m q) + 1 := hm.2 q hq_prime hq_dvd
      rw [hpart_eq] at hq_le
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hall : ∀ q ∈ m.primeFactors, q < p := by
        intro q hq
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact hpm (Nat.dvd_of_mem_primeFactors hq)
        · have : q ∈ S := Finset.mem_filter.mpr ⟨hq, hgt⟩
          rw [hS] at this
          exact Finset.notMem_empty q this
      have hpart_m : partLt m p = m := partLt_eq_self_of_all_lt hm_pos hall
      rw [← hpart_m] at hle
      omega

private lemma stewart_two_pow (k : ℕ) : stewart (2 ^ k) := by
  induction k with
  | zero => simpa using stewart_one
  | succ k ih =>
    rw [pow_succ]
    apply stewart_mul_of_le ih (by decide)
    rw [sigma_two_pow]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [pow_succ]; omega

private lemma stewart_two_mul_three_pow (j : ℕ) : stewart (2 * 3 ^ j) := by
  induction j with
  | zero => simpa using stewart_two_pow 1
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    apply stewart_mul_of_le ih (by decide)
    have h2 : 2 * 3 ^ j ≤ sigma (2 * 3 ^ j) := le_sigma ih.1
    have : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
    omega

private lemma sigma_five_mul_two_pow (k : ℕ) : sigma (2 ^ k * 5) + 1 = 6 * 2 ^ (k + 1) - 5 := by
  have hcop : Nat.Coprime (2 ^ k) 5 := (by decide : Nat.Coprime 2 5).pow_left k
  rw [sigma_mul_of_coprime hcop, sigma_prime (p := 5) (by decide)]
  have h2 := sigma_two_pow k
  have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  omega

private lemma sigma_seven_mul_two_pow (k : ℕ) : sigma (2 ^ k * 7) + 1 = 8 * 2 ^ (k + 1) - 7 := by
  have hcop : Nat.Coprime (2 ^ k) 7 := (by decide : Nat.Coprime 2 7).pow_left k
  rw [sigma_mul_of_coprime hcop, sigma_prime (p := 7) (by decide)]
  have h2 := sigma_two_pow k
  have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  omega

private lemma two_mul_sigma_two_mul_three_pow (j : ℕ) :
    2 * (sigma (2 * 3 ^ j) + 1) = 9 * 3 ^ j - 1 := by
  have hcop : Nat.Coprime 2 (3 ^ j) := (by decide : Nat.Coprime 2 3).pow_right j
  rw [sigma_mul_of_coprime hcop, sigma_prime (p := 2) Nat.prime_two]
  have h3 := two_mul_sigma_three_pow j
  have : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
  have : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
  omega

private lemma sigma_22_mul_three_pow (j : ℕ) :
    sigma (2 * 3 ^ j * 11) + 1 = 54 * 3 ^ j - 17 := by
  have hcop1 : Nat.Coprime (2 * 3 ^ j) 11 :=
    (by decide : Nat.Coprime 2 11).mul_left ((by decide : Nat.Coprime 3 11).pow_left j)
  have hcop2 : Nat.Coprime 2 (3 ^ j) := (by decide : Nat.Coprime 2 3).pow_right j
  rw [sigma_mul_of_coprime hcop1, sigma_mul_of_coprime hcop2,
    sigma_prime (p := 2) Nat.prime_two, sigma_prime (p := 11) (by decide)]
  have h3 := two_mul_sigma_three_pow j
  have : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
  have : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
  omega

private lemma crt_step {n m1 m2h : ℕ}
    (hm1 : stewart m1) (hm2 : stewart (2 * m2h))
    (hcop : Nat.Coprime m1 m2h)
    (hn_hi : n ≤ m1 * (sigma m1 + 1))
    (hm1_le : m1 ≤ sigma (2 * m2h) + 1)
    (hn_lo : 2 * m2h * m1 < n) :
    ∃ p q : ℕ, p < n ∧ q < n ∧ practical p ∧ practical q ∧ 2 * n = 2 * p + q := by
  have hm1_pos : 0 < m1 := hm1.1
  have hm2h_pos : 0 < m2h := by
    have := hm2.1; omega
  have : NeZero m1 := ⟨hm1_pos.ne'⟩
  have hunit : IsUnit (m2h : ZMod m1) := (ZMod.isUnit_iff_coprime m2h m1).mpr hcop.symm
  let u := hunit.unit
  let x : ZMod m1 := (n : ZMod m1) * (u⁻¹ : (ZMod m1)ˣ)
  let b0 : ℕ := x.val
  let b : ℕ := if b0 = 0 then m1 else b0
  have hb_ge : 1 ≤ b := by
    dsimp only [b]
    split_ifs with h0
    · exact hm1_pos
    · omega
  have hb_le : b ≤ m1 := by
    dsimp only [b, b0]
    split_ifs with h0
    · exact le_rfl
    · exact le_of_lt (ZMod.val_lt x)
  have hmod_zmod : ((m2h * b : ℕ) : ZMod m1) = (n : ZMod m1) := by
    have hb_cast : (b : ZMod m1) = x := by
      dsimp only [b, b0]
      split_ifs with h0
      · rw [ZMod.natCast_self]
        have : x = (x.val : ZMod m1) := (ZMod.natCast_zmod_val x).symm
        rw [this, h0]; simp
      · exact ZMod.natCast_zmod_val x
    rw [Nat.cast_mul, hb_cast]
    dsimp only [x]
    have hu : (m2h : ZMod m1) = (u : ZMod m1) := rfl
    rw [hu, mul_comm (n : ZMod m1), ← mul_assoc]
    simp
  have hmod : m2h * b ≡ n [MOD m1] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod_zmod
  have hq_lt : 2 * m2h * b < n := by
    calc 2 * m2h * b ≤ 2 * m2h * m1 := Nat.mul_le_mul_left _ hb_le
      _ < n := hn_lo
  have h2mb : 2 * m2h * b = 2 * (m2h * b) := by ring
  have hmb_lt : m2h * b < n := by omega
  have hdvd : m1 ∣ (n - m2h * b) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hsub : (n - m2h * b) + m2h * b = n := Nat.sub_add_cancel hmb_lt.le
    have h1 : ((n - m2h * b) + m2h * b) % m1 = n % m1 := congrArg (· % m1) hsub
    have h2 : (m2h * b) % m1 = n % m1 := hmod
    have : ((n - m2h * b) % m1 + (m2h * b) % m1) % m1 = n % m1 := by
      rw [← Nat.add_mod]; exact h1
    rw [h2] at this
    have hlt := Nat.mod_lt (n - m2h * b) hm1_pos
    have hlt2 := Nat.mod_lt n hm1_pos
    by_contra hne
    have hgt : 0 < (n - m2h * b) % m1 := Nat.pos_of_ne_zero hne
    by_cases hsum : (n - m2h * b) % m1 + n % m1 < m1
    · rw [Nat.mod_eq_of_lt hsum] at this; omega
    · have : ((n - m2h * b) % m1 + n % m1) % m1 = (n - m2h * b) % m1 + n % m1 - m1 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  let a := (n - m2h * b) / m1
  have hma : m1 * a = n - m2h * b := Nat.mul_div_cancel' hdvd
  have ha_ge : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := Nat.eq_zero_of_not_pos (fun h => h0 h)
    have hzero : n - m2h * b = 0 := by rw [← hma, ha0, mul_zero]
    omega
  have ha_le : a ≤ sigma m1 + 1 := by
    have : m1 * a ≤ m1 * (sigma m1 + 1) := by omega
    exact Nat.le_of_mul_le_mul_left this hm1_pos
  have hb_le2 : b ≤ sigma (2 * m2h) + 1 := le_trans hb_le hm1_le
  refine ⟨m1 * a, 2 * m2h * b, ?_, hq_lt, ?_, ?_, ?_⟩
  · have : 1 ≤ m2h * b := Nat.mul_pos hm2h_pos (by omega)
    omega
  · exact stewart_practical (stewart_mul_of_le hm1 ha_ge ha_le)
  · exact stewart_practical (stewart_mul_of_le hm2 hb_ge hb_le2)
  · omega

private def isEasyPrac (x : ℕ) : Bool :=
  0 < x &&
    (x == 1 ||
     (x % 2 == 0 && x ≤ 8) ||
     (x % 4 == 0 && x ≤ 32) ||
     (x % 6 == 0 && x ≤ 78) ||
     (x % 8 == 0 && x ≤ 128) ||
     (x % 12 == 0 && x ≤ 348) ||
     (x % 16 == 0 && x ≤ 512) ||
     (x % 18 == 0 && x ≤ 720))

private lemma stewart_12 : stewart 12 := by
  have h4 : stewart 4 := by simpa using stewart_two_pow 2
  have hsig : sigma 4 + 1 = 8 := by simpa using sigma_two_pow 2
  exact stewart_mul_of_le h4 (a := 3) (by decide) (by omega)

private lemma sigma_12 : sigma 12 + 1 = 29 := by
  have hcop : Nat.Coprime 4 3 := by decide
  have h12 : sigma 12 = sigma 4 * sigma 3 := sigma_mul_of_coprime hcop
  have h2 : sigma 4 + 1 = 8 := by simpa using sigma_two_pow 2
  have hs4 : sigma 4 = 7 := by omega
  have h3 : sigma 3 = 4 := sigma_prime (p := 3) Nat.prime_three
  rw [hs4, h3] at h12
  omega

private lemma isEasyPrac_sound {x : ℕ} (hx : isEasyPrac x = true) : practical x := by
  unfold isEasyPrac at hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  rcases hx with ⟨hxpos, hcases⟩
  rcases hcases with ((((((rfl | ⟨hd, hle⟩) | ⟨hd, hle⟩) | ⟨hd, hle⟩) | ⟨hd, hle⟩) | ⟨hd, hle⟩) | ⟨hd, hle⟩) | ⟨hd, hle⟩
  · exact stewart_practical stewart_one
  · have hq : 2 * (x / 2) = x := by omega
    rw [← hq]
    have hs : sigma 2 + 1 = 4 := by simpa using sigma_two_pow 1
    exact stewart_practical (stewart_mul_of_le (by simpa using stewart_two_pow 1) (by omega) (by omega))
  · have hq : 4 * (x / 4) = x := by omega
    rw [← hq]
    have hs : sigma 4 + 1 = 8 := by simpa using sigma_two_pow 2
    exact stewart_practical (stewart_mul_of_le (by simpa using stewart_two_pow 2) (by omega) (by omega))
  · have hq : 6 * (x / 6) = x := by omega
    rw [← hq]
    have hs : 2 * (sigma 6 + 1) = 26 := by simpa using two_mul_sigma_two_mul_three_pow 1
    exact stewart_practical (stewart_mul_of_le (by simpa using stewart_two_mul_three_pow 1) (by omega) (by omega))
  · have hq : 8 * (x / 8) = x := by omega
    rw [← hq]
    have hs : sigma 8 + 1 = 16 := by simpa using sigma_two_pow 3
    exact stewart_practical (stewart_mul_of_le (by simpa using stewart_two_pow 3) (by omega) (by omega))
  · have hq : 12 * (x / 12) = x := by omega
    rw [← hq]
    exact stewart_practical (stewart_mul_of_le stewart_12 (by omega) (by rw [sigma_12]; omega))
  · have hq : 16 * (x / 16) = x := by omega
    rw [← hq]
    have hs : sigma 16 + 1 = 32 := by simpa using sigma_two_pow 4
    exact stewart_practical (stewart_mul_of_le (by simpa using stewart_two_pow 4) (by omega) (by omega))
  · have hq : 18 * (x / 18) = x := by omega
    rw [← hq]
    have hs : 2 * (sigma 18 + 1) = 80 := by simpa using two_mul_sigma_two_mul_three_pow 2
    exact stewart_practical (stewart_mul_of_le (by simpa using stewart_two_mul_three_pow 2) (by omega) (by omega))

private def smallW1 : List ℕ :=
  [ 4, 4, 4, 6, 6, 6, 8, 8, 12, 8, 12, 12, 16, 12, 16, 12, 12, 12, 20, 16,
    16, 16, 18, 16, 20, 16, 16, 18, 18, 18, 20, 20, 28, 20, 24, 24, 32, 24, 28, 24,
    24, 28, 32, 28, 28, 30, 30, 28, 32, 30, 28, 32, 30, 30, 32, 32, 40, 32, 36, 36,
    56, 36, 40, 36, 36, 40, 56, 40, 40, 42, 42 ]

private def smallW2 : List ℕ :=
  [ 40, 56, 42, 40, 48, 42, 42, 56, 48, 64, 54, 48, 48, 56, 48, 64, 48, 48, 54, 56,
    54, 64, 54, 54, 56, 56, 54, 64, 56, 60, 54, 80, 56, 64, 56, 66, 60, 80, 60, 88,
    60, 72, 64, 80, 64, 88, 66, 78, 64, 80, 66, 64, 72, 66, 66, 104, 72, 88, 78, 72,
    72, 104, 72, 112, 80, 78, 78, 80, 78, 112, 80 ]

private def smallW3 : List ℕ :=
  [ 84, 84, 104, 78, 88, 80, 90, 88, 128, 84, 112, 80, 96, 88, 128, 84, 160, 84, 84, 88,
    104, 88, 88, 90, 90, 88, 128, 90, 112, 96, 96, 90, 176, 96, 160, 104, 120, 96, 104, 96,
    160, 104, 108, 112, 128, 104, 112, 104, 132, 108, 176, 108, 160, 104, 120, 112, 104, 108, 160, 104,
    108, 112, 128, 108, 112, 108, 132, 112, 176, 112, 208 ]

private def smallW4 : List ℕ :=
  [ 128, 120, 112, 176, 120, 160, 120, 126, 160, 128, 120, 208, 126, 132, 120, 224, 120, 208, 128, 120,
    126, 176, 126, 160, 128, 126, 132, 128, 126, 208, 128, 132, 160, 224, 132, 208, 128, 156, 144, 176,
    132, 160, 132, 144, 160, 224, 144, 256, 162, 168, 156, 224, 144, 208, 144, 156, 160, 176, 144, 160,
    176, 144, 144, 272, 144, 256, 156, 168, 160, 224, 156 ]

private def checkSmallList : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps =>
    decide (p < n) && decide (n < 2 * p) && isEasyPrac p && isEasyPrac (2 * (n - p)) &&
      checkSmallList (n + 1) ps

private lemma checkSmallList_sound : ∀ (k : ℕ) (L : List ℕ) (n : ℕ),
    checkSmallList k L = true → k ≤ n → n < k + L.length →
    ∃ p q : ℕ, p < n ∧ q < n ∧ practical p ∧ practical q ∧ 2 * n = 2 * p + q := by
  intro k L
  induction L generalizing k with
  | nil => intro n _ h1 h2; simp at h2; omega
  | cons p ps ih =>
    intro n hok hlo hhi
    simp only [checkSmallList, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hkn : n = k
    · subst hkn
      exact ⟨p, 2 * (n - p), hok.1.1.1.1, by omega,
        isEasyPrac_sound hok.1.1.2, isEasyPrac_sound hok.1.2, by omega⟩
    · apply ih (k + 1) n hok.2 (by omega)
      simp only [List.length_cons] at hhi
      omega

private lemma smallW1_ok : checkSmallList 5 smallW1 = true := by decide
private lemma smallW2_ok : checkSmallList 76 smallW2 = true := by decide
private lemma smallW3_ok : checkSmallList 147 smallW3 = true := by decide
private lemma smallW4_ok : checkSmallList 218 smallW4 = true := by decide

private lemma small_cases {n : ℕ} (hlo : 5 ≤ n) (hhi : n ≤ 288) :
    ∃ p q : ℕ, p < n ∧ q < n ∧ practical p ∧ practical q ∧ 2 * n = 2 * p + q := by
  have hl1 : smallW1.length = 71 := by decide
  have hl2 : smallW2.length = 71 := by decide
  have hl3 : smallW3.length = 71 := by decide
  have hl4 : smallW4.length = 71 := by decide
  by_cases h1 : n < 76
  · exact checkSmallList_sound 5 smallW1 n smallW1_ok hlo (by omega)
  · by_cases h2 : n < 147
    · exact checkSmallList_sound 76 smallW2 n smallW2_ok (by omega) (by omega)
    · by_cases h3 : n < 218
      · exact checkSmallList_sound 147 smallW3 n smallW3_ok (by omega) (by omega)
      · exact checkSmallList_sound 218 smallW4 n smallW4_ok (by omega) (by omega)

private def hiC (k : ℕ) : ℕ := (7 * 2 ^ (k - 2)) * (4 * 2 ^ k - 7)

private lemma pick_m1 {n : ℕ} (hn : 14960 < n) :
    ∃ m1 : ℕ, 64 ≤ m1 ∧ stewart m1 ∧ Nat.Coprime m1 3 ∧ Nat.Coprime m1 11 ∧
      n ≤ m1 * (sigma m1 + 1) ∧ (m1 + 16) * m1 < n := by
  have hex : ∃ k : ℕ, n ≤ hiC k := by
    refine ⟨n + 2, ?_⟩
    dsimp only [hiC]
    have hpow : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
    have hpow2 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hsub : n + 2 - 2 = n := by omega
    rw [hsub]
    have h4 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
    have hge7 : 7 ≤ 4 * 2 ^ (n + 2) := by omega
    have h1 : 1 ≤ 7 * 2 ^ n := by omega
    have h2 : n ≤ 4 * 2 ^ (n + 2) - 7 := by omega
    calc n = 1 * n := (one_mul n).symm
      _ ≤ (7 * 2 ^ n) * (4 * 2 ^ (n + 2) - 7) := Nat.mul_le_mul h1 h2
  classical
  let k := Nat.find hex
  have hk_spec : n ≤ hiC k := Nat.find_spec hex
  have hk_ge : 6 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hle5 : hiC k ≤ 6776 := by
      interval_cases k <;> decide
    omega
  have hk_prev : hiC (k - 1) < n := by
    by_contra hle
    push Not at hle
    exact Nat.find_min hex (by omega : k - 1 < k) hle
  have hk2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    have : k = (k - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have h2k_ge : 64 ≤ 2 ^ k := by
    calc 64 = 2 ^ 6 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge
  have h2km2_ge : 16 ≤ 2 ^ (k - 2) := by omega
  by_cases hA : n ≤ 2 ^ k * 2 ^ (k + 1)
  · refine ⟨2 ^ k, h2k_ge, stewart_two_pow k,
      (by decide : Nat.Coprime 2 3).pow_left k,
      (by decide : Nat.Coprime 2 11).pow_left k, ?_, ?_⟩
    · rw [sigma_two_pow]; exact hA
    · have hk3 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        have : k - 1 = (k - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      have hk3' : 2 ^ (k - 2) = 2 * 2 ^ (k - 1 - 2) := by
        have : k - 2 = (k - 1 - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      dsimp only [hiC] at hk_prev
      set t := 2 ^ (k - 1 - 2)
      have ht_ge : 8 ≤ t := by omega
      have hhi_eq : 7 * t * (4 * 2 ^ (k - 1) - 7) + 49 * t = 112 * t * t := by
        have h1 : 4 * 2 ^ (k - 1) = 16 * t := by omega
        rw [h1]
        have hge : 7 ≤ 16 * t := by omega
        have hsub : 7 * t * (16 * t - 7) + 7 * t * 7 = 7 * t * (16 * t) := by
          rw [← mul_add, Nat.sub_add_cancel hge]
        linarith
      have h2k_eq : 2 ^ k = 8 * t := by omega
      rw [h2k_eq]
      nlinarith
  · by_cases hB : n ≤ (2 ^ (k - 2) * 5) * (6 * 2 ^ (k - 1) - 5)
    · have hst5 : stewart (2 ^ (k - 2) * 5) := by
        apply stewart_mul_of_le (stewart_two_pow (k - 2)) (by decide)
        rw [sigma_two_pow]
        have : 2 ^ (k - 2 + 1) = 2 * 2 ^ (k - 2) := by rw [pow_succ]; ring
        omega
      refine ⟨2 ^ (k - 2) * 5, by omega, hst5,
        ((by decide : Nat.Coprime 2 3).pow_left _).mul_left (by decide),
        ((by decide : Nat.Coprime 2 11).pow_left _).mul_left (by decide), ?_, ?_⟩
      · rw [sigma_five_mul_two_pow, show k - 2 + 1 = k - 1 by omega]
        exact hB
      · have hkp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        nlinarith
    · have hst7 : stewart (2 ^ (k - 2) * 7) := by
        apply stewart_mul_of_le (stewart_two_pow (k - 2)) (by decide)
        rw [sigma_two_pow]
        have : 2 ^ (k - 2 + 1) = 2 * 2 ^ (k - 2) := by rw [pow_succ]; ring
        omega
      refine ⟨2 ^ (k - 2) * 7, by omega, hst7,
        ((by decide : Nat.Coprime 2 3).pow_left _).mul_left (by decide),
        ((by decide : Nat.Coprime 2 11).pow_left _).mul_left (by decide), ?_, ?_⟩
      · rw [sigma_seven_mul_two_pow]
        have h1 : 8 * 2 ^ (k - 2 + 1) = 4 * 2 ^ k := by
          have : k - 2 + 1 = k - 1 := by omega
          have : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          omega
        dsimp only [hiC] at hk_spec
        rw [h1, mul_comm (2 ^ (k - 2)) 7]
        exact hk_spec
      · have hk1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, pow_succ]; ring
        set s := 2 ^ (k - 2)
        have hge5 : 5 ≤ 12 * s := by omega
        have hB' : 5 * s * (12 * s - 5) < n := by
          have : s * 5 * (6 * 2 ^ (k - 1) - 5) = 5 * s * (12 * s - 5) := by
            rw [hk1]
            have : 6 * (2 * s) = 12 * s := by ring
            rw [this]
            ring
          omega
        have hsub : 5 * s * (12 * s - 5) + 25 * s = 60 * s * s := by
          have h1 : 5 * s * (12 * s - 5) + 5 * s * 5 = 5 * s * (12 * s) := by
            rw [← mul_add, Nat.sub_add_cancel hge5]
          linarith
        nlinarith

private lemma pick_m2h {m1 : ℕ} (hm1_ge : 64 ≤ m1) (hcop3 : Nat.Coprime m1 3)
    (hcop11 : Nat.Coprime m1 11) :
    ∃ m2h : ℕ, stewart (2 * m2h) ∧ Nat.Coprime m1 m2h ∧
      m1 ≤ sigma (2 * m2h) + 1 ∧ 2 * m2h ≤ m1 + 16 := by
  by_cases h121 : m1 ≤ 121
  · refine ⟨3 ^ 3, stewart_two_mul_three_pow 3, hcop3.pow_right 3, ?_, by omega⟩
    have h := two_mul_sigma_two_mul_three_pow 3
    have hpow : 3 ^ 3 = 27 := by decide
    omega
  · have hex : ∃ j : ℕ, 2 * m1 ≤ 9 * 3 ^ j - 1 := by
      refine ⟨m1, ?_⟩
      have : m1 < 3 ^ m1 := Nat.lt_pow_self (by decide)
      omega
    classical
    let j := Nat.find hex
    have hj_spec : 2 * m1 ≤ 9 * 3 ^ j - 1 := Nat.find_spec hex
    have hj_ge : 4 ≤ j := by
      by_contra hlt
      push Not at hlt
      have : 9 * 3 ^ j - 1 ≤ 242 := by interval_cases j <;> decide
      omega
    have hj_prev : 9 * 3 ^ (j - 1) - 1 < 2 * m1 := by
      by_contra hle
      push Not at hle
      exact Nat.find_min hex (by omega : j - 1 < j) hle
    have h3rel : 3 ^ (j - 1) = 9 * 3 ^ (j - 3) := by
      have : j - 1 = (j - 3) + 2 := by omega
      rw [this, pow_add]; ring
    have h3ge : 3 ≤ 3 ^ (j - 3) := by
      have : 1 ≤ j - 3 := by omega
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (j - 3) := Nat.pow_le_pow_right (by decide) this
    by_cases hV : m1 ≤ 54 * 3 ^ (j - 3) - 17
    · refine ⟨3 ^ (j - 3) * 11, ?_, (hcop3.pow_right _).mul_right hcop11, ?_, ?_⟩
      · rw [← mul_assoc]
        apply stewart_mul_of_le (stewart_two_mul_three_pow (j - 3)) (by decide)
        have h := two_mul_sigma_two_mul_three_pow (j - 3)
        omega
      · rw [← mul_assoc, sigma_22_mul_three_pow]
        exact hV
      · omega
    · refine ⟨3 ^ j, stewart_two_mul_three_pow j, hcop3.pow_right j, ?_, ?_⟩
      · have h := two_mul_sigma_two_mul_three_pow j
        omega
      · have h3j : 3 ^ j = 3 * 3 ^ (j - 1) := by
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        omega

theorem main : ∀ n : ℕ, 4 < n →
    ∃ p q : ℕ, p < n ∧ q < n ∧ practical p ∧ practical q ∧ 2 * n = 2 * p + q := by
  intro n hn
  by_cases h288 : n ≤ 288
  · exact small_cases (by omega) h288
  · by_cases h512 : n ≤ 512
    · have hs1 : sigma 16 + 1 = 32 := by simpa using sigma_two_pow 4
      have hs2 : 2 * (sigma 18 + 1) = 80 := by simpa using two_mul_sigma_two_mul_three_pow 2
      exact crt_step (m1 := 16) (m2h := 9)
        (by simpa using stewart_two_pow 4)
        (by simpa using stewart_two_mul_three_pow 2)
        (by decide) (by omega) (by show 16 ≤ sigma 18 + 1; omega) (by omega)
    · by_cases h1596 : n ≤ 1596
      · have h4 : sigma 4 + 1 = 8 := by simpa using sigma_two_pow 2
        have h28 : stewart 28 := by
          simpa using stewart_mul_of_le (by simpa using stewart_two_pow 2) (a := 7) (by decide) (by omega)
        have hs1 : sigma 28 + 1 = 57 := by simpa using sigma_seven_mul_two_pow 2
        have hs2 : 2 * (sigma 18 + 1) = 80 := by simpa using two_mul_sigma_two_mul_three_pow 2
        exact crt_step (m1 := 28) (m2h := 9) h28
          (by simpa using stewart_two_mul_three_pow 2)
          (by decide) (by omega) (by show 28 ≤ sigma 18 + 1; omega) (by omega)
      · by_cases h3640 : n ≤ 3640
        · have h8 : sigma 8 + 1 = 16 := by simpa using sigma_two_pow 3
          have h40 : stewart 40 := by
            simpa using stewart_mul_of_le (by simpa using stewart_two_pow 3) (a := 5) (by decide) (by omega)
          have hs1 : sigma 40 + 1 = 91 := by simpa using sigma_five_mul_two_pow 3
          have hs2 : 2 * (sigma 18 + 1) = 80 := by simpa using two_mul_sigma_two_mul_three_pow 2
          exact crt_step (m1 := 40) (m2h := 9) h40
            (by simpa using stewart_two_mul_three_pow 2)
            (by decide) (by omega) (by show 40 ≤ sigma 18 + 1; omega) (by omega)
        · by_cases h6776 : n ≤ 6776
          · have h8 : sigma 8 + 1 = 16 := by simpa using sigma_two_pow 3
            have h56 : stewart 56 := by
              simpa using stewart_mul_of_le (by simpa using stewart_two_pow 3) (a := 7) (by decide) (by omega)
            have hs1 : sigma 56 + 1 = 121 := by simpa using sigma_seven_mul_two_pow 3
            have hs2 : 2 * (sigma 54 + 1) = 242 := by simpa using two_mul_sigma_two_mul_three_pow 3
            exact crt_step (m1 := 56) (m2h := 27) h56
              (by simpa using stewart_two_mul_three_pow 3)
              (by decide) (by omega) (by show 56 ≤ sigma 54 + 1; omega) (by omega)
          · by_cases h14960 : n ≤ 14960
            · have h16 : sigma 16 + 1 = 32 := by simpa using sigma_two_pow 4
              have h80 : stewart 80 := by
                simpa using stewart_mul_of_le (by simpa using stewart_two_pow 4) (a := 5) (by decide) (by omega)
              have hs1 : sigma 80 + 1 = 187 := by simpa using sigma_five_mul_two_pow 4
              have hs2 : 2 * (sigma 54 + 1) = 242 := by simpa using two_mul_sigma_two_mul_three_pow 3
              exact crt_step (m1 := 80) (m2h := 27) h80
                (by simpa using stewart_two_mul_three_pow 3)
                (by decide) (by omega) (by show 80 ≤ sigma 54 + 1; omega) (by omega)
            · obtain ⟨m1, hm1_ge, hm1_st, hcop3, hcop11, hn_hi, hm1_lo⟩ := pick_m1 (n := n) (by omega)
              obtain ⟨m2h, hm2_st, hcop, hm1_le, hm2_le⟩ := pick_m2h hm1_ge hcop3 hcop11
              have hn_lo : 2 * m2h * m1 < n := by nlinarith
              exact crt_step hm1_st hm2_st hcop hn_hi hm1_le hn_lo

end OMA.P_oeis_a214841

theorem OMA.solution : type_of% @OMA.S_oeis_a214841.main :=
  OMA.P_oeis_a214841.main
