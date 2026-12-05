import OMAStatements.S_oeis_a329440

/-!
# Proof of OEIS A329440

For `n ≥ 1`, let `E = maxExp n` and `φ = Nat.totient n ≥ 1`.
1. Nonemptiness: the `0/1`-digit number `m₀` with digits `0` at positions `< E`
   and `1` at `E + i * φ` for `0 ≤ i < n` has `Nat.ofDigits b D = b ^ E * ∑ i < n, b ^ (i * φ)`,
   which is divisible by every `p ^ n.factorization p` (`p ∣ b` via `b ^ E`, and `¬ p ∣ b`
   via Euler's theorem `b ^ φ ≡ 1 [MOD p ^ e]`).
2. Lower bound `E ≤ lowestOne (a n)`: evaluating `Nat.ofDigits p (Nat.digits 10 (a n))`
   at each `p ∈ n.primeFactors` gives `p ^ n.factorization p ∣ p ^ lowestOne (a n) * (1 + p * t)`.
3. Upper bound `lowestOne (a n) ≤ E`: if `E < lowestOne (a n)`, then `(a n).digits 10`
   starts with `0`, and `(a n) / 10` remains in the defining set, contradicting `sInf`.
-/

namespace OMA.A329440Proof

open OMA.S_oeis_a329440 Finset

private lemma finset_prod_dvd_of_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (x : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ x) : ∏ i ∈ s, f i ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hdvd a (mem_insert_self a s))
      (ih (fun i hi j hj hij => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
        (fun i hi => hdvd i (mem_insert_of_mem hi)))
    exact Nat.Coprime.prod_right fun i hi =>
      hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun heq => ha (heq ▸ hi))

private lemma dvd_of_primeFactors_pow_dvd {n x : ℕ} (hn : 1 ≤ n)
    (h : ∀ p ∈ n.primeFactors, p ^ n.factorization p ∣ x) : n ∣ x := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  rw [← hprod]
  refine finset_prod_dvd_of_coprime n.primeFactors (fun p => p ^ n.factorization p) x ?_ h
  intro p hp q hq hpq
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _

private lemma ofDigits_replicate_zero (b k : ℕ) (L : List ℕ) :
    Nat.ofDigits b (List.replicate k 0 ++ L) = b ^ k * Nat.ofDigits b L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih, pow_succ]
    ring

private def witnessBody (φ : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | k + 2 => 1 :: (List.replicate (φ - 1) 0 ++ witnessBody φ (k + 1))

private lemma witnessBody_le_one (φ : ℕ) :
    ∀ n : ℕ, ∀ d ∈ witnessBody φ n, d ≤ 1
  | 0, _, hd => by simp [witnessBody] at hd
  | 1, d, hd => by simp [witnessBody] at hd; omega
  | k + 2, d, hd => by
    simp only [witnessBody, List.mem_cons, List.mem_append, List.mem_replicate] at hd
    rcases hd with rfl | ⟨_, rfl⟩ | hmem
    · exact le_rfl
    · exact Nat.zero_le 1
    · exact witnessBody_le_one φ (k + 1) d hmem

private lemma witnessBody_ne_nil (φ : ℕ) : ∀ n : ℕ, 1 ≤ n → witnessBody φ n ≠ []
  | 0, hn => by omega
  | 1, _ => by simp [witnessBody]
  | _ + 2, _ => by simp [witnessBody]

private lemma witnessBody_getLast (φ : ℕ) :
    ∀ (n : ℕ) (hn : 1 ≤ n),
      (witnessBody φ n).getLast (witnessBody_ne_nil φ n hn) = 1
  | 0, hn => by omega
  | 1, _ => by simp [witnessBody]
  | k + 2, _ => by
    have hne_app : List.replicate (φ - 1) 0 ++ witnessBody φ (k + 1) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (witnessBody_ne_nil φ (k + 1) (by omega))
    change (1 :: (List.replicate (φ - 1) 0 ++ witnessBody φ (k + 1))).getLast _ = 1
    rw [List.getLast_cons hne_app,
      List.getLast_append_of_ne_nil _ (witnessBody_ne_nil φ (k + 1) (by omega))]
    exact witnessBody_getLast φ (k + 1) (by omega)

private lemma ofDigits_witnessBody (b φ : ℕ) (hφ : 1 ≤ φ) :
    ∀ n : ℕ, 1 ≤ n →
      Nat.ofDigits b (witnessBody φ n) = ∑ i ∈ Finset.range n, b ^ (i * φ)
  | 0, hn => by omega
  | 1, _ => by simp [witnessBody]
  | k + 2, _ => by
    have ih := ofDigits_witnessBody b φ hφ (k + 1) (by omega)
    rw [show witnessBody φ (k + 2) =
        1 :: (List.replicate (φ - 1) 0 ++ witnessBody φ (k + 1)) from rfl,
      Nat.ofDigits_cons, ofDigits_replicate_zero, ih]
    have hpow_phi : b * b ^ (φ - 1) = b ^ φ := by
      rw [← pow_succ', show φ - 1 + 1 = φ by omega]
    calc
      1 + b * (b ^ (φ - 1) * ∑ i ∈ Finset.range (k + 1), b ^ (i * φ))
          = 1 + b ^ φ * ∑ i ∈ Finset.range (k + 1), b ^ (i * φ) := by rw [← mul_assoc, hpow_phi]
      _ = b ^ (0 * φ) + ∑ i ∈ Finset.range (k + 1), b ^ ((i + 1) * φ) := by
          rw [Finset.mul_sum]
          simp only [zero_mul, pow_zero]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← pow_add, add_mul, one_mul, add_comm φ (i * φ)]
      _ = ∑ i ∈ Finset.range (k + 2), b ^ (i * φ) := by
          conv_rhs => rw [Finset.sum_range_succ']
          ring

private lemma exists_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ (∀ d ∈ Nat.digits 10 m, d ≤ 1) ∧
      ∀ b : ℕ, 2 ≤ b → n ∣ Nat.ofDigits b (Nat.digits 10 m) := by
  let E := maxExp n
  let φ := Nat.totient n
  have hφ : 1 ≤ φ := Nat.totient_pos.mpr hn
  let D : List ℕ := List.replicate E 0 ++ witnessBody φ n
  have hD_le1 : ∀ d ∈ D, d ≤ 1 := by
    intro d hd
    simp only [D, List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | hmem
    · exact Nat.zero_le 1
    · exact witnessBody_le_one φ n d hmem
  have hD_ne : D ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (witnessBody_ne_nil φ n hn)
  have hD_last : D.getLast hD_ne ≠ 0 := by
    dsimp only [D]
    rw [List.getLast_append_of_ne_nil _ (witnessBody_ne_nil φ n hn),
      witnessBody_getLast φ n hn]
    omega
  have hD_digits : Nat.digits 10 (Nat.ofDigits 10 D) = D :=
    Nat.digits_ofDigits 10 (by decide) D (fun d hd => lt_of_le_of_lt (hD_le1 d hd) (by decide))
      (fun _ => hD_last)
  have hm_pos : 0 < Nat.ofDigits 10 D := by
    dsimp only [D]
    rw [ofDigits_replicate_zero, ofDigits_witnessBody 10 φ hφ n hn]
    have hsum_pos : 0 < ∑ i ∈ Finset.range n, 10 ^ (i * φ) := by
      have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
      exact lt_of_lt_of_le (by simp : 0 < 10 ^ (0 * φ))
        (Finset.single_le_sum (fun i _ => Nat.zero_le (10 ^ (i * φ))) h0)
    exact Nat.mul_pos (by positivity) hsum_pos
  refine ⟨Nat.ofDigits 10 D, hm_pos, ?_, ?_⟩
  · rw [hD_digits]
    exact hD_le1
  · intro b _hb
    rw [hD_digits]
    dsimp only [D]
    rw [ofDigits_replicate_zero, ofDigits_witnessBody b φ hφ n hn]
    refine dvd_of_primeFactors_pow_dvd hn fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    let e := n.factorization p
    have he_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    by_cases hpb : p ∣ b
    · have he_le : e ≤ E := Finset.le_sup (f := fun q => n.factorization q) hp
      exact dvd_mul_of_dvd_left
        ((pow_dvd_pow_of_dvd hpb e).trans (pow_dvd_pow b he_le)) _
    · have hcop_p : Nat.Coprime b p := (hp_prime.coprime_iff_not_dvd.mpr hpb).symm
      have hcop : Nat.Coprime b (p ^ e) := hcop_p.pow_right e
      have htot_dvd : (p ^ e).totient ∣ φ := Nat.totient_dvd_of_dvd he_dvd
      have hmod1 : b ^ φ ≡ 1 [MOD p ^ e] := by
        obtain ⟨k, hk⟩ := htot_dvd
        rw [hk, pow_mul]
        simpa using (Nat.ModEq.pow_totient hcop).pow k
      have hmod_sum : ∑ i ∈ Finset.range n, b ^ (i * φ) ≡ n [MOD p ^ e] := by
        have hsum_congr : ∀ s : Finset ℕ,
            ∑ i ∈ s, b ^ (i * φ) ≡ ∑ _i ∈ s, 1 [MOD p ^ e] := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have ha_mod : b ^ (a * φ) ≡ 1 [MOD p ^ e] := by
              rw [mul_comm, pow_mul]
              simpa using hmod1.pow a
            exact ha_mod.add ih
        simpa using hsum_congr (Finset.range n)
      have h0_mod : n ≡ 0 [MOD p ^ e] := Nat.modEq_zero_iff_dvd.mpr he_dvd
      exact dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp (hmod_sum.trans h0_mod)) _

private lemma ofDigits_idxOf (b : ℕ) :
    ∀ (L : List ℕ), (∀ d ∈ L, d ≤ 1) → 1 ∈ L →
      ∃ t : ℕ, Nat.ofDigits b L = b ^ L.idxOf 1 * (1 + b * t)
  | [], _, h1 => by simp at h1
  | a :: L', hL, h1 => by
    by_cases ha : a = 1
    · subst ha
      simp only [List.idxOf_cons_self, pow_zero, one_mul, Nat.ofDigits_cons]
      exact ⟨Nat.ofDigits b L', rfl⟩
    · have ha0 : a = 0 := by
        have := hL a (List.mem_cons_self)
        omega
      have h1L' : 1 ∈ L' := by
        rcases List.mem_cons.mp h1 with h | h
        · exact absurd h.symm ha
        · exact h
      obtain ⟨t, ht⟩ := ofDigits_idxOf b L' (fun d hd => hL d (List.mem_cons_of_mem a hd)) h1L'
      have hidx : (a :: L').idxOf 1 = L'.idxOf 1 + 1 := by
        rw [List.idxOf_cons]
        have hbeq : (a == 1) = false := beq_false_of_ne ha
        simp [hbeq]
      rw [hidx, ha0, Nat.ofDigits_cons, ht, zero_add, pow_succ']
      exact ⟨t, by ring⟩

private lemma one_mem_digits_of_le_one {m : ℕ} (hm : 0 < m)
    (hle : ∀ d ∈ Nat.digits 10 m, d ≤ 1) : 1 ∈ Nat.digits 10 m := by
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hm)
  have hlast_ne : (Nat.digits 10 m).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hm)
  have hlast_le : (Nat.digits 10 m).getLast hne ≤ 1 := hle _ (List.getLast_mem hne)
  have hlast_eq : (Nat.digits 10 m).getLast hne = 1 := by omega
  rw [← hlast_eq]
  exact List.getLast_mem hne

private lemma a_mem (n : ℕ) (hn : 1 ≤ n) :
    0 < a n ∧ (∀ d ∈ Nat.digits 10 (a n), d ≤ 1) ∧
      ∀ b : ℕ, 2 ≤ b → n ∣ Nat.ofDigits b (Nat.digits 10 (a n)) := by
  obtain ⟨m, hm⟩ := exists_witness n hn
  have hne : ({m : ℕ | 0 < m ∧ (∀ d ∈ Nat.digits 10 m, d ≤ 1) ∧
      ∀ b : ℕ, 2 ≤ b → n ∣ Nat.ofDigits b (Nat.digits 10 m)}).Nonempty := ⟨m, hm⟩
  exact Nat.sInf_mem hne

private lemma maxExp_le_lowestOne (n : ℕ) (hn : 1 ≤ n) : maxExp n ≤ lowestOne (a n) := by
  obtain ⟨ha_pos, ha_le1, ha_dvd⟩ := a_mem n hn
  have h1 : 1 ∈ Nat.digits 10 (a n) := one_mem_digits_of_le_one ha_pos ha_le1
  refine Finset.sup_le fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  obtain ⟨t, ht⟩ := ofDigits_idxOf p (Nat.digits 10 (a n)) ha_le1 h1
  have hpe_dvd : p ^ n.factorization p ∣ p ^ lowestOne (a n) * (1 + p * t) := by
    dsimp only [lowestOne]
    rw [← ht]
    exact (Nat.ordProj_dvd n p).trans (ha_dvd p hp_ge2)
  have hcop : Nat.Coprime (p ^ n.factorization p) (1 + p * t) := by
    apply Nat.Coprime.pow_left
    rw [hp_prime.coprime_iff_not_dvd]
    intro hdvd
    have h1_dvd : p ∣ 1 := by
      have := Nat.dvd_sub hdvd (dvd_mul_right p t)
      simpa using this
    exact hp_prime.not_dvd_one h1_dvd
  have hpow_dvd : p ^ n.factorization p ∣ p ^ lowestOne (a n) :=
    hcop.dvd_of_dvd_mul_right hpe_dvd
  exact (Nat.pow_dvd_pow_iff_le_right hp_prime.one_lt).mp hpow_dvd

private lemma lowestOne_le_maxExp (n : ℕ) (hn : 1 ≤ n) : lowestOne (a n) ≤ maxExp n := by
  by_contra hlt
  have hgt : maxExp n < lowestOne (a n) := lt_of_not_ge hlt
  obtain ⟨ha_pos, ha_le1, ha_dvd⟩ := a_mem n hn
  have h1 : 1 ∈ Nat.digits 10 (a n) := one_mem_digits_of_le_one ha_pos ha_le1
  rcases hL : Nat.digits 10 (a n) with _ | ⟨d₀, L'⟩
  · simp [hL] at h1
  · have hd0_ne1 : d₀ ≠ 1 := by
      intro hd0
      subst hd0
      have hidx0 : lowestOne (a n) = 0 := by simp [lowestOne, hL]
      omega
    have hd0_zero : d₀ = 0 := by
      have := ha_le1 d₀ (by rw [hL]; exact List.mem_cons_self)
      omega
    have h1L' : 1 ∈ L' := by
      rw [hL] at h1
      rcases List.mem_cons.mp h1 with h | h
      · exact absurd h.symm hd0_ne1
      · exact h
    have hL'_le1 : ∀ d ∈ L', d ≤ 1 := fun d hd =>
      ha_le1 d (by rw [hL]; exact List.mem_cons_of_mem d₀ hd)
    have hL'_ne : L' ≠ [] := List.ne_nil_of_mem h1L'
    have hL'_last : L'.getLast hL'_ne ≠ 0 := by
      have hne : Nat.digits 10 (a n) ≠ [] := by rw [hL]; simp
      have hlast := Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt ha_pos)
      have hget : (Nat.digits 10 (a n)).getLast hne = L'.getLast hL'_ne := by
        simp only [hL]
        exact List.getLast_cons hL'_ne
      rw [← hget]
      exact hlast
    let m' := Nat.ofDigits 10 L'
    have hm'_digits : Nat.digits 10 m' = L' :=
      Nat.digits_ofDigits 10 (by decide) L'
        (fun d hd => lt_of_le_of_lt (hL'_le1 d hd) (by decide)) (fun _ => hL'_last)
    have ha_eq : a n = 10 * m' := by
      calc
        a n = Nat.ofDigits 10 (Nat.digits 10 (a n)) := (Nat.ofDigits_digits 10 (a n)).symm
        _ = Nat.ofDigits 10 (0 :: L') := by rw [hL, hd0_zero]
        _ = 10 * m' := by simp [m', Nat.ofDigits_cons]
    have hm'_pos : 0 < m' := by omega
    have hm'_lt : m' < a n := by omega
    have hm'_dvd : ∀ b : ℕ, 2 ≤ b → n ∣ Nat.ofDigits b (Nat.digits 10 m') := by
      intro b hb
      rw [hm'_digits]
      refine dvd_of_primeFactors_pow_dvd hn fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      have hprod_dvd : p ^ n.factorization p ∣ b * Nat.ofDigits b L' := by
        have hd := (Nat.ordProj_dvd n p).trans (ha_dvd b hb)
        rw [hL, hd0_zero, Nat.ofDigits_cons, zero_add] at hd
        exact hd
      by_cases hpb : p ∣ b
      · obtain ⟨t, ht⟩ := ofDigits_idxOf b L' hL'_le1 h1L'
        have hidx_L' : lowestOne (a n) = L'.idxOf 1 + 1 := by
          simp only [lowestOne, hL, List.idxOf_cons]
          have hbeq : (d₀ == 1) = false := beq_false_of_ne hd0_ne1
          simp [hbeq]
        have he_le : n.factorization p ≤ L'.idxOf 1 := by
          have := Finset.le_sup (f := fun q => n.factorization q) hp
          change n.factorization p ≤ maxExp n at this
          omega
        rw [ht]
        exact dvd_mul_of_dvd_left
          ((pow_dvd_pow_of_dvd hpb _).trans (pow_dvd_pow b he_le)) _
      · have hcop : Nat.Coprime (p ^ n.factorization p) b :=
          ((hp_prime.coprime_iff_not_dvd.mpr hpb)).pow_left _
        exact hcop.dvd_of_dvd_mul_left hprod_dvd
    have hm'_mem : m' ∈ {m : ℕ | 0 < m ∧ (∀ d ∈ Nat.digits 10 m, d ≤ 1) ∧
        ∀ b : ℕ, 2 ≤ b → n ∣ Nat.ofDigits b (Nat.digits 10 m)} := by
      refine ⟨hm'_pos, ?_, hm'_dvd⟩
      rw [hm'_digits]
      exact hL'_le1
    have hle_sInf : a n ≤ m' := Nat.sInf_le hm'_mem
    omega

end OMA.A329440Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329440.main := by
  intro n hn
  exact le_antisymm (OMA.A329440Proof.lowestOne_le_maxExp n hn)
    (OMA.A329440Proof.maxExp_le_lowestOne n hn)
