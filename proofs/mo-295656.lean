import OMAStatements.S_mo_295656

namespace OMA.S_mo_295656_Proof

private lemma two_mul_totient_le_of_even {n : ℕ} (heven : Even n) :
    2 * Nat.totient n ≤ n := by
  obtain ⟨k, rfl⟩ := heven
  have hsub : (Finset.range (k + k)).filter (Nat.Coprime (k + k)) ⊆
      (Finset.range (k + k)).filter (fun x => x % 2 = 1) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    by_contra hodd
    have hx2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    have hn2 : 2 ∣ k + k := ⟨k, by omega⟩
    have hdvd : 2 ∣ Nat.gcd (k + k) x := Nat.dvd_gcd hn2 hx2
    rw [hx.2.gcd_eq_one] at hdvd
    omega
  have hcard_odd : ((Finset.range (k + k)).filter (fun x => x % 2 = 1)).card = k := by
    have himg : (Finset.range (k + k)).filter (fun x => x % 2 = 1) =
        (Finset.range k).image (fun i => 2 * i + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hx, hmod⟩
        exact ⟨x / 2, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hle : Nat.totient (k + k) ≤ k := by
    rw [Nat.totient_eq_card_coprime]
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_odd)
  omega

private lemma exists_sq_of_odd_divisors_card {n : ℕ} (hn : 0 < n) (hodd : Odd n.divisors.card) :
    ∃ m : ℕ, n = m ^ 2 := by
  by_contra hnsq
  push Not at hnsq
  let S := n.divisors.filter (fun d => d * d < n)
  let T := n.divisors.filter (fun d => ¬ (d * d < n))
  have hpart : n.divisors.card = S.card + T.card :=
    (Finset.card_filter_add_card_filter_not (s := n.divisors) (p := fun d => d * d < n)).symm
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun d _ => n / d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, ?_⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 hn
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1.1
      have hlt : d < n / d := by nlinarith
      intro hlt2
      nlinarith
    · intro a ha b hb hab
      rw [Finset.mem_filter, Nat.mem_divisors] at ha hb
      have h1 : a * (n / a) = n := Nat.mul_div_cancel' ha.1.1
      have h2 : b * (n / b) = n := Nat.mul_div_cancel' hb.1.1
      have hpos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn ha.1.1) (Nat.pos_of_dvd_of_pos ha.1.1 hn)
      rw [hab] at h1
      exact Nat.eq_of_mul_eq_mul_right (hab ▸ hpos) (h1.trans h2.symm)
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 hn
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1.1
      have hne : d * d ≠ n := fun heq => hnsq d (by rw [sq]; exact heq.symm)
      have hgt : n < d * d := by omega
      have hlt : n / d < d := by nlinarith
      refine ⟨n / d, ?_, ?_⟩
      · rw [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, ?_⟩
        nlinarith
      · have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd.1.1) hdpos
        exact Nat.div_eq_of_eq_mul_left hqpos hmul.symm
  rw [hpart, hbij] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma totient_sq : ∀ m : ℕ, Nat.totient (m ^ 2) = m * Nat.totient m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    by_cases hm1 : m = 1
    · subst hm1; simp
    let p := m.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hm1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    let b := padicValNat p m
    have : Fact p.Prime := ⟨hp_prime⟩
    have hb1 : 1 ≤ b := one_le_padicValNat_of_dvd (by omega) hp_dvd
    have hpb_dvd : p ^ b ∣ m := pow_padicValNat_dvd
    let r := m / p ^ b
    have hm_eq : m = p ^ b * r := (Nat.mul_div_cancel' hpb_dvd).symm
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with hr0 | hpos
      · rw [hr0, mul_zero] at hm_eq; omega
      · exact hpos
    have hcop_pr : Nat.Coprime p r := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      have hsucc : p ^ (b + 1) ∣ m := by
        rw [hm_eq, pow_succ]
        exact mul_dvd_mul_left (p ^ b) hdvd
      have hle : b + 1 ≤ padicValNat p m :=
        (padicValNat_dvd_iff_le (p := p) (a := m) (n := b + 1) (by omega)).mp hsucc
      omega
    have hcop : Nat.Coprime (p ^ b) r := hcop_pr.pow_left b
    have hcop_sq : Nat.Coprime ((p ^ b) ^ 2) (r ^ 2) := (hcop.pow_left 2).pow_right 2
    have hr_lt : r < m := by
      have hpb_gt : 1 < p ^ b := one_lt_pow₀ hp_prime.one_lt (by omega)
      calc r = 1 * r := (one_mul r).symm
        _ < p ^ b * r := Nat.mul_lt_mul_of_pos_right hpb_gt hr_pos
        _ = m := hm_eq.symm
    have hppow : Nat.totient ((p ^ b) ^ 2) = p ^ b * Nat.totient (p ^ b) := by
      rw [← pow_mul, mul_comm b 2, Nat.totient_prime_pow hp_prime (by omega),
        Nat.totient_prime_pow hp_prime (by omega)]
      have hexp : 2 * b - 1 = b + (b - 1) := by omega
      rw [hexp, pow_add, mul_assoc]
    rw [hm_eq, mul_pow, Nat.totient_mul hcop_sq, Nat.totient_mul hcop, hppow, ih r hr_lt]
    ring

private lemma two_mul_add_one_le_prime_pow {p b : ℕ} (hp : 3 ≤ p) (hb : 1 ≤ b) :
    2 * b + 1 ≤ p ^ b ∧ (2 * b + 1 = p ^ b ↔ p = 3 ∧ b = 1) := by
  induction b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [zero_add, pow_one]
      exact ⟨by omega, ⟨fun h => ⟨by omega, trivial⟩, fun ⟨hp3, _⟩ => by omega⟩⟩
    | succ k' =>
      obtain ⟨hle, _⟩ := ih (by omega)
      have hstrict : 2 * (k' + 2) + 1 < p ^ (k' + 2) := by
        rw [pow_succ]
        have : 3 * (2 * (k' + 1) + 1) ≤ p ^ (k' + 1) * p := by
          calc 3 * (2 * (k' + 1) + 1) = (2 * (k' + 1) + 1) * 3 := by ring
            _ ≤ p ^ (k' + 1) * p := Nat.mul_le_mul hle hp
        omega
      refine ⟨le_of_lt hstrict, ⟨fun h => absurd h (ne_of_lt hstrict), ?_⟩⟩
      rintro ⟨_, h⟩
      omega

private lemma divisors_sq_le_odd :
    ∀ m : ℕ, 0 < m → Odd m →
      (m ^ 2).divisors.card ≤ m ∧ ((m ^ 2).divisors.card = m → m = 1 ∨ m = 3) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hodd
    by_cases hm1 : m = 1
    · subst hm1; decide
    · let p := m.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hm1
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp_odd : Odd p := by
        rcases hp_prime.eq_two_or_odd with h2 | h
        · exfalso
          rw [h2] at hp_dvd
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨t, ht⟩ := hp_dvd
          omega
        · exact Nat.odd_iff.mpr h
      have hp3 : 3 ≤ p := by
        have h2 := hp_prime.two_le
        obtain ⟨k, hk⟩ := hp_odd
        omega
      let b := padicValNat p m
      have : Fact p.Prime := ⟨hp_prime⟩
      have hb1 : 1 ≤ b := one_le_padicValNat_of_dvd (by omega) hp_dvd
      have hpb_dvd : p ^ b ∣ m := pow_padicValNat_dvd
      let r := m / p ^ b
      have hm_eq : m = p ^ b * r := (Nat.mul_div_cancel' hpb_dvd).symm
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with hr0 | hpos
        · rw [hr0, mul_zero] at hm_eq; omega
        · exact hpos
      have hcop_pr : Nat.Coprime p r := by
        rw [hp_prime.coprime_iff_not_dvd]
        intro hdvd
        have hsucc : p ^ (b + 1) ∣ m := by
          rw [hm_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ b) hdvd
        have hle : b + 1 ≤ padicValNat p m :=
          (padicValNat_dvd_iff_le (p := p) (a := m) (n := b + 1) (by omega)).mp hsucc
        omega
      have hcop : Nat.Coprime (p ^ b) r := hcop_pr.pow_left b
      have hcop_sq : Nat.Coprime ((p ^ b) ^ 2) (r ^ 2) := (hcop.pow_left 2).pow_right 2
      have hr_odd : Odd r := by
        rw [hm_eq] at hodd
        exact (Nat.odd_mul.mp hodd).2
      have hr_lt : r < m := by
        have hpb_gt : 1 < p ^ b := one_lt_pow₀ hp_prime.one_lt (by omega)
        calc r = 1 * r := (one_mul r).symm
          _ < p ^ b * r := Nat.mul_lt_mul_of_pos_right hpb_gt hr_pos
          _ = m := hm_eq.symm
      have hih := ih r hr_lt hr_pos hr_odd
      have hdiv_mul : (m ^ 2).divisors.card = (p ^ (2 * b)).divisors.card * (r ^ 2).divisors.card := by
        rw [hm_eq, mul_pow, ← pow_mul, mul_comm b 2]
        have hcop' : Nat.Coprime (p ^ (2 * b)) (r ^ 2) := by
          rw [mul_comm 2 b, pow_mul]; exact hcop_sq
        exact hcop'.card_divisors_mul
      have hdiv_ppow : (p ^ (2 * b)).divisors.card = 2 * b + 1 := by
        rw [Nat.divisors_prime_pow hp_prime, Finset.card_map, Finset.card_range]
      rw [hdiv_ppow] at hdiv_mul
      obtain ⟨hpb_le, hpb_eq⟩ := two_mul_add_one_le_prime_pow hp3 hb1
      have hle_total : (m ^ 2).divisors.card ≤ m := by
        rw [hdiv_mul, hm_eq]
        exact Nat.mul_le_mul hpb_le hih.1
      refine ⟨hle_total, ?_⟩
      intro heq
      rw [hdiv_mul, hm_eq] at heq
      have h1 : 2 * b + 1 = p ^ b := by
        by_contra hne
        have hlt : 2 * b + 1 < p ^ b := lt_of_le_of_ne hpb_le hne
        have hmul_lt : (2 * b + 1) * (r ^ 2).divisors.card < p ^ b * r :=
          calc (2 * b + 1) * (r ^ 2).divisors.card
              ≤ (2 * b + 1) * r := Nat.mul_le_mul_left _ hih.1
            _ < p ^ b * r := Nat.mul_lt_mul_of_pos_right hlt hr_pos
        omega
      have h2 : (r ^ 2).divisors.card = r := by
        rw [h1] at heq
        exact Nat.eq_of_mul_eq_mul_left (by positivity) heq
      obtain ⟨hp_eq3, hb_eq1⟩ := hpb_eq.mp h1
      rcases hih.2 h2 with hr1 | hr3
      · right
        rw [hm_eq, hp_eq3, hb_eq1, hr1]
        norm_num
      · exfalso
        rw [hp_eq3, hr3] at hcop_pr
        exact absurd hcop_pr (by decide)

theorem proof :
    {n : ℕ | 0 < n ∧ n + n.divisors.card = 2 * Nat.totient n} = {1, 9} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, heq⟩
    have hodd_n : Odd n := by
      rcases Nat.even_or_odd n with hev | hodd
      · exfalso
        have hle := two_mul_totient_le_of_even hev
        have hpos : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        omega
      · exact hodd
    have hodd_div : Odd n.divisors.card := by
      obtain ⟨k, hk⟩ := hodd_n
      rw [Nat.odd_iff]
      omega
    obtain ⟨m, rfl⟩ := exists_sq_of_odd_divisors_card hn hodd_div
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hn
      · exact h
    have hm_odd : Odd m := by
      rw [sq] at hodd_n
      exact (Nat.odd_mul.mp hodd_n).1
    rw [totient_sq] at heq
    have hdiv_pos : 0 < (m ^ 2).divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩
    have hm_lt : m < 2 * Nat.totient m := by
      have : m * m < m * (2 * Nat.totient m) := by
        rw [← sq]; linarith
      exact Nat.lt_of_mul_lt_mul_left this
    have hfactor : m * (2 * Nat.totient m - m) = (m ^ 2).divisors.card := by
      zify [le_of_lt hm_lt]
      zify at heq
      linarith
    have hm_le : m ≤ (m ^ 2).divisors.card := by
      rw [← hfactor]
      exact Nat.le_mul_of_pos_right m (by omega)
    obtain ⟨hcard_le, hcard_eq⟩ := divisors_sq_le_odd m hm_pos hm_odd
    have hm_eq : (m ^ 2).divisors.card = m := le_antisymm hcard_le hm_le
    rcases hcard_eq hm_eq with rfl | rfl
    · left; norm_num
    · right; norm_num
  · rintro (rfl | rfl) <;> decide

end OMA.S_mo_295656_Proof

theorem OMA.solution : type_of% @OMA.S_mo_295656.main := OMA.S_mo_295656_Proof.proof
