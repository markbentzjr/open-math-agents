import OMAStatements.S_oeis_a240542

/-! A240542, Conjecture 2: `a(n) - a(n-1)` is the number of middle divisors of `n`.

1. `a_diff`: `a(n) - a(n-1) = Σ_k (-1)^(k+1) [k ∣ n - k(k+1)/2]` over the columns of row `n`.
2. Odd columns `k` are the odd divisors `d` of `n` with `d² < 2n`; even columns `k = 2j` are the odd
   divisors `f = n/j` with `f² > 2n`.
3. `core`: with `n = 2^e m`, `m` odd, the odd divisors `d` with `d² < 2n` split into those with
   `n ≤ 2 (2^e d)²`, which correspond to the middle divisors `2^i d` (exactly one `i ≤ e` each),
   and the others, which correspond to the odd `f` with `f² > 2n` through `d ↦ m / d`. -/

namespace OMA.P_oeis_a240542

open OMA.S_oeis_a240542 Finset

lemma tri_ge (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith

/-- the columns of row `n` -/
abbrev S (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n)

lemma a_diff (m : ℕ) : a (m + 1) - a m =
    ∑ k ∈ S (m + 1), (-1 : ℤ) ^ (k + 1) * (if k ∣ m + 1 - k * (k + 1) / 2 then 1 else 0) := by
  have hS : (Icc 1 m).filter (fun k => k * (k + 1) / 2 ≤ m) =
      (S (m + 1)).filter (fun k => k * (k + 1) / 2 ≤ m) := by
    ext k
    simp only [mem_filter, mem_Icc]
    have := tri_ge k
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, by omega⟩, h3⟩
    · rintro ⟨⟨⟨h1, _⟩, _⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  unfold a
  rw [hS, sum_filter (p := fun k => k * (k + 1) / 2 ≤ m), ← sum_sub_distrib]
  refine sum_congr rfl (fun k hk => ?_)
  simp only [mem_filter, mem_Icc] at hk
  obtain ⟨⟨hk1, _⟩, hkt⟩ := hk
  unfold T
  by_cases hle : k * (k + 1) / 2 ≤ m
  · rw [if_pos hle]
    have e1 : m + 1 - k * (k + 1) / 2 = (m - k * (k + 1) / 2) + 1 := by omega
    rw [e1, Nat.succ_div]
    split_ifs <;> push_cast <;> ring
  · rw [if_neg hle]
    have e1 : m + 1 - k * (k + 1) / 2 = 0 := by omega
    rw [e1]
    simp

lemma tri_odd (r : ℕ) : (2 * r + 1) * (2 * r + 1 + 1) / 2 = (2 * r + 1) * (r + 1) := by
  rw [show (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

lemma tri_even (j : ℕ) : (2 * j) * (2 * j + 1) / 2 = j * (2 * j + 1) := by
  rw [show (2 * j) * (2 * j + 1) = 2 * (j * (2 * j + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- the odd columns with a jump are the odd divisors `d` with `d² < 2N` -/
lemma odd_part (N : ℕ) (hN : 0 < N) :
    ((S N).filter (fun k => Odd k)).filter (fun k => k ∣ N - k * (k + 1) / 2) =
      N.divisors.filter (fun d => Odd d ∧ d * d < 2 * N) := by
  ext k
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨⟨hk1, hkN⟩, ht⟩, hodd⟩, hdvd⟩
    obtain ⟨r, rfl⟩ := hodd
    rw [tri_odd] at ht hdvd
    have hdt : (2 * r + 1) ∣ (2 * r + 1) * (r + 1) := Dvd.intro _ rfl
    have hkd : (2 * r + 1) ∣ N := by
      have := Nat.dvd_add hdvd hdt
      rwa [Nat.sub_add_cancel ht] at this
    refine ⟨⟨hkd, hN.ne'⟩, ⟨r, rfl⟩, ?_⟩
    nlinarith
  · rintro ⟨⟨hkd, _⟩, hodd, hsq⟩
    obtain ⟨r, rfl⟩ := hodd
    obtain ⟨q, hq⟩ := hkd
    have hle : (2 * r + 1) * (r + 1) ≤ N := by
      have h1 : 2 * r + 1 < 2 * q := by nlinarith
      rw [hq]; exact Nat.mul_le_mul_left _ (by omega)
    have hkN : 2 * r + 1 ≤ N := by rw [hq]; exact Nat.le_mul_of_pos_right _ (by nlinarith)
    refine ⟨⟨⟨⟨by omega, hkN⟩, ?_⟩, ⟨r, rfl⟩⟩, ?_⟩
    · rw [tri_odd]; exact hle
    · rw [tri_odd]
      exact Nat.dvd_sub (⟨q, hq⟩ : (2 * r + 1) ∣ N) (Dvd.intro _ rfl)

/-- the even columns with a jump correspond to the odd divisors `f` with `2N < f²` -/
lemma even_part (N : ℕ) (hN : 0 < N) :
    (((S N).filter (fun k => ¬ Odd k)).filter (fun k => k ∣ N - k * (k + 1) / 2)).card =
      (N.divisors.filter (fun f => Odd f ∧ 2 * N < f * f)).card := by
  refine card_nbij' (fun k => N / (k / 2)) (fun f => 2 * (N / f)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [coe_filter, mem_filter, mem_Icc, Nat.mem_divisors, Set.mem_setOf_eq] at hk ⊢
    obtain ⟨⟨⟨⟨hk1, hkN⟩, ht⟩, hev⟩, hdvd⟩ := hk
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨j, rfl⟩ := hev
    rw [show j + j = 2 * j by ring] at ht hdvd ⊢
    rw [tri_even] at ht hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hNj : N = j * (2 * j + 2 * c + 1) := by
      have := Nat.sub_add_cancel ht; nlinarith
    have hj : 0 < j := by omega
    rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), hNj,
      Nat.mul_div_cancel_left _ hj]
    refine ⟨⟨Dvd.intro_left _ rfl, by positivity⟩, ⟨j + c, by ring⟩, ?_⟩
    nlinarith
  · intro f hf
    simp only [coe_filter, mem_filter, mem_Icc, Nat.mem_divisors, Set.mem_setOf_eq] at hf ⊢
    obtain ⟨⟨hfd, _⟩, ⟨r, rfl⟩, hsq⟩ := hf
    obtain ⟨j, hj⟩ := hfd
    have hfpos : 0 < 2 * r + 1 := by omega
    have hjf : N / (2 * r + 1) = j := by rw [hj, Nat.mul_div_cancel_left _ hfpos]
    rw [hjf]
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h] at hj; omega
      · exact h
    have hlt : 2 * j < 2 * r + 1 := by nlinarith
    refine ⟨⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hj]; nlinarith
    · rw [tri_even, hj]; nlinarith
    · rw [Nat.not_odd_iff_even]; exact ⟨j, by ring⟩
    · rw [tri_even]
      have hr : 2 * r + 1 = 2 * j + 1 + 2 * (r - j) := by omega
      refine ⟨r - j, ?_⟩
      rw [hj, hr]
      rw [show (2 * j + 1 + 2 * (r - j)) * j - j * (2 * j + 1) = j * (2 * (r - j)) by
        rw [Nat.mul_comm (2 * j + 1 + 2 * (r - j)) j, Nat.mul_add, Nat.add_sub_cancel_left]]
      ring
  · intro k hk
    simp only [coe_filter, mem_filter, mem_Icc, Set.mem_setOf_eq] at hk
    obtain ⟨⟨⟨⟨hk1, hkN⟩, ht⟩, hev⟩, hdvd⟩ := hk
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨j, rfl⟩ := hev
    rw [show j + j = 2 * j by ring] at ht hdvd ⊢
    rw [tri_even] at ht hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hNj : N = j * (2 * j + 2 * c + 1) := by
      have := Nat.sub_add_cancel ht; nlinarith
    have hj : 0 < j := by omega
    simp only
    rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), hNj,
      Nat.mul_div_cancel_left _ hj, Nat.mul_div_cancel _ (by omega)]
  · intro f hf
    simp only [coe_filter, mem_filter, Nat.mem_divisors, Set.mem_setOf_eq] at hf
    obtain ⟨⟨hfd, _⟩, _, _⟩ := hf
    obtain ⟨j, hj⟩ := hfd
    simp only
    have hf0 : 0 < f := by
      rcases Nat.eq_zero_or_pos f with h | h
      · rw [h] at hj; omega
      · exact h
    rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), hj, Nat.mul_div_cancel_left _ hf0,
      Nat.mul_div_cancel _ (by
        rcases Nat.eq_zero_or_pos j with h | h
        · rw [h] at hj; omega
        · exact h)]

/-- the 2-adic valuation separates `2^i d`, `d` odd -/
lemma two_pow_mul_inj {i j d d' : ℕ} (hd : Odd d) (hd' : Odd d') (h : 2 ^ i * d = 2 ^ j * d') :
    i = j ∧ d = d' := by
  have hv : ∀ (k e : ℕ), Odd e → padicValNat 2 (2 ^ k * e) = k := by
    intro k e he
    rw [padicValNat.mul (by positivity) (by rintro rfl; simp at he), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (fun h2 => by
        rcases he with ⟨t, rfl⟩; omega), add_zero]
  have hij : i = j := by rw [← hv i d hd, ← hv j d' hd', h]
  subst hij
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

lemma core (e M : ℕ) (hM : Odd M) :
    ((2 ^ e * M).divisors.filter (fun d => Odd d ∧ d * d < 2 * (2 ^ e * M))).card =
      ((2 ^ e * M).divisors.filter
          (fun δ => 2 ^ e * M ≤ 2 * (δ * δ) ∧ δ * δ < 2 * (2 ^ e * M))).card +
      ((2 ^ e * M).divisors.filter (fun f => Odd f ∧ 2 * (2 ^ e * M) < f * f)).card := by
  set X := 2 ^ e with hX
  set N := X * M with hNdef
  have hX0 : 0 < X := by positivity
  have hM0 : 0 < M := hM.pos
  have hN0 : 0 < N := by positivity
  -- odd divisors of `N` are the divisors of `M`
  have hoddiv : ∀ d, Odd d → (d ∣ N ↔ d ∣ M) := by
    intro d hd
    constructor
    · intro h
      exact (Nat.Coprime.pow_right e (Nat.coprime_two_right.mpr hd)).dvd_of_dvd_mul_left
        (by rw [hNdef] at h; exact h)
    · intro h; exact Dvd.dvd.mul_left h X
  -- the three sets, in terms of divisors of `M`
  set Os := M.divisors.filter (fun d => d * d < 2 * N) with hOs
  set F := M.divisors.filter (fun f => 2 * N < f * f) with hF
  have hOs_eq : N.divisors.filter (fun d => Odd d ∧ d * d < 2 * N) = Os := by
    ext d; simp only [mem_filter, Nat.mem_divisors, hOs]
    constructor
    · rintro ⟨⟨hd, _⟩, ho, hs⟩; exact ⟨⟨(hoddiv d ho).1 hd, hM0.ne'⟩, hs⟩
    · rintro ⟨⟨hd, _⟩, hs⟩
      have ho : Odd d := hM.of_dvd_nat hd
      exact ⟨⟨(hoddiv d ho).2 hd, hN0.ne'⟩, ho, hs⟩
  have hF_eq : N.divisors.filter (fun f => Odd f ∧ 2 * N < f * f) = F := by
    ext d; simp only [mem_filter, Nat.mem_divisors, hF]
    constructor
    · rintro ⟨⟨hd, _⟩, ho, hs⟩; exact ⟨⟨(hoddiv d ho).1 hd, hM0.ne'⟩, hs⟩
    · rintro ⟨⟨hd, _⟩, hs⟩
      have ho : Odd d := hM.of_dvd_nat hd
      exact ⟨⟨(hoddiv d ho).2 hd, hN0.ne'⟩, ho, hs⟩
  rw [hOs_eq, hF_eq]
  -- split `Os` according to `N ≤ 2 (X d)²`
  rw [← card_filter_add_card_filter_not (s := Os) (fun d => N ≤ 2 * ((X * d) * (X * d)))]
  set P := Os.filter (fun d => N ≤ 2 * ((X * d) * (X * d))) with hP
  set Q := Os.filter (fun d => ¬ N ≤ 2 * ((X * d) * (X * d))) with hQ
  -- `Q` and `F` correspond through `d ↦ M / d`
  have hQF : Q.card = F.card := by
    have key : ∀ d f, d * f = M → (¬ N ≤ 2 * ((X * d) * (X * d)) ↔ 2 * N < f * f) := by
      intro d f hdf
      have hd0 : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · rw [h] at hdf; omega
        · exact h
      have hf0 : 0 < f := by
        rcases Nat.eq_zero_or_pos f with h | h
        · rw [h] at hdf; omega
        · exact h
      rw [not_le, hNdef, ← hdf]
      have hXd : 0 < X * d := Nat.mul_pos hX0 hd0
      have e1 : 2 * (X * d * (X * d)) = (X * d) * (2 * X * d) := by ring
      have e2 : X * (d * f) = (X * d) * f := by ring
      have e3 : 2 * (X * d * f) = f * (2 * X * d) := by ring
      rw [e1, e2, e3, Nat.mul_lt_mul_left hXd, Nat.mul_lt_mul_left hf0]
    refine card_nbij' (fun d => M / d) (fun f => M / f) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [coe_filter, mem_filter, Nat.mem_divisors, hQ, hOs, hF, Set.mem_setOf_eq] at hd ⊢
      obtain ⟨⟨⟨hdM, _⟩, _⟩, hn⟩ := hd
      refine ⟨⟨Nat.div_dvd_of_dvd hdM, hM0.ne'⟩, ?_⟩
      exact (key d (M / d) (Nat.mul_div_cancel' hdM)).1 hn
    · intro f hf
      simp only [coe_filter, mem_filter, Nat.mem_divisors, hF, hQ, hOs, Set.mem_setOf_eq] at hf ⊢
      obtain ⟨⟨hfM, _⟩, hs⟩ := hf
      have hdf : M / f * f = M := Nat.div_mul_cancel hfM
      have hn := (key (M / f) f hdf).2 hs
      refine ⟨⟨⟨Nat.div_dvd_of_dvd hfM, hM0.ne'⟩, ?_⟩, hn⟩
      rw [not_le] at hn
      have hXX : 1 ≤ X * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have : M / f * (M / f) ≤ 2 * (X * (M / f) * (X * (M / f))) := by
        have := Nat.mul_le_mul_right (M / f * (M / f)) hXX
        nlinarith
      omega
    · intro d hd
      simp only [coe_filter, mem_filter, Nat.mem_divisors, hQ, hOs, Set.mem_setOf_eq] at hd
      exact Nat.div_div_self hd.1.1.1 hM0.ne'
    · intro f hf
      simp only [coe_filter, mem_filter, Nat.mem_divisors, hF, Set.mem_setOf_eq] at hf
      exact Nat.div_div_self hf.1.1 hM0.ne'
  -- `P` and the middle divisors correspond through the pairs `(i, d)`
  set MD := N.divisors.filter (fun δ => N ≤ 2 * (δ * δ) ∧ δ * δ < 2 * N) with hMD
  set G := (range (e + 1) ×ˢ M.divisors).filter
    (fun x => N ≤ 2 * ((2 ^ x.1 * x.2) * (2 ^ x.1 * x.2)) ∧ (2 ^ x.1 * x.2) * (2 ^ x.1 * x.2) < 2 * N)
    with hG
  have hGMD : G.card = MD.card := by
    refine card_bij (fun x _ => 2 ^ x.1 * x.2) ?_ ?_ ?_
    · intro x hx
      simp only [hG, mem_filter, mem_product, mem_range, Nat.mem_divisors] at hx
      simp only [hMD, mem_filter, Nat.mem_divisors]
      obtain ⟨⟨hi, hdM, _⟩, h1, h2⟩ := hx
      refine ⟨⟨?_, hN0.ne'⟩, h1, h2⟩
      exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega)) hdM
    · intro x hx y hy hxy
      simp only [hG, mem_filter, mem_product, mem_range, Nat.mem_divisors] at hx hy
      have := two_pow_mul_inj (hM.of_dvd_nat hx.1.2.1) (hM.of_dvd_nat hy.1.2.1) hxy
      exact Prod.ext this.1 this.2
    · intro δ hδ
      simp only [hMD, mem_filter, Nat.mem_divisors] at hδ
      obtain ⟨⟨hδN, _⟩, h1, h2⟩ := hδ
      obtain ⟨y, z, hy, hz, hyz⟩ := Nat.dvd_mul.mp hδN
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
      refine ⟨(i, z), ?_, hyz⟩
      simp only [hG, mem_filter, mem_product, mem_range, Nat.mem_divisors]
      rw [hyz]
      exact ⟨⟨by omega, hz, hM0.ne'⟩, h1, h2⟩
  have hGP : G.card = P.card := by
    refine card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x hx
      simp only [hG, mem_filter, mem_product, mem_range, Nat.mem_divisors] at hx
      simp only [hP, hOs, mem_filter, Nat.mem_divisors]
      obtain ⟨⟨hi, hdM, _⟩, h1, h2⟩ := hx
      have hpow : 2 ^ x.1 ≤ X := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp1 : 1 ≤ 2 ^ x.1 := Nat.one_le_two_pow
      refine ⟨⟨⟨hdM, hM0.ne'⟩, ?_⟩, ?_⟩
      · have h1 : x.2 ≤ 2 ^ x.1 * x.2 := Nat.le_mul_of_pos_left x.2 (by positivity)
        have : x.2 * x.2 ≤ (2 ^ x.1 * x.2) * (2 ^ x.1 * x.2) := Nat.mul_le_mul h1 h1
        omega
      · have h1 : 2 ^ x.1 * x.2 ≤ X * x.2 := Nat.mul_le_mul_right x.2 hpow
        have : (2 ^ x.1 * x.2) * (2 ^ x.1 * x.2) ≤ (X * x.2) * (X * x.2) := Nat.mul_le_mul h1 h1
        omega
    · intro x hx y hy hxy
      simp only [hG, mem_filter, mem_product, mem_range, Nat.mem_divisors] at hx hy
      obtain ⟨⟨hi, _, _⟩, hx1, hx2⟩ := hx
      obtain ⟨⟨hj, _, _⟩, hy1, hy2⟩ := hy
      refine Prod.ext ?_ hxy
      rw [hxy] at hx1 hx2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have hp : 2 * 2 ^ x.1 ≤ 2 ^ y.1 := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
        have h1 := Nat.mul_le_mul_right y.2 hp
        have : 4 * ((2 ^ x.1 * y.2) * (2 ^ x.1 * y.2)) ≤ (2 ^ y.1 * y.2) * (2 ^ y.1 * y.2) := by
          calc 4 * ((2 ^ x.1 * y.2) * (2 ^ x.1 * y.2))
              = (2 * 2 ^ x.1 * y.2) * (2 * 2 ^ x.1 * y.2) := by ring
            _ ≤ _ := Nat.mul_le_mul h1 h1
        omega
      · have hp : 2 * 2 ^ y.1 ≤ 2 ^ x.1 := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
        have h1 := Nat.mul_le_mul_right y.2 hp
        have : 4 * ((2 ^ y.1 * y.2) * (2 ^ y.1 * y.2)) ≤ (2 ^ x.1 * y.2) * (2 ^ x.1 * y.2) := by
          calc 4 * ((2 ^ y.1 * y.2) * (2 ^ y.1 * y.2))
              = (2 * 2 ^ y.1 * y.2) * (2 * 2 ^ y.1 * y.2) := by ring
            _ ≤ _ := Nat.mul_le_mul h1 h1
        omega
    · intro d hd
      simp only [hP, hOs, mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨⟨hdM, _⟩, hs⟩, hbig⟩ := hd
      have hex : ∃ i, N ≤ 2 * ((2 ^ i * d) * (2 ^ i * d)) := ⟨e, by rw [← hX]; exact hbig⟩
      classical
      let i0 := Nat.find hex
      have hi0 : N ≤ 2 * ((2 ^ i0 * d) * (2 ^ i0 * d)) := Nat.find_spec hex
      have hi0e : i0 ≤ e := Nat.find_min' hex (by rw [← hX]; exact hbig)
      have hlt : (2 ^ i0 * d) * (2 ^ i0 * d) < 2 * N := by
        rcases Nat.eq_zero_or_pos i0 with h0 | hpos
        · rw [h0, pow_zero, one_mul]; exact hs
        · obtain ⟨i', hi'⟩ : ∃ i', i0 = i' + 1 := ⟨i0 - 1, by omega⟩
          have hmin : ¬ N ≤ 2 * ((2 ^ i' * d) * (2 ^ i' * d)) :=
            Nat.find_min hex (by omega)
          rw [hi', pow_succ]
          nlinarith
      refine ⟨(i0, d), ?_, rfl⟩
      simp only [hG, mem_filter, mem_product, mem_range, Nat.mem_divisors]
      exact ⟨⟨by omega, hdM, hM0.ne'⟩, hi0, hlt⟩
  rw [hQF, ← hGP, hGMD]

end OMA.P_oeis_a240542

open OMA.P_oeis_a240542 in
theorem OMA.solution : type_of% @OMA.S_oeis_a240542.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, a_diff]
  set N := m + 1 with hNdef
  have hN : 0 < N := by omega
  rw [← Finset.sum_filter_add_sum_filter_not (S N) (fun k => Odd k)]
  have hodd : ∑ k ∈ (S N).filter (fun k => Odd k),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ N - k * (k + 1) / 2 then 1 else 0) =
      ((N.divisors.filter (fun d => Odd d ∧ d * d < 2 * N)).card : ℤ) := by
    rw [← odd_part N hN, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have ho : Odd k := (Finset.mem_filter.mp hk).2
    rw [Even.neg_one_pow (by rcases ho with ⟨r, rfl⟩; exact ⟨r + 1, by ring⟩), one_mul]
  have heven : ∑ k ∈ (S N).filter (fun k => ¬ Odd k),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ N - k * (k + 1) / 2 then 1 else 0) =
      -((N.divisors.filter (fun f => Odd f ∧ 2 * N < f * f)).card : ℤ) := by
    rw [← even_part N hN, Finset.card_filter]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have he : ¬ Odd k := (Finset.mem_filter.mp hk).2
    rw [Nat.not_odd_iff_even] at he
    rw [Odd.neg_one_pow (by rcases he with ⟨r, rfl⟩; exact ⟨r, by ring⟩)]
    split_ifs <;> simp
  rw [hodd, heven]
  -- the middle divisors, with the square roots removed
  have hmd : OMA.S_oeis_a240542.md N = (N.divisors.filter (fun δ => N ≤ 2 * (δ * δ) ∧ δ * δ < 2 * N)).card := by
    unfold OMA.S_oeis_a240542.md
    congr 1
    refine Finset.filter_congr (fun d _ => ?_)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [Real.sqrt_le_iff, Real.lt_sqrt hd0]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩
      refine ⟨?_, ?_⟩
      · have : (N : ℝ) ≤ 2 * ((d : ℝ) * d) := by nlinarith
        exact_mod_cast this
      · have : ((d : ℝ) * d) < 2 * (N : ℝ) := by nlinarith
        exact_mod_cast this
    · rintro ⟨h1, h2⟩
      have h1' : (N : ℝ) ≤ 2 * ((d : ℝ) * d) := by exact_mod_cast h1
      have h2' : ((d : ℝ) * d) < 2 * (N : ℝ) := by exact_mod_cast h2
      refine ⟨⟨hd0, by nlinarith⟩, by nlinarith⟩
  rw [hmd]
  obtain ⟨e, M, hM, hNe⟩ := Nat.exists_eq_two_pow_mul_odd hN.ne'
  rw [hNe]
  have := core e M hM
  rw [this]
  push_cast
  ring
