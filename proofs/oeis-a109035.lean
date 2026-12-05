import OMAStatements.S_oeis_a109035

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace A109035Proof

open OMA.S_oeis_a109035

/-! ### Part 1: Greedy square decomposition -/

def greedySq : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let s := Nat.sqrt (r + 1)
    s * s :: greedySq (r + 1 - s * s)
termination_by r => r
decreasing_by
  have h1 : 1 ≤ Nat.sqrt (r + 1) := Nat.le_sqrt.mpr (by omega)
  have h2 : 1 ≤ Nat.sqrt (r + 1) * Nat.sqrt (r + 1) := Nat.mul_le_mul h1 h1
  omega

private lemma greedySq_sum : ∀ r : ℕ, (greedySq r).sum = r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => simp [greedySq]
    | succ r =>
      rw [greedySq]
      simp only [List.sum_cons]
      set s := Nat.sqrt (r + 1)
      have hs_le : s * s ≤ r + 1 := Nat.sqrt_le (r + 1)
      have h1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
      have h2 : 1 ≤ s * s := Nat.mul_le_mul h1 h1
      have hlt : r + 1 - s * s < r + 1 := by omega
      rw [ih _ hlt]
      omega

private lemma greedySq_pos : ∀ r : ℕ, ∀ x ∈ greedySq r, 0 < x := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => simp [greedySq]
    | succ r =>
      intro x hx
      rw [greedySq] at hx
      simp only [List.mem_cons] at hx
      set s := Nat.sqrt (r + 1)
      have h1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
      have h2 : 1 ≤ s * s := Nat.mul_le_mul h1 h1
      rcases hx with rfl | hx'
      · omega
      · exact ih _ (by omega) x hx'

private lemma greedySq_isSquare : ∀ r : ℕ, ∀ x ∈ greedySq r, IsSquare x := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => simp [greedySq]
    | succ r =>
      intro x hx
      rw [greedySq] at hx
      simp only [List.mem_cons] at hx
      set s := Nat.sqrt (r + 1)
      have h1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
      have h2 : 1 ≤ s * s := Nat.mul_le_mul h1 h1
      rcases hx with rfl | hx'
      · exact ⟨s, rfl⟩
      · exact ih _ (by omega) x hx'

private lemma not_isSquare_between {s x : ℕ} (h1 : s * s < x) (h2 : x < (s + 1) * (s + 1)) :
    ¬ IsSquare x := by
  rintro ⟨k, rfl⟩
  have hk1 : s < k := by
    by_contra h
    push Not at h
    have : k * k ≤ s * s := Nat.mul_le_mul h h
    omega
  have hk2 : k < s + 1 := by
    by_contra h
    push Not at h
    have : (s + 1) * (s + 1) ≤ k * k := Nat.mul_le_mul h h
    omega
  omega

private lemma multiset_le_cons_cases {α : Type*} [DecidableEq α] {x : α} {s M : Multiset α}
    (h : s ≤ x ::ₘ M) : s ≤ M ∨ ∃ u ≤ M, s = x ::ₘ u := by
  by_cases hx : x ∈ s
  · right
    refine ⟨s.erase x, ?_, (Multiset.cons_erase hx).symm⟩
    have h1 : x ::ₘ s.erase x ≤ x ::ₘ M := by rwa [Multiset.cons_erase hx]
    exact (Multiset.cons_le_cons_iff x).mp h1
  · left
    rw [Multiset.le_iff_count] at h ⊢
    intro a
    have ha := h a
    by_cases hax : a = x
    · subst hax
      rw [Multiset.count_eq_zero.mpr hx]
      exact Nat.zero_le _
    · rwa [Multiset.count_cons_of_ne hax] at ha

private lemma multiset_sum_le_of_le {u v : Multiset ℕ} (h : u ≤ v) : u.sum ≤ v.sum := by
  obtain ⟨w, rfl⟩ := le_iff_exists_add.mp h
  simp

private lemma greedySq_absIrred :
    ∀ r : ℕ, ∀ u : Multiset ℕ, u ≤ (greedySq r : Multiset ℕ) → 2 ≤ u.card → ¬ IsSquare u.sum := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      intro u hu hcard
      simp only [greedySq, Multiset.coe_nil, Multiset.le_zero] at hu
      subst hu
      simp at hcard
    | succ r =>
      intro u hu hcard
      rw [greedySq] at hu
      set s := Nat.sqrt (r + 1)
      have hu_cons : u ≤ (s * s) ::ₘ (greedySq (r + 1 - s * s) : Multiset ℕ) := hu
      have hs_le : s * s ≤ r + 1 := Nat.sqrt_le (r + 1)
      have hs_lt : r + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (r + 1)
      have h1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
      have h2 : 1 ≤ s * s := Nat.mul_le_mul h1 h1
      have hrem_lt : r + 1 - s * s < r + 1 := by omega
      rcases multiset_le_cons_cases hu_cons with hu' | ⟨v, hv_le, rfl⟩
      · exact ih _ hrem_lt u hu' hcard
      · have hv_card : 1 ≤ v.card := by simp at hcard; omega
        obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < v.card)
        have hy_mem : y ∈ greedySq (r + 1 - s * s) :=
          Multiset.mem_coe.mp (Multiset.mem_of_le hv_le hy)
        have hy_pos : 0 < y := greedySq_pos _ y hy_mem
        have hv_pos : 0 < v.sum := by
          obtain ⟨w, hw⟩ := Multiset.exists_cons_of_mem hy
          rw [hw, Multiset.sum_cons]
          omega
        have hv_sum_le : v.sum ≤ r + 1 - s * s := by
          have := multiset_sum_le_of_le hv_le
          rwa [Multiset.sum_coe, greedySq_sum] at this
        rw [Multiset.sum_cons]
        exact not_isSquare_between (s := s) (by omega) (by omega)

/-! ### Part 2: Scaling greedySq by p^2 -/

def scaledGreedy (p q : ℕ) : Multiset ℕ :=
  (greedySq q : Multiset ℕ).map (fun x => p * p * x)

private lemma multiset_sum_map_mul (c : ℕ) (v : Multiset ℕ) :
    (v.map (fun x => c * x)).sum = c * v.sum := by
  induction v using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih, mul_add]

private lemma scaledGreedy_sum (p q : ℕ) : (scaledGreedy p q).sum = p * p * q := by
  unfold scaledGreedy
  rw [multiset_sum_map_mul, Multiset.sum_coe, greedySq_sum]

private lemma scaledGreedy_pos {p q : ℕ} (hp : 0 < p) : ∀ x ∈ scaledGreedy p q, 0 < x := by
  intro x hx
  unfold scaledGreedy at hx
  rw [Multiset.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy_pos := greedySq_pos q y (Multiset.mem_coe.mp hy)
  positivity

private lemma scaledGreedy_isSquare (p q : ℕ) : ∀ x ∈ scaledGreedy p q, IsSquare x := by
  intro x hx
  unfold scaledGreedy at hx
  rw [Multiset.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := greedySq_isSquare q y (Multiset.mem_coe.mp hy)
  exact ⟨p * k, by ring⟩

private lemma scaledGreedy_dvd_sum {p q : ℕ} {u : Multiset ℕ} (hu : u ≤ scaledGreedy p q) :
    p * p ∣ u.sum := by
  have hall : ∀ x ∈ u, p * p ∣ x := by
    intro x hx
    have hx' := Multiset.mem_of_le hu hx
    unfold scaledGreedy at hx'
    rw [Multiset.mem_map] at hx'
    obtain ⟨y, _, rfl⟩ := hx'
    exact dvd_mul_right _ _
  exact Multiset.dvd_sum hall

private lemma multiset_le_map_exists {α β : Type*} {f : α → β} :
    ∀ {M : Multiset α} {u : Multiset β}, u ≤ M.map f → ∃ v ≤ M, u = v.map f := by
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    intro u hu
    simp only [Multiset.map_zero, Multiset.le_zero] at hu
    exact ⟨0, le_rfl, by simp [hu]⟩
  | cons a M ih =>
    intro u hu
    classical
    rw [Multiset.map_cons] at hu
    rcases multiset_le_cons_cases hu with hu' | ⟨u', hu', rfl⟩
    · obtain ⟨v, hv, rfl⟩ := ih hu'
      exact ⟨v, hv.trans (Multiset.le_cons_self M a), rfl⟩
    · obtain ⟨v, hv, rfl⟩ := ih hu'
      exact ⟨a ::ₘ v, (Multiset.cons_le_cons_iff a).mpr hv, by rw [Multiset.map_cons]⟩

private lemma scaledGreedy_absIrred {p q : ℕ} (hp : p.Prime) :
    ∀ u ≤ scaledGreedy p q, 2 ≤ u.card → ¬ IsSquare u.sum := by
  intro u hu hcard
  obtain ⟨v, hv_le, rfl⟩ := multiset_le_map_exists hu
  rw [Multiset.card_map] at hcard
  rintro ⟨w, hw⟩
  rw [multiset_sum_map_mul] at hw
  have hpdvd : p ∣ w := by
    have h1 : p ∣ w * w := ⟨p * v.sum, by linarith⟩
    exact hp.dvd_mul.mp h1 |>.elim id id
  obtain ⟨w', rfl⟩ := hpdvd
  have hp2_pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hv_sq : v.sum = w' * w' := by
    have : p * p * v.sum = p * p * (w' * w') := by linarith
    exact Nat.eq_of_mul_eq_mul_left hp2_pos this
  exact greedySq_absIrred q v hv_le hcard ⟨w', hv_sq⟩

/-! ### Part 3: Main combinatorial irreducibility theorem for a^2 :: b^2 :: scaledGreedy p q -/

private def mkPartition {n a b p q : ℕ} (hp : p.Prime) (hb : 0 < b) (ha : 0 < a)
    (hsum : a * a + b * b + p * p * q = n) : Nat.Partition n where
  parts := (a * a) ::ₘ (b * b) ::ₘ scaledGreedy p q
  parts_pos := by
    intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact Nat.mul_pos ha ha
    · exact Nat.mul_pos hb hb
    · exact scaledGreedy_pos hp.pos x hx
  parts_sum := by
    simp only [Multiset.sum_cons, scaledGreedy_sum]
    omega

private lemma mkPartition_absIrred {n a b p q : ℕ} (hnsq : ¬ IsSquare n) (hp : p.Prime)
    (hndvd : ¬ p * p ∣ (n - Nat.sqrt n * Nat.sqrt n))
    (hb : 0 < b) (hba : b < a)
    (hsum : a * a + b * b + p * p * q = n)
    (hrem_b : p * p * q < 2 * b + 1)
    (hrem_m : p * p * q + 1 < 2 * Nat.sqrt n) :
    AbsolutelyIrreducible (mkPartition hp hb (by omega) hsum) := by
  set m := Nat.sqrt n
  set d := n - m * m
  have hm_le : m * m ≤ n := Nat.sqrt_le n
  have hm_lt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
  have hd_pos : 0 < d := by
    by_contra h
    have : n = m * m := by omega
    exact hnsq ⟨m, this⟩
  have hm_pos : 1 ≤ m := by omega
  constructor
  · intro x hx
    simp only [mkPartition, Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
    · exact scaledGreedy_isSquare p q x hx
  · intro s hs hcard
    simp only [mkPartition] at hs
    rcases multiset_le_cons_cases hs with hs1 | ⟨s1, hs1, rfl⟩
    · rcases multiset_le_cons_cases hs1 with hs2 | ⟨u, hu, rfl⟩
      · exact scaledGreedy_absIrred hp s hs2 hcard
      · have hu_card : 1 ≤ u.card := by simp at hcard; omega
        obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < u.card)
        have hy_pos : 0 < y := scaledGreedy_pos hp.pos y (Multiset.mem_of_le hu hy)
        have hu_pos : 0 < u.sum := by
          obtain ⟨w, hw⟩ := Multiset.exists_cons_of_mem hy
          rw [hw, Multiset.sum_cons]; omega
        have hu_le : u.sum ≤ p * p * q := by
          have := multiset_sum_le_of_le hu
          rwa [scaledGreedy_sum] at this
        rw [Multiset.sum_cons]
        exact not_isSquare_between (s := b) (by omega) (by nlinarith)
    · rcases multiset_le_cons_cases hs1 with hs2 | ⟨u, hu, rfl⟩
      · have hs1_card : 1 ≤ s1.card := by simp at hcard; omega
        obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s1.card)
        have hy_pos : 0 < y := scaledGreedy_pos hp.pos y (Multiset.mem_of_le hs2 hy)
        have hs1_pos : 0 < s1.sum := by
          obtain ⟨w, hw⟩ := Multiset.exists_cons_of_mem hy
          rw [hw, Multiset.sum_cons]; omega
        have hs1_le : s1.sum ≤ p * p * q := by
          have := multiset_sum_le_of_le hs2
          rwa [scaledGreedy_sum] at this
        rw [Multiset.sum_cons]
        exact not_isSquare_between (s := a) (by omega) (by nlinarith)
      · obtain ⟨v, hv_eq⟩ := le_iff_exists_add.mp hu
        have hv_le : v ≤ scaledGreedy p q := by rw [hv_eq]; exact le_add_left le_rfl
        have hsum_uv : u.sum + v.sum = p * p * q := by
          have := congrArg Multiset.sum hv_eq
          simp only [Multiset.sum_add, scaledGreedy_sum] at this
          omega
        have hv_le_rem : v.sum ≤ p * p * q := by omega
        have hS_eq : ((a * a) ::ₘ (b * b) ::ₘ u).sum + v.sum = n := by
          simp only [Multiset.sum_cons]
          omega
        rintro ⟨w, hw⟩
        have hw_lt : w < m + 1 := by
          by_contra h
          push Not at h
          have : (m + 1) * (m + 1) ≤ w * w := Nat.mul_le_mul h h
          omega
        have hm1_lt : (m - 1) * (m - 1) < w * w := by
          have h2m : 1 ≤ 2 * m := by omega
          have hsq_diff : (m - 1) * (m - 1) + (2 * m - 1) = m * m := by
            zify [hm_pos, h2m]
            ring
          omega
        have hw_gt : m - 1 < w := by
          by_contra h
          push Not at h
          have : w * w ≤ (m - 1) * (m - 1) := Nat.mul_le_mul h h
          omega
        have hw_eq : w = m := by omega
        subst hw_eq
        have hv_eq_d : v.sum = d := by omega
        have hdvd : p * p ∣ d := by
          rw [← hv_eq_d]
          exact scaledGreedy_dvd_sum hv_le
        exact hndvd hdvd

/-! ### Part 4: Distinctness of partitions from top two parts -/

private lemma eq_top_two_of_parts_eq {a₁ b₁ a₂ b₂ : ℕ} {T₁ T₂ : Multiset ℕ}
    (hb₁ : b₁ < a₁) (hb₂ : b₂ < a₂)
    (hT₁ : ∀ z ∈ T₁, z < b₁ * b₁) (hT₂ : ∀ z ∈ T₂, z < b₂ * b₂)
    (heq : (a₁ * a₁) ::ₘ (b₁ * b₁) ::ₘ T₁ = (a₂ * a₂) ::ₘ (b₂ * b₂) ::ₘ T₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha₁_le : a₁ * a₁ ≤ a₂ * a₂ := by
    have hmem : a₁ * a₁ ∈ (a₂ * a₂) ::ₘ (b₂ * b₂) ::ₘ T₂ := by
      rw [← heq]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons] at hmem
    rcases hmem with h | h | h
    · exact le_of_eq h
    · exact le_of_lt (by rw [h]; exact Nat.mul_lt_mul'' hb₂ hb₂)
    · have := hT₂ _ h
      have : b₂ * b₂ < a₂ * a₂ := Nat.mul_lt_mul'' hb₂ hb₂
      omega
  have ha₂_le : a₂ * a₂ ≤ a₁ * a₁ := by
    have hmem : a₂ * a₂ ∈ (a₁ * a₁) ::ₘ (b₁ * b₁) ::ₘ T₁ := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons] at hmem
    rcases hmem with h | h | h
    · exact le_of_eq h
    · exact le_of_lt (by rw [h]; exact Nat.mul_lt_mul'' hb₁ hb₁)
    · have := hT₁ _ h
      have : b₁ * b₁ < a₁ * a₁ := Nat.mul_lt_mul'' hb₁ hb₁
      omega
  have ha_sq : a₁ * a₁ = a₂ * a₂ := le_antisymm ha₁_le ha₂_le
  have ha_eq : a₁ = a₂ := by nlinarith
  subst ha_eq
  have heq2 : (b₁ * b₁) ::ₘ T₁ = (b₂ * b₂) ::ₘ T₂ := (Multiset.cons_inj_right (a₁ * a₁)).mp heq
  have hb₁_le : b₁ * b₁ ≤ b₂ * b₂ := by
    have hmem : b₁ * b₁ ∈ (b₂ * b₂) ::ₘ T₂ := by
      rw [← heq2]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons] at hmem
    rcases hmem with h | h
    · exact le_of_eq h
    · exact le_of_lt (hT₂ _ h)
  have hb₂_le : b₂ * b₂ ≤ b₁ * b₁ := by
    have hmem : b₂ * b₂ ∈ (b₁ * b₁) ::ₘ T₁ := by
      rw [heq2]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons] at hmem
    rcases hmem with h | h
    · exact le_of_eq h
    · exact le_of_lt (hT₁ _ h)
  have hb_sq : b₁ * b₁ = b₂ * b₂ := le_antisymm hb₁_le hb₂_le
  exact ⟨rfl, by nlinarith⟩

/-! ### Part 5: Small odd prime not dividing D (via Bertrand's postulate) -/

private lemma exists_odd_prime_not_dvd {D r : ℕ} (hD : 0 < D) (hr : D < 2 ^ (r * r / 2)) :
    ∃ p, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ D ∧ p ≤ 2 ^ (r + 1) := by
  have hex : ∀ i : Fin r, ∃ p, p.Prime ∧ 2 ^ (i.1 + 1) < p ∧ p ≤ 2 ^ (i.1 + 2) := by
    intro i
    have hge : 2 ^ (i.1 + 1) ≠ 0 := by positivity
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (i.1 + 1)) hge
    refine ⟨p, hp, hlt, ?_⟩
    have : 2 * 2 ^ (i.1 + 1) = 2 ^ (i.1 + 2) := by ring
    omega
  choose f hf_prime hf_gt hf_le using hex
  by_contra hall
  push Not at hall
  have hdvd : ∀ i : Fin r, f i ∣ D := by
    intro i
    by_contra hnd
    have h3 : 3 ≤ f i := by
      have : 2 ≤ 2 ^ (i.1 + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (i.1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := hf_gt i
      omega
    have hle : f i ≤ 2 ^ (r + 1) := by
      calc f i ≤ 2 ^ (i.1 + 2) := hf_le i
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact absurd hle (not_le.mpr (hall (f i) (hf_prime i) h3 hnd))
  have hstrict : StrictMono f := by
    intro i j hij
    have h1 : i.1 + 2 ≤ j.1 + 1 := by omega
    calc f i ≤ 2 ^ (i.1 + 2) := hf_le i
      _ ≤ 2 ^ (j.1 + 1) := Nat.pow_le_pow_right (by norm_num) h1
      _ < f j := hf_gt j
  have hprod_dvd : (∏ i : Fin r, f i) ∣ D := by
    have haux : ∀ s : Finset (Fin r), (∏ i ∈ s, f i) ∣ D := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hdvd a) ih
        exact Nat.Coprime.prod_right (fun j hj =>
          (Nat.coprime_primes (hf_prime a) (hf_prime j)).mpr
            (fun h => ha (hstrict.injective h ▸ hj)))
    exact haux Finset.univ
  have hprod_le : ∏ i : Fin r, f i ≤ D := Nat.le_of_dvd hD hprod_dvd
  have hprod_ge : 2 ^ (∑ i : Fin r, (i.1 + 1)) ≤ ∏ i : Fin r, f i := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun i _ => le_of_lt (hf_gt i))
  have hsum_ge : r * r / 2 ≤ ∑ i : Fin r, (i.1 + 1) := by
    have hsum : 2 * ∑ i : Fin r, (i.1 + 1) = r * (r + 1) := by
      clear * -
      induction r with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        linarith
    have : r * r ≤ r * (r + 1) := Nat.mul_le_mul_left r (Nat.le_succ r)
    omega
  have h2pow : 2 ^ (r * r / 2) ≤ 2 ^ (∑ i : Fin r, (i.1 + 1)) :=
    Nat.pow_le_pow_right (by norm_num) hsum_ge
  omega

private lemma exists_small_odd_prime {n d : ℕ} (hn : (2 ^ 200) ^ 10 ≤ n) (hd : 0 < d) (hdn : d < n) :
    ∃ p, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ n ∧ ¬ p ∣ d ∧ p ^ 20 ≤ n := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  set L := Nat.log 2 n
  have hL_ge : 2000 ≤ L := by
    have hpow : (2 ^ 200) ^ 10 = 2 ^ (200 * 10) := (pow_mul 2 200 10).symm
    have hlog : Nat.log 2 (2 ^ (200 * 10)) ≤ Nat.log 2 n := Nat.log_mono_right (hpow ▸ hn)
    rw [Nat.log_pow (by norm_num)] at hlog
    omega
  have h2L_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
  have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set r := Nat.sqrt (4 * L) + 3
  have hr_sq : 4 * L < (r - 2) * (r - 2) := by
    have : r - 2 = Nat.sqrt (4 * L) + 1 := by omega
    rw [this]
    exact Nat.lt_succ_sqrt (4 * L)
  have hD_lt : n * d < 2 ^ (r * r / 2) := by
    have hnd : n * d < 2 ^ (2 * L + 2) := by
      calc n * d < n * n := Nat.mul_lt_mul_of_pos_left hdn hn_pos
        _ < 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_lt_mul'' hn_lt hn_lt
        _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; congr 1; omega
    have hexp : 2 * L + 2 ≤ r * r / 2 := by
      have hr2 : 2 ≤ r := by omega
      have hrr : (r - 2) * (r - 2) + 4 * r = r * r + 4 := by
        zify [hr2]
        ring
      omega
    exact lt_of_lt_of_le hnd (Nat.pow_le_pow_right (by norm_num) hexp)
  obtain ⟨p, hp, hp3, hndvd, hple⟩ := exists_odd_prime_not_dvd (Nat.mul_pos hn_pos hd) hD_lt
  have hpn : ¬ p ∣ n := fun h => hndvd (dvd_mul_of_dvd_left h d)
  have hpd : ¬ p ∣ d := fun h => hndvd (dvd_mul_of_dvd_right h n)
  have hp20 : p ^ 20 ≤ n := by
    have hs_le : Nat.sqrt (4 * L) * Nat.sqrt (4 * L) ≤ 4 * L := Nat.sqrt_le (4 * L)
    have h20r : 20 * (r + 1) ≤ L := by
      have hsq : (20 * Nat.sqrt (4 * L)) ^ 2 ≤ (L - 80) ^ 2 := by
        have h1 : (20 * Nat.sqrt (4 * L)) ^ 2 = 400 * (Nat.sqrt (4 * L) * Nat.sqrt (4 * L)) := by
          ring
        rw [h1]
        have h2 : 400 * (Nat.sqrt (4 * L) * Nat.sqrt (4 * L)) ≤ 1600 * L := by linarith
        have h3 : 1600 * L ≤ (L - 80) ^ 2 := by
          have : 80 ≤ L := by omega
          zify [this]
          nlinarith
        exact le_trans h2 h3
      have hlin : 20 * Nat.sqrt (4 * L) ≤ L - 80 := by
        by_contra h
        push Not at h
        have : (L - 80) ^ 2 < (20 * Nat.sqrt (4 * L)) ^ 2 := by nlinarith
        omega
      omega
    calc p ^ 20 ≤ (2 ^ (r + 1)) ^ 20 := Nat.pow_le_pow_left hple 20
      _ = 2 ^ (20 * (r + 1)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h20r
      _ ≤ n := h2L_le
  exact ⟨p, hp, hp3, hpn, hpd, hp20⟩

/-! ### Part 6: Solving x^2 + y^2 ≡ n [MOD p^2] for odd prime p ∤ n -/

private lemma exists_two_squares_mod_p {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = (n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let f : ZMod p → ZMod p := fun a => a ^ 2
  let S : Finset (ZMod p) := Finset.univ.image f
  let T : Finset (ZMod p) := S.image (fun u => (n : ZMod p) - u)
  have hS_card : p + 1 ≤ 2 * S.card := by
    have hfib : (Finset.univ : Finset (ZMod p)).card =
        ∑ u ∈ S, (Finset.univ.filter (fun a : ZMod p => f a = u)).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := f)]
      intro a _
      exact Finset.mem_image_of_mem f (Finset.mem_univ a)
    rw [Finset.card_univ, ZMod.card] at hfib
    have h0_mem : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [f]⟩
    have h0_fib : (Finset.univ.filter (fun a : ZMod p => f a = 0)).card = 1 := by
      have hsub : Finset.univ.filter (fun a : ZMod p => f a = 0) = {0} := by
        ext a
        simp [f]
      rw [hsub, Finset.card_singleton]
    have hne_fib : ∀ u ∈ S, u ≠ 0 →
        (Finset.univ.filter (fun a : ZMod p => f a = u)).card ≤ 2 := by
      intro u hu _
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hu
      have hsub : Finset.univ.filter (fun a : ZMod p => f a = f b) ⊆ {b, -b} := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at ha
        have hfac : (a - b) * (a + b) = 0 := by linear_combination ha
        rcases mul_eq_zero.mp hfac with h1 | h2
        · simp [sub_eq_zero.mp h1]
        · simp [eq_neg_of_add_eq_zero_left h2]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le b {-b}).trans (by simp))
    have hsum_le : ∑ u ∈ S, (Finset.univ.filter (fun a : ZMod p => f a = u)).card ≤
        1 + 2 * (S.erase 0).card := by
      rw [← Finset.add_sum_erase _ _ h0_mem, h0_fib]
      have hle2 : ∑ u ∈ S.erase 0, (Finset.univ.filter (fun a : ZMod p => f a = u)).card ≤
          ∑ _u ∈ S.erase 0, 2 := by
        apply Finset.sum_le_sum
        intro u hu
        exact hne_fib u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
      simp only [Finset.sum_const, smul_eq_mul] at hle2
      omega
    have herase : (S.erase 0).card + 1 = S.card := Finset.card_erase_add_one h0_mem
    omega
  have hT_card : T.card = S.card := by
    apply Finset.card_image_of_injective
    intro u v huv
    exact sub_right_inj.mp huv
  have hnot_disj : ¬ Disjoint S T := by
    intro hdisj
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle : (S ∪ T).card ≤ (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, ZMod.card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨u, huS, huT⟩ := hnot_disj
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huS
  obtain ⟨v, hvS, huv⟩ := Finset.mem_image.mp huT
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hvS
  refine ⟨a, b, ?_⟩
  change f a + f b = (n : ZMod p)
  linear_combination -huv

private lemma exists_two_squares_mod_p2 {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpn : ¬ p ∣ n) :
    ∃ x y : ℕ, x < p * p ∧ y < p * p ∧ (x * x + y * y) % (p * p) = n % (p * p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := exists_two_squares_mod_p hp n
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hab
    have : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp hab.symm
    exact hpn this
  have hex_nz : ∃ a' b' : ZMod p, a' ^ 2 + b' ^ 2 = (n : ZMod p) ∧ a' ≠ 0 := by
    rcases hab_ne with ha | hb
    · exact ⟨a, b, hab, ha⟩
    · exact ⟨b, a, by rw [add_comm]; exact hab, hb⟩
  obtain ⟨a', b', hab', ha'_ne⟩ := hex_nz
  let a0 : ℕ := a'.val
  let b0 : ℕ := b'.val
  have ha0_lt : a0 < p := a'.val_lt
  have hb0_lt : b0 < p := b'.val_lt
  have ha0_cast : (a0 : ZMod p) = a' := ZMod.natCast_zmod_val a'
  have hb0_cast : (b0 : ZMod p) = b' := ZMod.natCast_zmod_val b'
  have hmod_p : (((n : ℤ) - (a0 : ℤ) ^ 2 - (b0 : ℤ) ^ 2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ha0_cast, hb0_cast]
    linear_combination -hab'
  have hp_dvd : (p : ℤ) ∣ ((n : ℤ) - (a0 : ℤ) ^ 2 - (b0 : ℤ) ^ 2) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod_p
  obtain ⟨c, hc⟩ := hp_dvd
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have h2a_ne : (2 : ZMod p) * a' ≠ 0 := mul_ne_zero h2_ne ha'_ne
  let u_z : ZMod p := (c : ZMod p) * ((2 : ZMod p) * a')⁻¹
  let u : ℕ := u_z.val
  have hu_lt : u < p := u_z.val_lt
  have hu_cast : (u : ZMod p) = u_z := ZMod.natCast_zmod_val u_z
  let x : ℕ := a0 + u * p
  let y : ℕ := b0
  have hx_lt : x < p * p := by
    change a0 + u * p < p * p
    have hu1 : u + 1 ≤ p := hu_lt
    nlinarith
  have hy_lt : y < p * p := by
    change b0 < p * p
    nlinarith
  have hcu : ((c - 2 * (a0 : ℤ) * (u : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ha0_cast, hu_cast]
    simp only [u_z]
    have hmul : (2 : ZMod p) * a' * ((c : ZMod p) * ((2 : ZMod p) * a')⁻¹) = (c : ZMod p) := by
      rw [mul_left_comm, mul_inv_cancel₀ h2a_ne, mul_one]
    linear_combination -hmul
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcu
  have hp2_dvd : ((p * p : ℕ) : ℤ) ∣ ((n : ℤ) - ((x * x + y * y : ℕ) : ℤ)) := by
    refine ⟨k - (u : ℤ) ^ 2, ?_⟩
    have hx_eq : (x : ℤ) = (a0 : ℤ) + (u : ℤ) * (p : ℤ) := by push_cast [x]; rfl
    have hy_eq : (y : ℤ) = (b0 : ℤ) := rfl
    push_cast
    rw [hx_eq, hy_eq]
    linear_combination hc + (p : ℤ) * hk
  have hmod_eq : (x * x + y * y) % (p * p) = n % (p * p) := by
    have h1 : ((x * x + y * y : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD ((p * p : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr hp2_dvd
    have h2 : (x * x + y * y) ≡ n [MOD (p * p)] := Int.natCast_modEq_iff.mp h1
    exact h2
  exact ⟨x, y, hx_lt, hy_lt, hmod_eq⟩

/-! ### Part 7: Stepping construction of K distinct absolutely irreducible partitions -/

private lemma exists_crossing {f : ℕ → ℕ} {lo hi n : ℕ}
    (hlohi : lo < hi) (hlo : f lo ≤ n) (hhi : n < f hi) :
    ∃ k, lo ≤ k ∧ k < hi ∧ f k ≤ n ∧ n < f (k + 1) := by
  classical
  have hex : ∃ m, lo < m ∧ n < f m := ⟨hi, hlohi, hhi⟩
  let m := Nat.find hex
  have hm : lo < m ∧ n < f m := Nat.find_spec hex
  have hm_le : m ≤ hi := Nat.find_min' hex ⟨hlohi, hhi⟩
  refine ⟨m - 1, by omega, by omega, ?_, ?_⟩
  · by_cases h1 : m - 1 = lo
    · rwa [h1]
    · have hlt : m - 1 < m := by omega
      have hgt : lo < m - 1 := by omega
      have hmin := Nat.find_min hex hlt
      push Not at hmin
      exact hmin hgt
  · have : m - 1 + 1 = m := by omega
    rw [this]
    exact hm.2

private lemma exists_step_pair {n p x y K j : ℕ} (hp3 : 3 ≤ p) (hj : j < K)
    (hx : x < p * p) (hy : y < p * p)
    (hmod : (x * x + y * y) % (p * p) = n % (p * p))
    (hbig : (4000000 * (K + 10) ^ 2) ^ 5 ≤ n)
    (hp20 : p ^ 20 ≤ n) :
    ∃ a b q : ℕ,
      0 < b ∧ b < a ∧
      a * a + b * b + p * p * q = n ∧
      p * p * q < 2 * b + 1 ∧
      p * p * q + 1 < 2 * Nat.sqrt n ∧
      p * p * q < b * b ∧
      K ≤ 2 * (Nat.sqrt (n / 2) / (p * p) - 2) ∧
      a + b = (2 * (Nat.sqrt (n / 2) / (p * p) - 2) - j) * (p * p) + x + y := by
  set p2 := p * p
  have hp2_ge : 9 ≤ p2 := Nat.mul_le_mul hp3 hp3
  have hp2_pos : 0 < p2 := by omega
  set s0 := Nat.sqrt (n / 2)
  set m := Nat.sqrt n
  have hpoly : 4000000 * (K + 10) ^ 2 * p ^ 16 ≤ n := by
    have hpow : (4000000 * (K + 10) ^ 2 * p ^ 16) ^ 5 ≤ n ^ 5 := by
      calc (4000000 * (K + 10) ^ 2 * p ^ 16) ^ 5
          = (4000000 * (K + 10) ^ 2) ^ 5 * (p ^ 20) ^ 4 := by ring
        _ ≤ n * n ^ 4 := Nat.mul_le_mul hbig (Nat.pow_le_pow_left hp20 4)
        _ = n ^ 5 := by ring
    by_contra h
    push Not at h
    have : n ^ 5 < (4000000 * (K + 10) ^ 2 * p ^ 16) ^ 5 := Nat.pow_lt_pow_left h (by norm_num)
    omega
  have hn_ge : 400000000 ^ 5 ≤ n := by
    have h1 : 400000000 ≤ 4000000 * (K + 10) ^ 2 := by
      calc 400000000 = 4000000 * 10 ^ 2 := by norm_num
        _ ≤ 4000000 * (K + 10) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    exact le_trans (Nat.pow_le_pow_left h1 5) hbig
  have hs0_le : s0 * s0 ≤ n / 2 := Nat.sqrt_le (n / 2)
  have hs0_lt : n / 2 < (s0 + 1) * (s0 + 1) := Nat.lt_succ_sqrt (n / 2)
  have hs0_big : 10000 ≤ s0 := by
    rw [Nat.le_sqrt]
    omega
  have hs0_sq_ge : n / 4 ≤ s0 * s0 := by
    have hdiv : 2 * (n / 4) ≤ n / 2 := by omega
    nlinarith only [hdiv, hs0_lt, hs0_big]
  have hs0_ge_main : 1000 * (K + 10) * p ^ 8 ≤ s0 := by
    have hsq : (1000 * (K + 10) * p ^ 8) ^ 2 ≤ s0 * s0 := by
      have h1 : 4 * (1000 * (K + 10) * p ^ 8) ^ 2 = 4000000 * (K + 10) ^ 2 * p ^ 16 := by ring
      omega
    by_contra h
    push Not at h
    have : s0 * s0 < (1000 * (K + 10) * p ^ 8) ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul'' h h
    omega
  have hp8_eq : p ^ 8 = p2 ^ 4 := by simp [p2]; ring
  have hs0_ge_p2 : 1000 * (K + 10) * p2 ^ 4 ≤ s0 := by rwa [← hp8_eq]
  have hs0_le_m : s0 ≤ m := Nat.sqrt_le_sqrt (Nat.div_le_self n 2)
  set t := s0 / p2 - 2
  have hs0_div : 1000 * (K + 10) * p2 ^ 3 ≤ s0 / p2 := by
    rw [Nat.le_div_iff_mul_le hp2_pos]
    calc 1000 * (K + 10) * p2 ^ 3 * p2 = 1000 * (K + 10) * p2 ^ 4 := by ring
      _ ≤ s0 := hs0_ge_p2
  have hp2_3_ge : 1 ≤ p2 ^ 3 := Nat.one_le_pow 3 p2 hp2_pos
  have hs0_div_ge2 : 2 ≤ s0 / p2 := by
    have h1 : 2 ≤ 1000 * (K + 10) * p2 ^ 3 := by
      calc 2 ≤ 1000 * 10 * 1 := by norm_num
        _ ≤ 1000 * (K + 10) * p2 ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hp2_3_ge
    omega
  have ht_mul_le : (t + 2) * p2 ≤ s0 := by
    have h1 : t + 2 = s0 / p2 := by omega
    rw [h1]
    exact Nat.div_mul_le_self s0 p2
  have ht_mul_gt : s0 < (t + 3) * p2 := by
    have h1 : t + 3 = s0 / p2 + 1 := by omega
    rw [h1]
    have hdm := Nat.div_add_mod s0 p2
    have hml := Nat.mod_lt s0 hp2_pos
    nlinarith only [hdm, hml]
  set sq := Nat.sqrt ((K + 7) * s0 / p2)
  set k_cap := sq + 2
  have hsq_le : sq * sq ≤ (K + 7) * s0 / p2 := Nat.sqrt_le _
  have hsq_mul : sq * sq * p2 ≤ (K + 7) * s0 := (Nat.le_div_iff_mul_le hp2_pos).mp hsq_le
  have h4sq : 4 * p2 * p2 * sq ≤ s0 / 2 := by
    have hsq2 : (4 * p2 * p2 * sq) ^ 2 ≤ (s0 / 2) ^ 2 := by
      have hA : (4 * p2 * p2 * sq) ^ 2 = 16 * p2 ^ 3 * (sq * sq * p2) := by ring
      rw [hA]
      have hB : 16 * p2 ^ 3 * (sq * sq * p2) ≤ 16 * p2 ^ 3 * ((K + 7) * s0) :=
        Nat.mul_le_mul_left _ hsq_mul
      have hp2_34 : p2 ^ 3 ≤ p2 ^ 4 := by
        calc p2 ^ 3 = p2 ^ 3 * 1 := by ring
          _ ≤ p2 ^ 3 * p2 := Nat.mul_le_mul_left _ (by omega)
          _ = p2 ^ 4 := by ring
      have hC : 16 * p2 ^ 3 * (K + 7) * 5 ≤ s0 := by
        calc 16 * p2 ^ 3 * (K + 7) * 5
            = 80 * (K + 7) * p2 ^ 3 := by ring
          _ ≤ 1000 * (K + 10) * p2 ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 1000 * (K + 10) * p2 ^ 4 := Nat.mul_le_mul_left _ hp2_34
          _ ≤ s0 := hs0_ge_p2
      have hs0_half : s0 ≤ 2 * (s0 / 2) + 1 := by omega
      have hs0_sq5 : s0 * s0 ≤ 5 * (s0 / 2) ^ 2 := by nlinarith only [hs0_half, hs0_big]
      have hD : 16 * p2 ^ 3 * ((K + 7) * s0) ≤ (s0 / 2) ^ 2 := by
        have hCs : 16 * p2 ^ 3 * (K + 7) * 5 * s0 ≤ s0 * s0 := Nat.mul_le_mul_right s0 hC
        have hCs2 : 5 * (16 * p2 ^ 3 * ((K + 7) * s0)) ≤ 5 * (s0 / 2) ^ 2 := by
          have : 5 * (16 * p2 ^ 3 * ((K + 7) * s0)) = 16 * p2 ^ 3 * (K + 7) * 5 * s0 := by ring
          omega
        omega
      exact le_trans hB hD
    by_contra h
    push Not at h
    have : (s0 / 2) ^ 2 < (4 * p2 * p2 * sq) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    omega
  have hrem_bound : 2 * p2 * p2 * (2 * k_cap + K + 2) < s0 := by
    have hK_part : 2 * p2 * p2 * (K + 6) ≤ s0 / 4 := by
      have hp2_24 : p2 ^ 2 ≤ p2 ^ 4 := by
        calc p2 ^ 2 = p2 ^ 2 * 1 := by ring
          _ ≤ p2 ^ 2 * p2 ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 p2 hp2_pos)
          _ = p2 ^ 4 := by ring
      have h4K : 4 * (2 * p2 * p2 * (K + 6)) ≤ s0 := by
        calc 4 * (2 * p2 * p2 * (K + 6))
            = 8 * (K + 6) * p2 ^ 2 := by ring
          _ ≤ 1000 * (K + 10) * p2 ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 1000 * (K + 10) * p2 ^ 4 := Nat.mul_le_mul_left _ hp2_24
          _ ≤ s0 := hs0_ge_p2
      omega
    have hsplit : 2 * p2 * p2 * (2 * k_cap + K + 2) = 4 * p2 * p2 * sq + 2 * p2 * p2 * (K + 6) := by
      simp only [k_cap]; ring
    omega
  have hk_small : (k_cap + K + 5) * p2 ≤ s0 / 2 := by
    have h1 : k_cap * p2 ≤ s0 / 4 := by
      have h1a : 4 * (k_cap * p2) ≤ 2 * p2 * p2 * (2 * k_cap + K + 2) := by
        calc 4 * (k_cap * p2) = 2 * 1 * p2 * (2 * k_cap) := by ring
          _ ≤ 2 * p2 * p2 * (2 * k_cap + K + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) (by omega)
      omega
    have h2 : (K + 5) * p2 ≤ s0 / 4 := by
      have hp2_14 : p2 ≤ p2 ^ 4 := by
        calc p2 = p2 * 1 := by ring
          _ ≤ p2 * p2 ^ 3 := Nat.mul_le_mul_left _ hp2_3_ge
          _ = p2 ^ 4 := by ring
      have h4K : 4 * ((K + 5) * p2) ≤ s0 := by
        calc 4 * ((K + 5) * p2)
            = 4 * (K + 5) * p2 := by ring
          _ ≤ 1000 * (K + 10) * p2 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 1000 * (K + 10) * p2 ^ 4 := Nat.mul_le_mul_left _ hp2_14
          _ ≤ s0 := hs0_ge_p2
      omega
    have hadd : (k_cap + K + 5) * p2 = k_cap * p2 + (K + 5) * p2 := by ring
    omega
  have hk_le_t : k_cap + K + 1 ≤ t := by
    have hle : (k_cap + K + 3) * p2 ≤ (k_cap + K + 5) * p2 := Nat.mul_le_mul_right p2 (by omega)
    have : (k_cap + K + 3) * p2 < (t + 3) * p2 := by omega
    have := lt_of_mul_lt_mul_right this (Nat.zero_le p2)
    omega
  let fa : ℕ → ℕ := fun k => (t + k) * p2 + x
  let fb : ℕ → ℕ := fun k => (t - j - k) * p2 + y
  let G : ℕ → ℕ := fun k => fa k * fa k + fb k * fb k
  have hG1_le : G 1 ≤ n := by
    have ha1_lt : fa 1 < s0 := by
      change (t + 1) * p2 + x < s0
      have : (t + 1) * p2 + p2 = (t + 2) * p2 := by ring
      omega
    have hb1_lt : fb 1 < s0 := by
      have hsub : (t - j - 1) * p2 + p2 ≤ (t + 2) * p2 := by
        have : (t - j - 1) + 1 ≤ t + 2 := by omega
        calc (t - j - 1) * p2 + p2 = (t - j - 1 + 1) * p2 := by ring
          _ ≤ (t + 2) * p2 := Nat.mul_le_mul_right p2 this
      change (t - j - 1) * p2 + y < s0
      omega
    have hlt2 : G 1 < 2 * (s0 * s0) := by
      change fa 1 * fa 1 + fb 1 * fb 1 < 2 * (s0 * s0)
      have ha2 : fa 1 * fa 1 < s0 * s0 := Nat.mul_lt_mul'' ha1_lt ha1_lt
      have hb2 : fb 1 * fb 1 < s0 * s0 := Nat.mul_lt_mul'' hb1_lt hb1_lt
      omega
    omega
  have hn_sub_G1 : n - G 1 ≤ 2 * (K + 7) * p2 * s0 := by
    have ha1_lt : fa 1 < s0 := by
      change (t + 1) * p2 + x < s0
      have : (t + 1) * p2 + p2 = (t + 2) * p2 := by ring
      omega
    have hb1_lt : fb 1 < s0 := by
      have hsub : (t - j - 1) * p2 + p2 ≤ (t + 2) * p2 := by
        calc (t - j - 1) * p2 + p2 = (t - j - 1 + 1) * p2 := by ring
          _ ≤ (t + 2) * p2 := Nat.mul_le_mul_right p2 (by omega)
      change (t - j - 1) * p2 + y < s0
      omega
    have ha1_gap : s0 - fa 1 ≤ 2 * p2 := by
      have : (t + 1) * p2 ≤ fa 1 := by change (t + 1) * p2 ≤ (t + 1) * p2 + x; omega
      have : (t + 3) * p2 = (t + 1) * p2 + 2 * p2 := by ring
      omega
    have hb1_gap : s0 - fb 1 ≤ (K + 4) * p2 := by
      have h1 : t - j - 1 + (j + 4) = t + 3 := by omega
      have h2 : (t - j - 1) * p2 + (j + 4) * p2 = (t + 3) * p2 := by rw [← add_mul, h1]
      have h3 : (t - j - 1) * p2 ≤ fb 1 := by change (t - j - 1) * p2 ≤ (t - j - 1) * p2 + y; omega
      have h4 : (j + 4) * p2 ≤ (K + 4) * p2 := Nat.mul_le_mul_right p2 (by omega)
      omega
    have hsq_a : s0 * s0 - fa 1 * fa 1 ≤ 4 * p2 * s0 := by
      have hdiff : s0 * s0 - fa 1 * fa 1 = (s0 - fa 1) * (s0 + fa 1) := by
        zify [le_of_lt ha1_lt, Nat.mul_le_mul (le_of_lt ha1_lt) (le_of_lt ha1_lt)]
        ring
      rw [hdiff]
      calc (s0 - fa 1) * (s0 + fa 1) ≤ (2 * p2) * (2 * s0) := Nat.mul_le_mul ha1_gap (by omega)
        _ = 4 * p2 * s0 := by ring
    have hsq_b : s0 * s0 - fb 1 * fb 1 ≤ 2 * (K + 4) * p2 * s0 := by
      have hdiff : s0 * s0 - fb 1 * fb 1 = (s0 - fb 1) * (s0 + fb 1) := by
        zify [le_of_lt hb1_lt, Nat.mul_le_mul (le_of_lt hb1_lt) (le_of_lt hb1_lt)]
        ring
      rw [hdiff]
      calc (s0 - fb 1) * (s0 + fb 1) ≤ ((K + 4) * p2) * (2 * s0) := Nat.mul_le_mul hb1_gap (by omega)
        _ = 2 * (K + 4) * p2 * s0 := by ring
    have hn_le : n ≤ 2 * (s0 * s0) + 4 * s0 + 3 := by
      have hdiv2 : n ≤ 2 * (n / 2) + 1 := by omega
      nlinarith only [hdiv2, hs0_lt]
    have h4s0 : 4 * s0 + 3 ≤ p2 * s0 := by nlinarith only [hp2_ge, hs0_big]
    have hfa_le : fa 1 * fa 1 ≤ s0 * s0 := Nat.mul_le_mul (le_of_lt ha1_lt) (le_of_lt ha1_lt)
    have hfb_le : fb 1 * fb 1 ≤ s0 * s0 := Nat.mul_le_mul (le_of_lt hb1_lt) (le_of_lt hb1_lt)
    change n - (fa 1 * fa 1 + fb 1 * fb 1) ≤ 2 * (K + 7) * p2 * s0
    have hsplit : 2 * (s0 * s0) - (fa 1 * fa 1 + fb 1 * fb 1) =
        (s0 * s0 - fa 1 * fa 1) + (s0 * s0 - fb 1 * fb 1) := by omega
    have hlin : (4 * p2 * s0) + (2 * (K + 4) * p2 * s0) + p2 * s0 + p2 * s0 = 2 * (K + 7) * p2 * s0 := by
      ring
    omega
  have hGcap_gt : n < G k_cap := by
    set u := (k_cap - 1) * p2
    have ha_cap : fa k_cap = fa 1 + u := by
      change (t + k_cap) * p2 + x = (t + 1) * p2 + x + (k_cap - 1) * p2
      have hk1 : 1 ≤ k_cap := by omega
      zify [hk1]; ring
    have hb_cap : fb k_cap + u = fb 1 := by
      change (t - j - k_cap) * p2 + y + (k_cap - 1) * p2 = (t - j - 1) * p2 + y
      have h0 : j ≤ t := by omega
      have h1 : k_cap ≤ t - j := by omega
      have h2 : 1 ≤ k_cap := by omega
      have h3 : 1 ≤ t - j := by omega
      zify [h0, h1, h2, h3]; ring
    have hab1 : fb 1 < fa 1 := by
      change (t - j - 1) * p2 + y < (t + 1) * p2 + x
      have hsub : (t - j - 1) * p2 + p2 ≤ (t + 1) * p2 := by
        calc (t - j - 1) * p2 + p2 = (t - j - 1 + 1) * p2 := by ring
          _ ≤ (t + 1) * p2 := Nat.mul_le_mul_right p2 (by omega)
      omega
    have hG_diff : G 1 + 2 * u * u ≤ G k_cap := by
      change fa 1 * fa 1 + fb 1 * fb 1 + 2 * u * u ≤ fa k_cap * fa k_cap + fb k_cap * fb k_cap
      zify
      have h1 : (fa k_cap : ℤ) = (fa 1 : ℤ) + (u : ℤ) := by exact_mod_cast ha_cap
      have h2 : (fb k_cap : ℤ) = (fb 1 : ℤ) - (u : ℤ) := by
        linarith [show (fb k_cap : ℤ) + (u : ℤ) = (fb 1 : ℤ) by exact_mod_cast hb_cap]
      rw [h1, h2]
      have h3 : (fb 1 : ℤ) < (fa 1 : ℤ) := by exact_mod_cast hab1
      have h4 : (0 : ℤ) ≤ (u : ℤ) := Nat.cast_nonneg u
      nlinarith only [h3, h4]
    have hu2_gt : (K + 7) * s0 < (k_cap - 1) * (k_cap - 1) * p2 := by
      have hk1 : k_cap - 1 = sq + 1 := by simp [k_cap]
      rw [hk1]
      have hlt : (K + 7) * s0 / p2 < (sq + 1) * (sq + 1) := Nat.lt_succ_sqrt _
      have hge : (K + 7) * s0 / p2 + 1 ≤ (sq + 1) * (sq + 1) := hlt
      have hmul : ((K + 7) * s0 / p2 + 1) * p2 ≤ (sq + 1) * (sq + 1) * p2 :=
        Nat.mul_le_mul_right p2 hge
      have hdiv : (K + 7) * s0 < ((K + 7) * s0 / p2 + 1) * p2 := by
        have hdm := Nat.div_add_mod ((K + 7) * s0) p2
        have hml := Nat.mod_lt ((K + 7) * s0) hp2_pos
        nlinarith only [hdm, hml]
      exact lt_of_lt_of_le hdiv hmul
    have h2u2 : 2 * (K + 7) * p2 * s0 < 2 * u * u := by
      have heq1 : 2 * (K + 7) * p2 * s0 = 2 * ((K + 7) * s0) * p2 := by ring
      have heq2 : 2 * u * u = 2 * ((k_cap - 1) * (k_cap - 1) * p2) * p2 := by simp [u]; ring
      rw [heq1, heq2]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hu2_gt (by norm_num)) hp2_pos
    omega
  obtain ⟨k, hk_ge, hk_lt, hGk_le, hGk1_gt⟩ :=
    exists_crossing (f := G) (lo := 1) (hi := k_cap) (by omega) hG1_le hGcap_gt
  set a := fa k
  set b := fb k
  have hb_ge : s0 / 2 ≤ b := by
    have h1 : t - j - k + (k_cap + K + 3) ≥ t + 3 := by omega
    have h2 : (t - j - k) * p2 + (k_cap + K + 3) * p2 ≥ (t + 3) * p2 := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right p2 h1
    have h3 : (t - j - k) * p2 ≤ b := by change (t - j - k) * p2 ≤ (t - j - k) * p2 + y; omega
    have h4 : (k_cap + K + 3) * p2 ≤ (k_cap + K + 5) * p2 := Nat.mul_le_mul_right p2 (by omega)
    omega
  have hb_pos : 0 < b := by omega
  have hba : b < a := by
    change (t - j - k) * p2 + y < (t + k) * p2 + x
    have hsub : (t - j - k) * p2 + p2 ≤ (t + k) * p2 := by
      calc (t - j - k) * p2 + p2 = (t - j - k + 1) * p2 := by ring
        _ ≤ (t + k) * p2 := Nat.mul_le_mul_right p2 (by omega)
    omega
  have hstep : G (k + 1) - G k = 2 * p2 * (a - b + p2) := by
    have ha1 : fa (k + 1) = a + p2 := by
      change (t + (k + 1)) * p2 + x = (t + k) * p2 + x + p2; ring
    have hb1 : fb (k + 1) + p2 = b := by
      change (t - j - (k + 1)) * p2 + y + p2 = (t - j - k) * p2 + y
      have hsub : t - j - (k + 1) + 1 = t - j - k := by omega
      calc (t - j - (k + 1)) * p2 + y + p2
          = (t - j - (k + 1) + 1) * p2 + y := by ring
        _ = (t - j - k) * p2 + y := by rw [hsub]
    have hG_le_step : a * a + b * b ≤ fa (k + 1) * fa (k + 1) + fb (k + 1) * fb (k + 1) := by
      change G k ≤ G (k + 1); omega
    change (fa (k + 1) * fa (k + 1) + fb (k + 1) * fb (k + 1)) - (a * a + b * b) =
      2 * p2 * (a - b + p2)
    zify [le_of_lt hba, hG_le_step]
    have h1 : (fa (k + 1) : ℤ) = (a : ℤ) + (p2 : ℤ) := by exact_mod_cast ha1
    have h2 : (fb (k + 1) : ℤ) = (b : ℤ) - (p2 : ℤ) := by
      linarith [show (fb (k + 1) : ℤ) + (p2 : ℤ) = (b : ℤ) by exact_mod_cast hb1]
    rw [h1, h2]
    ring
  have hab_diff : a - b + p2 ≤ (2 * k_cap + K + 2) * p2 := by
    have hsub : (t + k) - (t - j - k) = 2 * k + j := by omega
    have h1 : (t + k) * p2 - (t - j - k) * p2 = (2 * k + j) * p2 := by
      rw [← Nat.sub_mul, hsub]
    have h2 : 2 * k + j + 2 ≤ 2 * k_cap + K + 2 := by omega
    have h3 : (2 * k + j + 2) * p2 ≤ (2 * k_cap + K + 2) * p2 := Nat.mul_le_mul_right p2 h2
    have h4 : (2 * k + j + 2) * p2 = (2 * k + j) * p2 + 2 * p2 := by ring
    have ha_eq : a = (t + k) * p2 + x := rfl
    have hb_eq : b = (t - j - k) * p2 + y := rfl
    have htle : (t - j - k) * p2 ≤ (t + k) * p2 := Nat.mul_le_mul_right p2 (by omega)
    omega
  have hrem_lt_s0 : n - (a * a + b * b) < s0 := by
    have h1 : n - (a * a + b * b) < G (k + 1) - G k := by
      change n - G k < G (k + 1) - G k; omega
    have h2 : G (k + 1) - G k ≤ 2 * p2 * p2 * (2 * k_cap + K + 2) := by
      rw [hstep]
      calc 2 * p2 * (a - b + p2)
          ≤ 2 * p2 * ((2 * k_cap + K + 2) * p2) := Nat.mul_le_mul_left _ hab_diff
        _ = 2 * p2 * p2 * (2 * k_cap + K + 2) := by ring
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_of_lt hrem_bound)
  have hmod_ab : (a * a + b * b) % p2 = n % p2 := by
    have ha_mod : a ≡ x [MOD p2] := by
      change ((t + k) * p2 + x) % p2 = x % p2
      rw [Nat.mul_add_mod_self_right]
    have hb_mod : b ≡ y [MOD p2] := by
      change ((t - j - k) * p2 + y) % p2 = y % p2
      rw [Nat.mul_add_mod_self_right]
    have h1 : a * a + b * b ≡ x * x + y * y [MOD p2] :=
      (ha_mod.mul ha_mod).add (hb_mod.mul hb_mod)
    exact h1.trans hmod
  have hp2_dvd : p2 ∣ (n - (a * a + b * b)) := by
    have h1 : a * a + b * b ≡ n [MOD p2] := hmod_ab
    exact (Nat.modEq_iff_dvd' hGk_le).mp h1
  obtain ⟨q, hq⟩ := hp2_dvd
  have hab_le_n : a * a + b * b ≤ n := hGk_le
  have hsum_eq : a * a + b * b + p2 * q = n := by omega
  have hrem_eq : p2 * q = n - (a * a + b * b) := by omega
  have hrem_b : p2 * q < 2 * b + 1 := by omega
  have hrem_m : p2 * q + 1 < 2 * m := by omega
  have hrem_b2 : p2 * q < b * b := by
    have hb3 : 3 ≤ b := by omega
    have : 2 * b + 1 ≤ b * b := by nlinarith only [hb3]
    omega
  have hKt : K ≤ 2 * t := by omega
  have hab_sum : a + b = (2 * t - j) * p2 + x + y := by
    change (t + k) * p2 + x + ((t - j - k) * p2 + y) = (2 * t - j) * p2 + x + y
    have h1 : (t + k) + (t - j - k) = 2 * t - j := by omega
    calc (t + k) * p2 + x + ((t - j - k) * p2 + y)
        = ((t + k) + (t - j - k)) * p2 + x + y := by ring
      _ = (2 * t - j) * p2 + x + y := by rw [h1]
  exact ⟨a, b, q, hb_pos, hba, hsum_eq, hrem_b, hrem_m, hrem_b2, hKt, hab_sum⟩

end A109035Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a109035.main := by
  intro K
  refine ⟨max ((2 ^ 200) ^ 10) ((4000000 * (K + 10) ^ 2) ^ 5), ?_⟩
  intro n hn hnsq
  have hn2000 : (2 ^ 200) ^ 10 ≤ n := le_trans (le_max_left _ _) hn
  have hnbig : (4000000 * (K + 10) ^ 2) ^ 5 ≤ n := le_trans (le_max_right _ _) hn
  set m := Nat.sqrt n
  set d := n - m * m
  have hm_le : m * m ≤ n := Nat.sqrt_le n
  have hd_pos : 0 < d := by
    by_contra h
    have : n = m * m := by omega
    exact hnsq ⟨m, this⟩
  have hd_lt : d < n := by
    have h1n : 1 ≤ n := le_trans (Nat.one_le_pow 10 (2 ^ 200) (by positivity)) hn2000
    have hm_pos : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
    have : 1 ≤ m * m := Nat.mul_le_mul hm_pos hm_pos
    omega
  obtain ⟨p, hp, hp3, hpn, hpd, hp20⟩ := A109035Proof.exists_small_odd_prime hn2000 hd_pos hd_lt
  have hndvd_p2 : ¬ p * p ∣ d := fun h => hpd (dvd_trans (dvd_mul_left p p) h)
  obtain ⟨x, y, hx, hy, hmod⟩ := A109035Proof.exists_two_squares_mod_p2 hp hp3 hpn
  have hstep : ∀ j : Fin K, ∃ a b q : ℕ,
      0 < b ∧ b < a ∧
      a * a + b * b + p * p * q = n ∧
      p * p * q < 2 * b + 1 ∧
      p * p * q + 1 < 2 * m ∧
      p * p * q < b * b ∧
      K ≤ 2 * (Nat.sqrt (n / 2) / (p * p) - 2) ∧
      a + b = (2 * (Nat.sqrt (n / 2) / (p * p) - 2) - j.1) * (p * p) + x + y :=
    fun j => A109035Proof.exists_step_pair hp3 j.2 hx hy hmod hnbig hp20
  choose fa fb fq hfb_pos hba hsum hrem_b hrem_m hrem_b2 hKt hab_sum using hstep
  let F : Fin K → {P : Nat.Partition n // OMA.S_oeis_a109035.AbsolutelyIrreducible P} :=
    fun j =>
      ⟨A109035Proof.mkPartition hp (hfb_pos j) (by have := hfb_pos j; have := hba j; omega) (hsum j),
       A109035Proof.mkPartition_absIrred hnsq hp hndvd_p2 (hfb_pos j) (hba j) (hsum j)
         (hrem_b j) (hrem_m j)⟩
  have hFinj : Function.Injective F := by
    intro j₁ j₂ heq
    have hparts : (F j₁).1.parts = (F j₂).1.parts := congrArg (fun z => z.1.parts) heq
    have hT₁ : ∀ z ∈ A109035Proof.scaledGreedy p (fq j₁), z < fb j₁ * fb j₁ := by
      intro z hz
      have hle : z ≤ (A109035Proof.scaledGreedy p (fq j₁)).sum := by
        obtain ⟨w, hw⟩ := Multiset.exists_cons_of_mem hz
        rw [hw, Multiset.sum_cons]; omega
      rw [A109035Proof.scaledGreedy_sum] at hle
      exact lt_of_le_of_lt hle (hrem_b2 j₁)
    have hT₂ : ∀ z ∈ A109035Proof.scaledGreedy p (fq j₂), z < fb j₂ * fb j₂ := by
      intro z hz
      have hle : z ≤ (A109035Proof.scaledGreedy p (fq j₂)).sum := by
        obtain ⟨w, hw⟩ := Multiset.exists_cons_of_mem hz
        rw [hw, Multiset.sum_cons]; omega
      rw [A109035Proof.scaledGreedy_sum] at hle
      exact lt_of_le_of_lt hle (hrem_b2 j₂)
    obtain ⟨ha_eq, hb_eq⟩ := A109035Proof.eq_top_two_of_parts_eq (hba j₁) (hba j₂) hT₁ hT₂ hparts
    have hsum_eq : fa j₁ + fb j₁ = fa j₂ + fb j₂ := by rw [ha_eq, hb_eq]
    rw [hab_sum j₁, hab_sum j₂] at hsum_eq
    have hp2_pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have hmul_eq :
        (2 * (Nat.sqrt (n / 2) / (p * p) - 2) - j₁.1) * (p * p) =
        (2 * (Nat.sqrt (n / 2) / (p * p) - 2) - j₂.1) * (p * p) := by omega
    have hsub_eq :
        2 * (Nat.sqrt (n / 2) / (p * p) - 2) - j₁.1 =
        2 * (Nat.sqrt (n / 2) / (p * p) - 2) - j₂.1 :=
      Nat.eq_of_mul_eq_mul_right hp2_pos hmul_eq
    have ht_big := hKt j₁
    exact Fin.ext (by omega)
  have hcard := Nat.card_le_card_of_injective F hFinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  exact hcard
