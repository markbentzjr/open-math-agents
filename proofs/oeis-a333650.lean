import OMAStatements.S_oeis_a333650

/-!
Proof of all four conjectures on OEIS A333650 (domino towers of height `k` with `n` bricks):
1. `T(n, 2) = A000071(n + 2) = F(n + 2) - 1` for `n ≥ 2`, via `∑_{b=1}^{n-1} C(b + 1, n - b) = F(n + 2) - 1`.
2. `T(n, n - 1) = A339252(n - 2)` for `n ≥ 2`,
3. `T(n, n - 2) = A339254(n - 3)` for `n ≥ 3`,
4. `T(n, n - 3) = A339029(n - 4)` for `n ≥ 4`,
all via translation-invariance of `towersFrom` and exact closed forms for the excess-`e`
counts `F R e r := (towersFrom R (r + e) r).card` for `e ∈ {0, 1, 2, 3}` on the small
canonical row shapes `{0}`, `{0, 1}`, `{0, 2}` (whose `avail` equals `avail {0, 1, 2}`),
`{0, 3}`, and `{0, 1, 2, 3}`.
-/

namespace A333650Proof

open Finset OMA.S_oeis_a333650

private def baseRow (b : ℕ) : Finset ℤ :=
  (Finset.range b).image (fun i : ℕ => (i : ℤ))

private def cnt (R : Finset ℤ) (m r : ℕ) : ℕ :=
  (towersFrom R m r).card

private lemma avail_baseRow (b : ℕ) (hb : 1 ≤ b) :
    avail (baseRow b) = baseRow (b + 1) := by
  ext x
  simp only [avail, baseRow, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨y, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨i + 1, by omega, by push_cast; ring⟩
  · rintro ⟨i, hi, rfl⟩
    cases i with
    | zero => exact Or.inl ⟨0, by omega, rfl⟩
    | succ j => exact Or.inr ⟨(j : ℤ), ⟨j, by omega, rfl⟩, by push_cast; ring⟩

private lemma card_baseRow (b : ℕ) : (baseRow b).card = b := by
  unfold baseRow
  rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

private lemma card_towersFrom_zero (R : Finset ℤ) (m : ℕ) :
    cnt R m 0 = if m = 0 then 1 else 0 := by
  unfold cnt towersFrom
  split_ifs <;> simp

private lemma card_towersFrom_succ (R : Finset ℤ) (m r : ℕ) :
    cnt R m (r + 1) =
      ∑ S ∈ (avail R).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ m),
        cnt S (m - S.card) r := by
  unfold cnt
  conv_lhs => unfold towersFrom
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro S _
    exact Finset.card_image_of_injective (towersFrom S (m - S.card) r) (fun a b h => (List.cons.inj h).2)
  · intro S₁ _ S₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    rw [Finset.mem_image] at hl1 hl2
    obtain ⟨t₁, _, rfl⟩ := hl1
    obtain ⟨t₂, _, hEq⟩ := hl2
    exact hne (List.cons.inj hEq).1.symm

private lemma card_dominoTowers_succ (n k : ℕ) :
    A333650 n (k + 1) = ∑ b ∈ Finset.Icc 1 n, cnt (baseRow b) (n - b) k := by
  unfold A333650 dominoTowers cnt baseRow
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro b _
    exact Finset.card_image_of_injective _ (fun (a b : List (Finset ℤ)) h => (List.cons.inj h).2)
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    rw [Finset.mem_image] at hl1 hl2
    obtain ⟨t₁, _, rfl⟩ := hl1
    obtain ⟨t₂, _, hEq⟩ := hl2
    have hbase := (List.cons.inj hEq).1
    have hcard := congrArg Finset.card hbase
    change (baseRow b₂).card = (baseRow b₁).card at hcard
    rw [card_baseRow, card_baseRow] at hcard
    exact hne hcard.symm

private lemma cnt_eq_zero_of_lt : ∀ (r m : ℕ) (R : Finset ℤ), m < r → cnt R m r = 0 := by
  intro r
  induction r with
  | zero => intro m R hm; omega
  | succ r ih =>
    intro m R hm
    rw [card_towersFrom_succ]
    apply Finset.sum_eq_zero
    intro S hS
    rw [Finset.mem_filter] at hS
    exact ih (m - S.card) S (by omega)

private lemma cnt_eq_of_avail_eq {R₁ R₂ : Finset ℤ} (h : avail R₁ = avail R₂) (m r : ℕ) :
    cnt R₁ m r = cnt R₂ m r := by
  cases r with
  | zero => rw [card_towersFrom_zero, card_towersFrom_zero]
  | succ r =>
    rw [card_towersFrom_succ, card_towersFrom_succ, h]

private lemma avail_shift (R : Finset ℤ) (c : ℤ) :
    avail (R.image (· + c)) = (avail R).image (· + c) := by
  ext x
  simp only [avail, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨z, ⟨y, hy, rfl⟩, rfl⟩)
    · exact ⟨y, Or.inl hy, rfl⟩
    · exact ⟨y + 1, Or.inr ⟨y, hy, rfl⟩, by ring⟩
  · rintro ⟨z, (hz | ⟨y, hy, rfl⟩), rfl⟩
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨y + c, ⟨y, hy, rfl⟩, by ring⟩

private lemma cnt_shift : ∀ (r m : ℕ) (R : Finset ℤ) (c : ℤ),
    cnt (R.image (· + c)) m r = cnt R m r := by
  intro r
  induction r with
  | zero =>
    intro m R c
    rw [card_towersFrom_zero, card_towersFrom_zero]
  | succ r ih =>
    intro m R c
    rw [card_towersFrom_succ, card_towersFrom_succ, avail_shift]
    apply Finset.sum_bij (fun S _ => S.image (· - c))
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      have hinj : Function.Injective (fun x : ℤ => x - c) := fun a b h => by dsimp at h; omega
      have hcard : (S.image (· - c)).card = S.card := Finset.card_image_of_injective S hinj
      refine ⟨?_, by omega, by omega⟩
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hx' := hS.1 hx
      rw [Finset.mem_image] at hx'
      obtain ⟨z, hz, hzx⟩ := hx'
      have : z = x - c := by omega
      rwa [← this]
    · intro S₁ _ S₂ _ hEq
      ext x
      have h := Finset.ext_iff.mp hEq (x - c)
      simp only [Finset.mem_image] at h
      constructor
      · intro hx1
        obtain ⟨y, hy2, hyx⟩ := h.mp ⟨x, hx1, rfl⟩
        have : y = x := by omega
        rwa [← this]
      · intro hx2
        obtain ⟨y, hy1, hyx⟩ := h.mpr ⟨x, hx2, rfl⟩
        have : y = x := by omega
        rwa [← this]
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hinj : Function.Injective (fun x : ℤ => x + c) := fun a b h => by dsimp at h; omega
      have hcard : (T.image (· + c)).card = T.card := Finset.card_image_of_injective T hinj
      refine ⟨T.image (· + c), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, by omega, by omega⟩
        intro x hx
        rw [Finset.mem_image] at hx ⊢
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, hT.1 hy, rfl⟩
      · ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hy; exact ⟨y + c, ⟨y, hy, rfl⟩, by ring⟩
    · intro S _
      have hinj : Function.Injective (fun x : ℤ => x - c) := fun a b h => by dsimp at h; omega
      have hcard : (S.image (· - c)).card = S.card := Finset.card_image_of_injective S hinj
      have hback : (S.image (· - c)).image (· + c) = S := by
        ext x; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hx; exact ⟨x - c, ⟨x, hx, rfl⟩, by ring⟩
      rw [hcard, ← ih (m - S.card) (S.image (· - c)) c, hback]

private lemma cnt_singleton (x : ℤ) (m r : ℕ) :
    cnt {x} m r = cnt {0} m r := by
  have h : ({x} : Finset ℤ) = ({0} : Finset ℤ).image (· + x) := by simp
  rw [h, cnt_shift]

private lemma cnt_pair_shift (a b : ℤ) (m r : ℕ) :
    cnt ({a, b} : Finset ℤ) m r = cnt ({0, b - a} : Finset ℤ) m r := by
  have h : ({a, b} : Finset ℤ) = ({0, b - a} : Finset ℤ).image (· + a) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (hz | hz)
      · exact ⟨0, Or.inl rfl, by omega⟩
      · exact ⟨b - a, Or.inr rfl, by omega⟩
    · rintro ⟨y, (rfl | rfl), rfl⟩
      · left; ring
      · right; ring
  rw [h, cnt_shift]



private lemma cnt_012_eq_cnt_02 (m r : ℕ) :
    cnt ({0, 1, 2} : Finset ℤ) m r = cnt ({0, 2} : Finset ℤ) m r := by
  apply cnt_eq_of_avail_eq
  decide

/-! ### Part 1: `T(n, 2) = A000071(n + 2) = F(n + 2) - 1` -/

private lemma cnt_one_row (R : Finset ℤ) (m : ℕ) (hm : 1 ≤ m) :
    cnt R m 1 = Nat.choose (avail R).card m := by
  rw [card_towersFrom_succ]
  have hfilt : ∀ S ∈ (avail R).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ m),
      cnt S (m - S.card) 0 = if S.card = m then 1 else 0 := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [card_towersFrom_zero]
    by_cases heq : S.card = m
    · rw [if_pos heq, if_pos (by omega)]
    · rw [if_neg heq, if_neg (by omega)]
  rw [Finset.sum_congr rfl hfilt]
  rw [← Finset.sum_filter]
  have hset : ((avail R).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ m)).filter
      (fun S => S.card = m) = (avail R).powersetCard m := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub, by omega, by omega⟩, hcard⟩
  rw [hset, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard]

private lemma sum_choose_diag : ∀ n : ℕ,
    ∑ j ∈ Finset.range (n + 1), Nat.choose (n + 1 - j) j = Nat.fib (n + 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ m =>
        rw [Nat.fib_add_two, ← ih (m + 1) (by omega), ← ih m (by omega)]
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right]
        have hstep : ∀ j ∈ Finset.range (m + 2),
            Nat.choose (m + 2 + 1 - (j + 1)) (j + 1) =
            Nat.choose (m + 1 - j) j + Nat.choose (m + 1 - j) (j + 1) := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hsub : m + 2 + 1 - (j + 1) = (m + 1 - j) + 1 := by omega
          rw [hsub, Nat.choose_succ_succ]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        have hlast : ∑ j ∈ Finset.range (m + 2), Nat.choose (m + 1 - j) j =
            ∑ j ∈ Finset.range (m + 1), Nat.choose (m + 1 - j) j := by
          rw [Finset.sum_range_succ]
          have h0 : Nat.choose (m + 1 - (m + 1)) (m + 1) = 0 := by
            rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (by omega)
          rw [h0, add_zero]
        have hshift : 1 + ∑ j ∈ Finset.range (m + 2), Nat.choose (m + 1 - j) (j + 1) =
            ∑ j ∈ Finset.range (m + 2), Nat.choose (m + 1 + 1 - j) j := by
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.choose_zero_right]
          have hlast2 : ∑ j ∈ Finset.range (m + 2), Nat.choose (m + 1 - j) (j + 1) =
              ∑ j ∈ Finset.range (m + 1), Nat.choose (m + 1 + 1 - (j + 1)) (j + 1) := by
            rw [Finset.sum_range_succ]
            have h0 : Nat.choose (m + 1 - (m + 1)) (m + 1 + 1) = 0 := by
              rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (by omega)
            rw [h0, add_zero]
            apply Finset.sum_congr rfl
            intro j _
            congr 1; omega
          rw [hlast2]; omega
        rw [show m + 1 + 1 = m + 2 by omega] at hshift ⊢
        omega

private lemma part1 : ∀ n : ℕ, 2 ≤ n → A333650 n 2 = A000071 (n + 2) := by
  intro n hn
  rw [card_dominoTowers_succ]
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, cnt_eq_zero_of_lt 1 0 _ (by omega), zero_add]
  have hterm : ∀ b ∈ Finset.Icc 1 (n - 1),
      cnt (baseRow b) (n - b) 1 = Nat.choose (b + 1) (n - b) := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    rw [cnt_one_row _ _ (by omega), avail_baseRow b hb.1, card_baseRow]
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ b ∈ Finset.Icc 1 (n - 1), Nat.choose (b + 1) (n - b) =
      ∑ j ∈ Finset.Icc 1 (n - 1), Nat.choose (n + 1 - j) j := by
    apply Finset.sum_bij (fun b _ => n - b)
    · intro b hb; rw [Finset.mem_Icc] at hb ⊢; omega
    · intro b₁ hb₁ b₂ hb₂ h; rw [Finset.mem_Icc] at hb₁ hb₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro b hb; rw [Finset.mem_Icc] at hb; congr 1; omega
  rw [hbij]
  have hfull := sum_choose_diag n
  have hrange : ∑ j ∈ Finset.range (n + 1), Nat.choose (n + 1 - j) j =
      1 + (∑ j ∈ Finset.Icc 1 (n - 1), Nat.choose (n + 1 - j) j) + Nat.choose 1 n := by
    rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega]
    rw [show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right]
    have hIcc : ∑ j ∈ Finset.range (n - 1), Nat.choose (n + 1 - (j + 1)) (j + 1) =
        ∑ j ∈ Finset.Icc 1 (n - 1), Nat.choose (n + 1 - j) j := by
      apply Finset.sum_bij (fun j _ => j + 1)
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    rw [hIcc]; ring
  rw [hrange, Nat.choose_eq_zero_of_lt (by omega : 1 < n), add_zero] at hfull
  unfold A000071
  omega

/-! ### Part 2–4: Excess-`e` DP (`e = 0, 1, 2, 3`) -/

private def F (R : Finset ℤ) (e r : ℕ) : ℕ := cnt R (r + e) r

private lemma F_zero_steps (R : Finset ℤ) (e : ℕ) :
    F R e 0 = if e = 0 then 1 else 0 := by
  unfold F; simp [card_towersFrom_zero]

private lemma F_012_eq_F_02 (e r : ℕ) : F ({0, 1, 2} : Finset ℤ) e r = F ({0, 2} : Finset ℤ) e r :=
  cnt_012_eq_cnt_02 (r + e) r

private lemma F_shift (R : Finset ℤ) (c : ℤ) (e r : ℕ) :
    F (R.image (· + c)) e r = F R e r :=
  cnt_shift r (r + e) R c

private lemma F_singleton (x : ℤ) (e r : ℕ) : F {x} e r = F {0} e r :=
  cnt_singleton x (r + e) r

private lemma F_pair_shift (a b : ℤ) (e r : ℕ) :
    F ({a, b} : Finset ℤ) e r = F ({0, b - a} : Finset ℤ) e r :=
  cnt_pair_shift a b (r + e) r

private lemma F_succ_eq_sum_nonempty (R : Finset ℤ) (e r : ℕ) :
    F R e (r + 1) =
      ∑ S ∈ (avail R).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ e + 1),
        F S (e + 1 - S.card) r := by
  unfold F
  rw [card_towersFrom_succ]
  have hsub : (avail R).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ e + 1) ⊆
      (avail R).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ r + 1 + e) := by
    intro S hS; rw [Finset.mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.1, by omega⟩
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_filter] at hS
    congr 1; omega
  · intro S hS hnot
    rw [Finset.mem_filter] at hS hnot
    have hgt : e + 1 < S.card := by
      by_contra hle; exact hnot ⟨hS.1, hS.2.1, by omega⟩
    exact cnt_eq_zero_of_lt r (r + 1 + e - S.card) S (by omega)

private lemma F_0_e0 (r : ℕ) : F {0} 0 r = 2 ^ r := by
  induction r with
  | zero => simp [F_zero_steps]
  | succ r ih =>
    rw [F_succ_eq_sum_nonempty]
    have hset : (avail ({0} : Finset ℤ)).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ 1) =
        {{0}, {1}} := by decide
    rw [hset, Finset.sum_pair (by decide : ({0} : Finset ℤ) ≠ {1})]
    simp only [Finset.card_singleton, Nat.sub_self, F_singleton 1, ih, pow_succ]
    ring

private lemma F_e0_succ (R : Finset ℤ) (r : ℕ) :
    F R 0 (r + 1) = (avail R).card * 2 ^ r := by
  rw [F_succ_eq_sum_nonempty]
  have hset : (avail R).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ 1) =
      (avail R).powersetCard 1 := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩
  rw [hset]
  have hterm : ∀ S ∈ (avail R).powersetCard 1, F S (0 + 1 - S.card) r = 2 ^ r := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS.2
    simp only [Finset.card_singleton, Nat.sub_self, F_singleton x, F_0_e0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Nat.choose_one_right]

private lemma F_01_e0 (r : ℕ) :
    F ({0, 1} : Finset ℤ) 0 r = if r = 0 then 1 else 3 * 2 ^ (r - 1) := by
  cases r with
  | zero => simp [F_zero_steps]
  | succ r =>
    rw [if_neg (Nat.succ_ne_zero r), F_e0_succ]
    have hc : (avail ({0, 1} : Finset ℤ)).card = 3 := by decide
    rw [hc, Nat.add_sub_cancel]

private lemma F_02_e0 (r : ℕ) :
    F ({0, 2} : Finset ℤ) 0 r = if r = 0 then 1 else 4 * 2 ^ (r - 1) := by
  cases r with
  | zero => simp [F_zero_steps]
  | succ r =>
    rw [if_neg (Nat.succ_ne_zero r), F_e0_succ]
    have hc : (avail ({0, 2} : Finset ℤ)).card = 4 := by decide
    rw [hc, Nat.add_sub_cancel]

private lemma F_03_e0 (r : ℕ) :
    F ({0, 3} : Finset ℤ) 0 r = if r = 0 then 1 else 4 * 2 ^ (r - 1) := by
  cases r with
  | zero => simp [F_zero_steps]
  | succ r =>
    rw [if_neg (Nat.succ_ne_zero r), F_e0_succ]
    have hc : (avail ({0, 3} : Finset ℤ)).card = 4 := by decide
    rw [hc, Nat.add_sub_cancel]

private lemma F_0123_e0 (r : ℕ) :
    F ({0, 1, 2, 3} : Finset ℤ) 0 r = if r = 0 then 1 else 5 * 2 ^ (r - 1) := by
  cases r with
  | zero => simp [F_zero_steps]
  | succ r =>
    rw [if_neg (Nat.succ_ne_zero r), F_e0_succ]
    have hc : (avail ({0, 1, 2, 3} : Finset ℤ)).card = 5 := by decide
    rw [hc, Nat.add_sub_cancel]

-- Step recurrences for {0}, {0,1}, {0,2}
private lemma F_0_succ (e r : ℕ) (he : 1 ≤ e) :
    F {0} e (r + 1) = 2 * F {0} e r + F ({0, 1} : Finset ℤ) (e - 1) r := by
  rw [F_succ_eq_sum_nonempty]
  have hset : (avail ({0} : Finset ℤ)).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ e + 1) =
      {{0}, {1}, {0, 1}} := by
    have h2 : ∀ S ∈ (avail ({0} : Finset ℤ)).powerset, S.card ≤ 2 := by
      intro S hS
      have := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have hc : (avail ({0} : Finset ℤ)).card = 2 := by decide
      omega
    have heq : (avail ({0} : Finset ℤ)).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ e + 1) =
        (avail ({0} : Finset ℤ)).powerset.filter (fun S => 1 ≤ S.card) := by
      ext S; simp only [Finset.mem_filter]; constructor
      · exact fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩
      · exact fun ⟨h1, h2'⟩ => ⟨h1, h2', by have := h2 S h1; omega⟩
    rw [heq]; decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : ({0} : Finset ℤ).card = 1 := by decide
  have h2 : ({1} : Finset ℤ).card = 1 := by decide
  have h3 : ({0, 1} : Finset ℤ).card = 2 := by decide
  rw [h1, h2, h3, Nat.add_sub_cancel, F_singleton 1, show e + 1 - 2 = e - 1 by omega]
  ring

private lemma F_01_succ_e1 (r : ℕ) :
    F ({0, 1} : Finset ℤ) 1 (r + 1) =
      3 * F {0} 1 r + 2 * F ({0, 1} : Finset ℤ) 0 r + F ({0, 2} : Finset ℤ) 0 r := by
  rw [F_succ_eq_sum_nonempty]
  have hset : (avail ({0, 1} : Finset ℤ)).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ 2) =
      {{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}} := by decide
  rw [hset]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [show ({0} : Finset ℤ).card = 1 by decide,
    show ({1} : Finset ℤ).card = 1 by decide,
    show ({2} : Finset ℤ).card = 1 by decide,
    show ({0, 1} : Finset ℤ).card = 2 by decide,
    show ({1, 2} : Finset ℤ).card = 2 by decide,
    show ({0, 2} : Finset ℤ).card = 2 by decide,
    F_singleton 1, F_singleton 2, F_pair_shift 1 2]
  simp only [show (2 : ℤ) - 1 = 1 by decide]
  ring

private lemma F_01_succ_e2 (r : ℕ) :
    F ({0, 1} : Finset ℤ) 2 (r + 1) =
      3 * F {0} 2 r + 2 * F ({0, 1} : Finset ℤ) 1 r + F ({0, 2} : Finset ℤ) 1 r +
      F ({0, 2} : Finset ℤ) 0 r := by
  rw [F_succ_eq_sum_nonempty]
  have hset : (avail ({0, 1} : Finset ℤ)).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ 3) =
      {{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}, {0, 1, 2}} := by decide
  rw [hset]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [show ({0} : Finset ℤ).card = 1 by decide,
    show ({1} : Finset ℤ).card = 1 by decide,
    show ({2} : Finset ℤ).card = 1 by decide,
    show ({0, 1} : Finset ℤ).card = 2 by decide,
    show ({1, 2} : Finset ℤ).card = 2 by decide,
    show ({0, 2} : Finset ℤ).card = 2 by decide,
    show ({0, 1, 2} : Finset ℤ).card = 3 by decide,
    F_singleton 1, F_singleton 2, F_pair_shift 1 2, F_012_eq_F_02]
  simp only [show (2 : ℤ) - 1 = 1 by decide]
  ring

private lemma F_02_succ_e1 (r : ℕ) :
    F ({0, 2} : Finset ℤ) 1 (r + 1) =
      4 * F {0} 1 r + 3 * F ({0, 1} : Finset ℤ) 0 r + 2 * F ({0, 2} : Finset ℤ) 0 r +
      F ({0, 3} : Finset ℤ) 0 r := by
  rw [F_succ_eq_sum_nonempty]
  have hset : (avail ({0, 2} : Finset ℤ)).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ 2) =
      {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}, {0, 2}, {1, 3}, {0, 3}} := by decide
  rw [hset]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [show ({0} : Finset ℤ).card = 1 by decide,
    show ({1} : Finset ℤ).card = 1 by decide,
    show ({2} : Finset ℤ).card = 1 by decide,
    show ({3} : Finset ℤ).card = 1 by decide,
    show ({0, 1} : Finset ℤ).card = 2 by decide,
    show ({1, 2} : Finset ℤ).card = 2 by decide,
    show ({2, 3} : Finset ℤ).card = 2 by decide,
    show ({0, 2} : Finset ℤ).card = 2 by decide,
    show ({1, 3} : Finset ℤ).card = 2 by decide,
    show ({0, 3} : Finset ℤ).card = 2 by decide,
    F_singleton 1, F_singleton 2, F_singleton 3,
    F_pair_shift 1 2, F_pair_shift 2 3, F_pair_shift 1 3]
  simp only [show (2 : ℤ) - 1 = 1 by decide, show (3 : ℤ) - 2 = 1 by decide,
    show (3 : ℤ) - 1 = 2 by decide]
  ring

-- Exact closed forms for F {0} 1, F {0,1} 1, F {0,2} 1, F {0} 2, F {0,1} 2, F {0} 3
private lemma F_0_e1_small :
    F {0} 1 0 = 0 ∧ F {0} 1 1 = 1 ∧ F {0} 1 2 = 5 := by
  refine ⟨by simp [F_zero_steps], ?_, ?_⟩
  · rw [F_0_succ 1 0 le_rfl, F_zero_steps, F_01_e0]; simp
  · rw [F_0_succ 1 1 le_rfl, F_0_succ 1 0 le_rfl, F_zero_steps, F_01_e0, F_01_e0]; simp

private lemma F_0_e1_closed : ∀ r : ℕ, 2 ≤ r →
    (F {0} 1 r : ℤ) = (3 * (r : ℤ) - 1) * (2 : ℤ) ^ (r - 2) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    rw [F_0_e1_small.2.2]; norm_num
  | succ r hr ih =>
    rw [F_0_succ 1 r le_rfl]
    push_cast
    rw [ih, F_01_e0, if_neg (by omega)]
    push_cast
    have hpow2 : (2 : ℤ) ^ (r - 1) = 2 * (2 : ℤ) ^ (r - 2) := by
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]; ring
    rw [hpow2]; ring

private lemma F_01_e1_small :
    F ({0, 1} : Finset ℤ) 1 0 = 0 ∧ F ({0, 1} : Finset ℤ) 1 1 = 3 ∧
    F ({0, 1} : Finset ℤ) 1 2 = 13 := by
  refine ⟨by simp [F_zero_steps], ?_, ?_⟩
  · rw [F_01_succ_e1, F_0_e1_small.1, F_01_e0, F_02_e0]; simp
  · rw [F_01_succ_e1, F_0_e1_small.2.1, F_01_e0, F_02_e0]; simp

private lemma F_01_e1_closed (r : ℕ) (hr : 3 ≤ r) :
    (F ({0, 1} : Finset ℤ) 1 r : ℤ) = (9 * (r : ℤ) + 8) * (2 : ℤ) ^ (r - 3) := by
  set m := r - 1
  have hr_eq : r = m + 1 := by omega
  rw [hr_eq, F_01_succ_e1]
  push_cast
  rw [F_0_e1_closed m (by omega), F_01_e0, if_neg (by omega), F_02_e0, if_neg (by omega)]
  push_cast
  have h2 : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
  rw [h2]; ring

private lemma F_02_e1_small :
    F ({0, 2} : Finset ℤ) 1 0 = 0 ∧ F ({0, 2} : Finset ℤ) 1 1 = 6 ∧
    F ({0, 2} : Finset ℤ) 1 2 = 25 := by
  refine ⟨by simp [F_zero_steps], ?_, ?_⟩
  · rw [F_02_succ_e1, F_0_e1_small.1, F_01_e0, F_02_e0, F_03_e0]; simp
  · rw [F_02_succ_e1, F_0_e1_small.2.1, F_01_e0, F_02_e0, F_03_e0]; simp

private lemma F_02_e1_closed (r : ℕ) (hr : 3 ≤ r) :
    (F ({0, 2} : Finset ℤ) 1 r : ℤ) = (6 * (r : ℤ) + 13) * (2 : ℤ) ^ (r - 2) := by
  set m := r - 1
  have hr_eq : r = m + 1 := by omega
  rw [hr_eq, F_02_succ_e1]
  push_cast
  rw [F_0_e1_closed m (by omega), F_01_e0, if_neg (by omega),
    F_02_e0, if_neg (by omega), F_03_e0, if_neg (by omega)]
  push_cast
  have h2 : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
  rw [h2]; ring

private lemma F_0_e2_small :
    F {0} 2 0 = 0 ∧ F {0} 2 1 = 0 ∧ F {0} 2 2 = 3 ∧ F {0} 2 3 = 19 ∧ F {0} 2 4 = 73 := by
  have h0 : F {0} 2 0 = 0 := by simp [F_zero_steps]
  have h1 : F {0} 2 1 = 0 := by rw [F_0_succ 2 0 (by omega), h0, F_01_e1_small.1]
  have h2 : F {0} 2 2 = 3 := by rw [F_0_succ 2 1 (by omega), h1, F_01_e1_small.2.1]
  have h3 : F {0} 2 3 = 19 := by rw [F_0_succ 2 2 (by omega), h2, F_01_e1_small.2.2]
  have h4 : F {0} 2 4 = 73 := by
    rw [F_0_succ 2 3 (by omega), h3]
    have hf3 : (F ({0, 1} : Finset ℤ) 1 3 : ℤ) = 35 := by
      rw [F_01_e1_closed 3 le_rfl]; norm_num
    have hf3N : F ({0, 1} : Finset ℤ) 1 3 = 35 := by exact_mod_cast hf3
    rw [hf3N]
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma F_0_e2_closed : ∀ r : ℕ, 4 ≤ r →
    2 * (F {0} 2 r : ℤ) = (9 * (r : ℤ) ^ 2 + 7 * (r : ℤ) - 26) * (2 : ℤ) ^ (r - 4) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    rw [F_0_e2_small.2.2.2.2]; norm_num
  | succ r hr ih =>
    rw [F_0_succ 2 r (by omega)]
    push_cast
    have hmul : 2 * (2 * (F {0} 2 r : ℤ) + (F ({0, 1} : Finset ℤ) 1 r : ℤ)) =
        2 * (2 * (F {0} 2 r : ℤ)) + 2 * (F ({0, 1} : Finset ℤ) 1 r : ℤ) := by ring
    rw [hmul, ih, F_01_e1_closed r (by omega)]
    have h2 : (2 : ℤ) ^ (r - 3) = 2 * (2 : ℤ) ^ (r - 4) := by
      rw [show r - 3 = (r - 4) + 1 by omega, pow_succ]; ring
    rw [h2]; ring

private lemma F_01_e2_small :
    F ({0, 1} : Finset ℤ) 2 0 = 0 ∧ F ({0, 1} : Finset ℤ) 2 1 = 1 ∧
    F ({0, 1} : Finset ℤ) 2 2 = 16 ∧ F ({0, 1} : Finset ℤ) 2 3 = 68 ∧
    F ({0, 1} : Finset ℤ) 2 4 = 205 := by
  have h0 : F ({0, 1} : Finset ℤ) 2 0 = 0 := by simp [F_zero_steps]
  have h1 : F ({0, 1} : Finset ℤ) 2 1 = 1 := by
    rw [F_01_succ_e2, F_0_e2_small.1, F_01_e1_small.1, F_02_e1_small.1, F_02_e0]; simp
  have h2 : F ({0, 1} : Finset ℤ) 2 2 = 16 := by
    rw [F_01_succ_e2, F_0_e2_small.2.1, F_01_e1_small.2.1, F_02_e1_small.2.1, F_02_e0]; simp
  have h3 : F ({0, 1} : Finset ℤ) 2 3 = 68 := by
    rw [F_01_succ_e2, F_0_e2_small.2.2.1, F_01_e1_small.2.2, F_02_e1_small.2.2, F_02_e0]; simp
  have h4 : F ({0, 1} : Finset ℤ) 2 4 = 205 := by
    rw [F_01_succ_e2, F_0_e2_small.2.2.2.1, F_02_e0, if_neg (by omega)]
    have ha : F ({0, 1} : Finset ℤ) 1 3 = 35 := by
      have : (F ({0, 1} : Finset ℤ) 1 3 : ℤ) = 35 := by rw [F_01_e1_closed 3 le_rfl]; norm_num
      exact_mod_cast this
    have hb : F ({0, 2} : Finset ℤ) 1 3 = 62 := by
      have : (F ({0, 2} : Finset ℤ) 1 3 : ℤ) = 62 := by rw [F_02_e1_closed 3 le_rfl]; norm_num
      exact_mod_cast this
    rw [ha, hb]; norm_num
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma F_01_e2_closed (r : ℕ) (hr : 5 ≤ r) :
    2 * (F ({0, 1} : Finset ℤ) 2 r : ℤ) =
      (27 * (r : ℤ) ^ 2 + 87 * (r : ℤ) + 40) * (2 : ℤ) ^ (r - 5) := by
  set m := r - 1
  have hr_eq : r = m + 1 := by omega
  rw [hr_eq, F_01_succ_e2]
  push_cast
  have hmul : 2 * (3 * (F {0} 2 m : ℤ) + 2 * (F ({0, 1} : Finset ℤ) 1 m : ℤ) +
      (F ({0, 2} : Finset ℤ) 1 m : ℤ) + (F ({0, 2} : Finset ℤ) 0 m : ℤ)) =
      3 * (2 * (F {0} 2 m : ℤ)) + 4 * (F ({0, 1} : Finset ℤ) 1 m : ℤ) +
      2 * (F ({0, 2} : Finset ℤ) 1 m : ℤ) + 2 * (F ({0, 2} : Finset ℤ) 0 m : ℤ) := by ring
  rw [hmul, F_0_e2_closed m (by omega), F_01_e1_closed m (by omega),
    F_02_e1_closed m (by omega), F_02_e0, if_neg (by omega)]
  push_cast
  have h1 : (2 : ℤ) ^ (m - 3) = 2 * (2 : ℤ) ^ (m - 4) := by
    rw [show m - 3 = (m - 4) + 1 by omega, pow_succ]; ring
  have h2 : (2 : ℤ) ^ (m - 2) = 4 * (2 : ℤ) ^ (m - 4) := by
    rw [show m - 2 = (m - 4) + 2 by omega, pow_add]; ring
  have h3 : (2 : ℤ) ^ (m - 1) = 8 * (2 : ℤ) ^ (m - 4) := by
    rw [show m - 1 = (m - 4) + 3 by omega, pow_add]; ring
  rw [h1, h2, h3]; ring

private lemma F_0_e3_small :
    F {0} 3 0 = 0 ∧ F {0} 3 1 = 0 ∧ F {0} 3 2 = 1 ∧ F {0} 3 3 = 18 ∧
    F {0} 3 4 = 104 ∧ F {0} 3 5 = 413 ∧ F {0} 3 6 = 1401 := by
  have h0 : F {0} 3 0 = 0 := by simp [F_zero_steps]
  have h1 : F {0} 3 1 = 0 := by rw [F_0_succ 3 0 (by omega), h0, F_01_e2_small.1]
  have h2 : F {0} 3 2 = 1 := by rw [F_0_succ 3 1 (by omega), h1, F_01_e2_small.2.1]
  have h3 : F {0} 3 3 = 18 := by rw [F_0_succ 3 2 (by omega), h2, F_01_e2_small.2.2.1]
  have h4 : F {0} 3 4 = 104 := by rw [F_0_succ 3 3 (by omega), h3, F_01_e2_small.2.2.2.1]
  have h5 : F {0} 3 5 = 413 := by rw [F_0_succ 3 4 (by omega), h4, F_01_e2_small.2.2.2.2]
  have h6 : F {0} 3 6 = 1401 := by
    rw [F_0_succ 3 5 (by omega), h5]
    have ha : F ({0, 1} : Finset ℤ) 2 5 = 575 := by
      have : 2 * (F ({0, 1} : Finset ℤ) 2 5 : ℤ) = 2 * 575 := by
        rw [F_01_e2_closed 5 le_rfl]; norm_num
      omega
    rw [ha]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma F_0_e3_closed : ∀ r : ℕ, 6 ≤ r →
    2 * (F {0} 3 r : ℤ) =
      (9 * (r : ℤ) ^ 3 + 30 * (r : ℤ) ^ 2 + (r : ℤ) - 228) * (2 : ℤ) ^ (r - 6) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    rw [F_0_e3_small.2.2.2.2.2.2]; norm_num
  | succ r hr ih =>
    rw [F_0_succ 3 r (by omega)]
    push_cast
    have hmul : 2 * (2 * (F {0} 3 r : ℤ) + (F ({0, 1} : Finset ℤ) 2 r : ℤ)) =
        2 * (2 * (F {0} 3 r : ℤ)) + 2 * (F ({0, 1} : Finset ℤ) 2 r : ℤ) := by ring
    rw [hmul, ih, F_01_e2_closed r (by omega)]
    have h2 : (2 : ℤ) ^ (r - 5) = 2 * (2 : ℤ) ^ (r - 6) := by
      rw [show r - 5 = (r - 6) + 1 by omega, pow_succ]; ring
    rw [h2]; ring

-- Closed forms of A339252, A339254, A339029 from their recurrences
private lemma A339252_closed : ∀ m : ℕ, 2 ≤ m →
    A339252 m = (3 * (m : ℤ) + 5) * (2 : ℤ) ^ (m - 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases eq_or_ne m 2 with rfl | hm2
    · decide
    rcases eq_or_ne m 3 with rfl | hm3
    · decide
    set j := m - 3
    have hm_eq : m = j + 3 := by omega
    rw [hm_eq, A339252, ih (j + 2) (by omega) (by omega), ih (j + 1) (by omega) (by omega)]
    have h1 : (2 : ℤ) ^ (j + 3 - 2) = 4 * (2 : ℤ) ^ (j + 1 - 2) := by
      rw [show j + 3 - 2 = (j + 1 - 2) + 2 by omega, pow_add]; ring
    have h2 : (2 : ℤ) ^ (j + 2 - 2) = 2 * (2 : ℤ) ^ (j + 1 - 2) := by
      rw [show j + 2 - 2 = (j + 1 - 2) + 1 by omega, pow_succ]; ring
    rw [h1, h2]; push_cast; ring

private lemma A339254_closed : ∀ m : ℕ, 5 ≤ m →
    A339254 m = (9 * (m : ℤ) ^ 2 + 43 * (m : ℤ) + 70) * (2 : ℤ) ^ (m - 5) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases eq_or_ne m 5 with rfl | h5
    · decide
    rcases eq_or_ne m 6 with rfl | h6
    · decide
    rcases eq_or_ne m 7 with rfl | h7
    · decide
    set j := m - 5
    have hm_eq : m = j + 5 := by omega
    rw [hm_eq, A339254, ih (j + 4) (by omega) (by omega), ih (j + 3) (by omega) (by omega),
      ih (j + 2) (by omega) (by omega)]
    have h1 : (2 : ℤ) ^ j = 8 * (2 : ℤ) ^ (j + 2 - 5) := by
      conv_lhs => rw [show j = (j + 2 - 5) + 3 by omega, pow_add]
      ring
    have h2 : (2 : ℤ) ^ (j + 4 - 5) = 4 * (2 : ℤ) ^ (j + 2 - 5) := by
      rw [show j + 4 - 5 = (j + 2 - 5) + 2 by omega, pow_add]; ring
    have h3 : (2 : ℤ) ^ (j + 3 - 5) = 2 * (2 : ℤ) ^ (j + 2 - 5) := by
      rw [show j + 3 - 5 = (j + 2 - 5) + 1 by omega, pow_succ]; ring
    rw [h1, h2, h3]; push_cast; ring

private lemma A339029_closed : ∀ m : ℕ, 7 ≤ m →
    A339029 m = (9 * (m : ℤ) ^ 3 + 84 * (m : ℤ) ^ 2 + 367 * (m : ℤ) + 588) * (2 : ℤ) ^ (m - 7) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases eq_or_ne m 7 with rfl | h7
    · decide
    rcases eq_or_ne m 8 with rfl | h8
    · decide
    rcases eq_or_ne m 9 with rfl | h9
    · decide
    rcases eq_or_ne m 10 with rfl | h10
    · decide
    set j := m - 7
    have hm_eq : m = j + 7 := by omega
    rw [hm_eq, A339029, ih (j + 6) (by omega) (by omega), ih (j + 5) (by omega) (by omega),
      ih (j + 4) (by omega) (by omega), ih (j + 3) (by omega) (by omega)]
    have h1 : (2 : ℤ) ^ j = 16 * (2 : ℤ) ^ (j + 3 - 7) := by
      conv_lhs => rw [show j = (j + 3 - 7) + 4 by omega, pow_add]
      ring
    have h2 : (2 : ℤ) ^ (j + 6 - 7) = 8 * (2 : ℤ) ^ (j + 3 - 7) := by
      rw [show j + 6 - 7 = (j + 3 - 7) + 3 by omega, pow_add]; ring
    have h3 : (2 : ℤ) ^ (j + 5 - 7) = 4 * (2 : ℤ) ^ (j + 3 - 7) := by
      rw [show j + 5 - 7 = (j + 3 - 7) + 2 by omega, pow_add]; ring
    have h4 : (2 : ℤ) ^ (j + 4 - 7) = 2 * (2 : ℤ) ^ (j + 3 - 7) := by
      rw [show j + 4 - 7 = (j + 3 - 7) + 1 by omega, pow_succ]; ring
    rw [h1, h2, h3, h4]; push_cast; ring

-- Relating A333650 n (n - e) to base sums of F
private lemma baseRow_1 : baseRow 1 = {0} := by decide
private lemma baseRow_2 : baseRow 2 = {0, 1} := by decide
private lemma baseRow_3 : baseRow 3 = {0, 1, 2} := by decide
private lemma baseRow_4 : baseRow 4 = {0, 1, 2, 3} := by decide

private lemma A333650_excess1 (n : ℕ) (hn : 2 ≤ n) :
    A333650 n (n - 1) = F {0} 1 (n - 2) + F ({0, 1} : Finset ℤ) 0 (n - 2) := by
  rw [show n - 1 = (n - 2) + 1 by omega, card_dominoTowers_succ]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hb ⊢; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), baseRow_1, baseRow_2]
    unfold F
    rw [show n - 1 = n - 2 + 1 by omega, show n - 2 = n - 2 + 0 by omega]
  · intro b hb hnot
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hb hnot
    exact cnt_eq_zero_of_lt (n - 2) (n - b) _ (by omega)

private lemma A333650_excess2 (n : ℕ) (hn : 3 ≤ n) :
    A333650 n (n - 2) =
      F {0} 2 (n - 3) + F ({0, 1} : Finset ℤ) 1 (n - 3) + F ({0, 2} : Finset ℤ) 0 (n - 3) := by
  rw [show n - 2 = (n - 3) + 1 by omega, card_dominoTowers_succ]
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hb ⊢; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      baseRow_1, baseRow_2, baseRow_3, ← F_012_eq_F_02]
    unfold F
    rw [show n - 1 = n - 3 + 2 by omega, show n - 2 = n - 3 + 1 by omega,
      show n - 3 = n - 3 + 0 by omega]
    ring
  · intro b hb hnot
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hb hnot
    exact cnt_eq_zero_of_lt (n - 3) (n - b) _ (by omega)

private lemma A333650_excess3 (n : ℕ) (hn : 4 ≤ n) :
    A333650 n (n - 3) =
      F {0} 3 (n - 4) + F ({0, 1} : Finset ℤ) 2 (n - 4) +
      F ({0, 2} : Finset ℤ) 1 (n - 4) + F ({0, 1, 2, 3} : Finset ℤ) 0 (n - 4) := by
  rw [show n - 3 = (n - 4) + 1 by omega, card_dominoTowers_succ]
  have hsub : ({1, 2, 3, 4} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hb ⊢; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
      baseRow_1, baseRow_2, baseRow_3, baseRow_4, ← F_012_eq_F_02]
    unfold F
    rw [show n - 1 = n - 4 + 3 by omega, show n - 2 = n - 4 + 2 by omega,
      show n - 3 = n - 4 + 1 by omega, show n - 4 = n - 4 + 0 by omega]
    ring
  · intro b hb hnot
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hb hnot
    exact cnt_eq_zero_of_lt (n - 4) (n - b) _ (by omega)

private lemma part2 : ∀ n : ℕ, 2 ≤ n → (A333650 n (n - 1) : ℤ) = A339252 (n - 2) := by
  intro n hn
  rw [A333650_excess1 n hn]
  set r := n - 2
  by_cases hr : r < 2
  · interval_cases r
    · rw [F_0_e1_small.1, F_01_e0]; decide
    · rw [F_0_e1_small.2.1, F_01_e0]; decide
  · push_cast
    rw [F_0_e1_closed r (by omega), F_01_e0, if_neg (by omega), A339252_closed r (by omega)]
    push_cast
    have hpow : (2 : ℤ) ^ (r - 1) = 2 * (2 : ℤ) ^ (r - 2) := by
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]; ring
    rw [hpow]; ring

private lemma part3 : ∀ n : ℕ, 3 ≤ n → (A333650 n (n - 2) : ℤ) = A339254 (n - 3) := by
  intro n hn
  rw [A333650_excess2 n hn]
  set r := n - 3
  by_cases hr : r < 5
  · interval_cases r
    · rw [F_0_e2_small.1, F_01_e1_small.1, F_02_e0]; decide
    · rw [F_0_e2_small.2.1, F_01_e1_small.2.1, F_02_e0]; decide
    · rw [F_0_e2_small.2.2.1, F_01_e1_small.2.2, F_02_e0]; decide
    · have ha : F ({0, 1} : Finset ℤ) 1 3 = 35 := by
        have : (F ({0, 1} : Finset ℤ) 1 3 : ℤ) = 35 := by rw [F_01_e1_closed 3 le_rfl]; norm_num
        exact_mod_cast this
      rw [F_0_e2_small.2.2.2.1, ha, F_02_e0]; decide
    · have ha : F ({0, 1} : Finset ℤ) 1 4 = 88 := by
        have : (F ({0, 1} : Finset ℤ) 1 4 : ℤ) = 88 := by rw [F_01_e1_closed 4 (by omega)]; norm_num
        exact_mod_cast this
      rw [F_0_e2_small.2.2.2.2, ha, F_02_e0]; decide
  · suffices h2 : 2 * ((F {0} 2 r + F ({0, 1} : Finset ℤ) 1 r + F ({0, 2} : Finset ℤ) 0 r : ℕ) : ℤ) =
        2 * A339254 r by linarith
    push_cast
    have hmul : 2 * ((F {0} 2 r : ℤ) + (F ({0, 1} : Finset ℤ) 1 r : ℤ) + (F ({0, 2} : Finset ℤ) 0 r : ℤ)) =
        2 * (F {0} 2 r : ℤ) + 2 * (F ({0, 1} : Finset ℤ) 1 r : ℤ) + 2 * (F ({0, 2} : Finset ℤ) 0 r : ℤ) := by ring
    rw [hmul, F_0_e2_closed r (by omega), F_01_e1_closed r (by omega),
      F_02_e0, if_neg (by omega), A339254_closed r (by omega)]
    push_cast
    have h1 : (2 : ℤ) ^ (r - 4) = 2 * (2 : ℤ) ^ (r - 5) := by
      rw [show r - 4 = (r - 5) + 1 by omega, pow_succ]; ring
    have h2 : (2 : ℤ) ^ (r - 3) = 4 * (2 : ℤ) ^ (r - 5) := by
      rw [show r - 3 = (r - 5) + 2 by omega, pow_add]; ring
    have h3 : (2 : ℤ) ^ (r - 1) = 16 * (2 : ℤ) ^ (r - 5) := by
      rw [show r - 1 = (r - 5) + 4 by omega, pow_add]; ring
    rw [h1, h2, h3]; ring

private lemma part4 : ∀ n : ℕ, 4 ≤ n → (A333650 n (n - 3) : ℤ) = A339029 (n - 4) := by
  intro n hn
  rw [A333650_excess3 n hn]
  set r := n - 4
  by_cases hr : r < 7
  · interval_cases r
    · rw [F_0_e3_small.1, F_01_e2_small.1, F_02_e1_small.1, F_0123_e0]; decide
    · rw [F_0_e3_small.2.1, F_01_e2_small.2.1, F_02_e1_small.2.1, F_0123_e0]; decide
    · rw [F_0_e3_small.2.2.1, F_01_e2_small.2.2.1, F_02_e1_small.2.2, F_0123_e0]; decide
    · have hb : F ({0, 2} : Finset ℤ) 1 3 = 62 := by
        have : (F ({0, 2} : Finset ℤ) 1 3 : ℤ) = 62 := by rw [F_02_e1_closed 3 le_rfl]; norm_num
        exact_mod_cast this
      rw [F_0_e3_small.2.2.2.1, F_01_e2_small.2.2.2.1, hb, F_0123_e0]; decide
    · have hb : F ({0, 2} : Finset ℤ) 1 4 = 148 := by
        have : (F ({0, 2} : Finset ℤ) 1 4 : ℤ) = 148 := by rw [F_02_e1_closed 4 (by omega)]; norm_num
        exact_mod_cast this
      rw [F_0_e3_small.2.2.2.2.1, F_01_e2_small.2.2.2.2, hb, F_0123_e0]; decide
    · have ha : F ({0, 1} : Finset ℤ) 2 5 = 575 := by
        have : 2 * (F ({0, 1} : Finset ℤ) 2 5 : ℤ) = 2 * 575 := by rw [F_01_e2_closed 5 le_rfl]; norm_num
        omega
      have hb : F ({0, 2} : Finset ℤ) 1 5 = 344 := by
        have : (F ({0, 2} : Finset ℤ) 1 5 : ℤ) = 344 := by rw [F_02_e1_closed 5 (by omega)]; norm_num
        exact_mod_cast this
      rw [F_0_e3_small.2.2.2.2.2.1, ha, hb, F_0123_e0]; decide
    · have ha : F ({0, 1} : Finset ℤ) 2 6 = 1534 := by
        have : 2 * (F ({0, 1} : Finset ℤ) 2 6 : ℤ) = 2 * 1534 := by rw [F_01_e2_closed 6 (by omega)]; norm_num
        omega
      have hb : F ({0, 2} : Finset ℤ) 1 6 = 784 := by
        have : (F ({0, 2} : Finset ℤ) 1 6 : ℤ) = 784 := by rw [F_02_e1_closed 6 (by omega)]; norm_num
        exact_mod_cast this
      rw [F_0_e3_small.2.2.2.2.2.2, ha, hb, F_0123_e0]; decide
  · suffices h2 : 2 * ((F {0} 3 r + F ({0, 1} : Finset ℤ) 2 r + F ({0, 2} : Finset ℤ) 1 r +
        F ({0, 1, 2, 3} : Finset ℤ) 0 r : ℕ) : ℤ) = 2 * A339029 r by linarith
    push_cast
    have hmul : 2 * ((F {0} 3 r : ℤ) + (F ({0, 1} : Finset ℤ) 2 r : ℤ) +
        (F ({0, 2} : Finset ℤ) 1 r : ℤ) + (F ({0, 1, 2, 3} : Finset ℤ) 0 r : ℤ)) =
        2 * (F {0} 3 r : ℤ) + 2 * (F ({0, 1} : Finset ℤ) 2 r : ℤ) +
        2 * (F ({0, 2} : Finset ℤ) 1 r : ℤ) + 2 * (F ({0, 1, 2, 3} : Finset ℤ) 0 r : ℤ) := by ring
    rw [hmul, F_0_e3_closed r (by omega), F_01_e2_closed r (by omega),
      F_02_e1_closed r (by omega), F_0123_e0, if_neg (by omega), A339029_closed r (by omega)]
    push_cast
    have h1 : (2 : ℤ) ^ (r - 6) = 2 * (2 : ℤ) ^ (r - 7) := by
      rw [show r - 6 = (r - 7) + 1 by omega, pow_succ]; ring
    have h2 : (2 : ℤ) ^ (r - 5) = 4 * (2 : ℤ) ^ (r - 7) := by
      rw [show r - 5 = (r - 7) + 2 by omega, pow_add]; ring
    have h3 : (2 : ℤ) ^ (r - 2) = 32 * (2 : ℤ) ^ (r - 7) := by
      rw [show r - 2 = (r - 7) + 5 by omega, pow_add]; ring
    have h4 : (2 : ℤ) ^ (r - 1) = 64 * (2 : ℤ) ^ (r - 7) := by
      rw [show r - 1 = (r - 7) + 6 by omega, pow_add]; ring
    rw [h1, h2, h3, h4]; ring

theorem solve : type_of% @OMA.S_oeis_a333650.main :=
  ⟨part1, part2, part3, part4⟩

end A333650Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a333650.main :=
  A333650Proof.solve
