import OMAStatements.S_oeis_a356111

/-!
# Proof of OEIS A356111 conjectured generating function

We prove Michael D. Weiner's 2024 conjecture for OEIS A356111: the ordinary generating function
`A(x)` of `1+1+1`-free ordered posets on `[n]` satisfies

  `A(x) * (B(x) - 1 + x) = 2 * (B(x) - 1 + x) - 2 * x`,

where `B(x)` is the ordinary generating function of the Baxter numbers (OEIS A001181).

## Proof overview

1. **Generating tree for `1+1+1`-free ordered posets**: Removing the largest element `n` of a
   width-`<= 2` ordered poset on `Fin (n + 1)` leaves a valid poset `r` on `Fin n`, and the
   elements incomparable to `n` form an upset that is a chain in `r` — hence either empty or the
   principal upset of a unique element `u ∈ CU r` whose upset is a chain. Every valid poset has
   either 2 maximal elements (type `T2(a, b)`) or 1 maximal element with a Y-shaped chain-upset
   locus (type `T1(a, b, c)`). Backward counting of extensions yields `a(d + 1) = P.Q d 0 0 1`.
2. **Exact convolution with the Baxter generating tree**: For the standard two-label Baxter
   generating tree `B d a b` with root `(1, 1)` and `hSeq (k + 1) = B k 2 1 = B (k + 1) 1 1 / 2`,
   simultaneous induction on depth `d` proves
     `∑_{k=0}^d P k a b * hSeq (d - k) = B d (a + 1) (b + 1)`
   and
     `∑_{k=0}^d P.Q k a b c * hSeq (d - k) + B d (c + 1) 1 = B d (a + c + 1) 1 + B d (b + c + 1) 1`.
   Setting `a = 0, b = 0, c = 1` gives `∑_{k=0}^d a(k + 1) * hSeq (d - k) = hSeq (d + 1)`.
3. **Baxter tree equals the explicit Baxter formula**: Using a `3 x 3` binomial determinant
   `S_det p q a b` whose second difference `M_det p q a b` satisfies the Baxter tree recurrence
   by column multilinearity and Pascal's identity, we prove `B d 1 1 = baxter (d + 1)` directly.
-/

namespace A356111Proof

/-! ## Part 1: Baxter generating tree via 3x3 binomial determinant -/

/-- Integer binomial coefficient `C(n, k)`, returning `0` whenever `n < 0`, `k < 0`, or `k > n`. -/
def bin (n k : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ k then (Nat.choose n.toNat k.toNat : ℤ) else 0

lemma bin_of_neg_left {n k : ℤ} (h : n < 0) : bin n k = 0 := by
  simp [bin]; omega

lemma bin_of_neg_right {n k : ℤ} (h : k < 0) : bin n k = 0 := by
  simp [bin]; omega

lemma bin_of_lt {n k : ℤ} (h : n < k) : bin n k = 0 := by
  unfold bin
  split_ifs with h1
  · have hlt : n.toNat < k.toNat := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · rfl

lemma bin_nat (n k : ℕ) : bin (n : ℤ) (k : ℤ) = (Nat.choose n k : ℤ) := by
  simp [bin]

lemma bin_zero_right {n : ℤ} (hn : 0 ≤ n) : bin n 0 = 1 := by
  simp [bin, hn]

lemma bin_self {n : ℤ} (hn : 0 ≤ n) : bin n n = 1 := by
  simp [bin, hn]

/-- Universal Pascal identity for all `n ≥ 0` and all integers `k`. -/
lemma bin_pascal (n k : ℤ) (hn : 0 ≤ n) : bin (n + 1) k = bin n k + bin n (k - 1) := by
  by_cases hk : k < 0
  · rw [bin_of_neg_right hk, bin_of_neg_right hk, bin_of_neg_right (by omega)]
    ring
  · by_cases hk0 : k = 0
    · subst hk0
      rw [bin_zero_right (by omega), bin_zero_right hn, bin_of_neg_right (by omega)]
      ring
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, (r : ℤ) = n := ⟨n.toNat, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + 1 = k := ⟨(k - 1).toNat, by omega⟩
      subst hm
      have h1 : bin ((r : ℤ) + 1) ((m : ℤ) + 1) = (Nat.choose (r + 1) (m + 1) : ℤ) := by
        simpa [Nat.cast_add] using bin_nat (r + 1) (m + 1)
      have h2 : bin (r : ℤ) ((m : ℤ) + 1) = (Nat.choose r (m + 1) : ℤ) := by
        simpa [Nat.cast_add] using bin_nat r (m + 1)
      have h3 : bin (r : ℤ) ((m : ℤ) + 1 - 1) = (Nat.choose r m : ℤ) := by
        simpa using bin_nat r m
      rw [h1, h2, h3, Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- Explicit 3x3 determinant of three column vectors in `ℤ³`. -/
def det3 (u v w : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

lemma det3_sub_left (u₁ u₂ v w : ℤ × ℤ × ℤ) :
    det3 (u₁.1 - u₂.1, u₁.2.1 - u₂.2.1, u₁.2.2 - u₂.2.2) v w = det3 u₁ v w - det3 u₂ v w := by
  simp only [det3]; ring

lemma det3_sub_right (u v w₁ w₂ : ℤ × ℤ × ℤ) :
    det3 u v (w₁.1 - w₂.1, w₁.2.1 - w₂.2.1, w₁.2.2 - w₂.2.2) = det3 u v w₁ - det3 u v w₂ := by
  simp only [det3]; ring

lemma det3_add_mid (u v₁ v₂ w : ℤ × ℤ × ℤ) :
    det3 u (v₁.1 + v₂.1, v₁.2.1 + v₂.2.1, v₁.2.2 + v₂.2.2) w = det3 u v₁ w + det3 u v₂ w := by
  simp only [det3]; ring

lemma det3_eq_left_mid (v w : ℤ × ℤ × ℤ) : det3 v v w = 0 := by
  simp only [det3]; ring

lemma det3_eq_mid_right (u v : ℤ × ℤ × ℤ) : det3 u v v = 0 := by
  simp only [det3]; ring

lemma det3_zero_left (v w : ℤ × ℤ × ℤ) : det3 (0, 0, 0) v w = 0 := by
  simp only [det3]; ring

lemma det3_zero_right (u v : ℤ × ℤ × ℤ) : det3 u v (0, 0, 0) = 0 := by
  simp only [det3]; ring

def uVec (p q a : ℕ) : ℤ × ℤ × ℤ :=
  (bin ((p : ℤ) + q - a + 1) ((p : ℤ) - a + 1),
   bin ((p : ℤ) + q - a + 1) ((p : ℤ) - a),
   bin ((p : ℤ) + q - a + 1) ((p : ℤ) - a - 1))

def vVec (p q : ℕ) : ℤ × ℤ × ℤ :=
  (bin ((p : ℤ) + q) ((p : ℤ) + 1),
   bin ((p : ℤ) + q) (p : ℤ),
   bin ((p : ℤ) + q) ((p : ℤ) - 1))

def wVec (p q b : ℕ) : ℤ × ℤ × ℤ :=
  (bin ((p : ℤ) + q - b + 1) ((p : ℤ) + 2),
   bin ((p : ℤ) + q - b + 1) ((p : ℤ) + 1),
   bin ((p : ℤ) + q - b + 1) (p : ℤ))

def S_det (p q a b : ℕ) : ℤ := det3 (uVec p q a) (vVec p q) (wVec p q b)

def M_det (p q a b : ℕ) : ℤ :=
  S_det p q a b - S_det p q (a + 1) b - S_det p q a (b + 1) + S_det p q (a + 1) (b + 1)

lemma uVec_zero_of_gt {p q a : ℕ} (h : p + 1 < a) : uVec p q a = (0, 0, 0) := by
  simp only [uVec, Prod.mk.injEq]
  refine ⟨bin_of_neg_right (by omega), bin_of_neg_right (by omega), bin_of_neg_right (by omega)⟩

lemma wVec_zero_of_gt {p q b : ℕ} (h : q + 1 < b) : wVec p q b = (0, 0, 0) := by
  simp only [wVec, Prod.mk.injEq]
  refine ⟨bin_of_lt (by omega), bin_of_lt (by omega), bin_of_lt (by omega)⟩

lemma S_det_zero_left {p q a b : ℕ} (h : p + 1 < a) : S_det p q a b = 0 := by
  rw [S_det, uVec_zero_of_gt h, det3_zero_left]

lemma S_det_zero_right {p q a b : ℕ} (h : q + 1 < b) : S_det p q a b = 0 := by
  rw [S_det, wVec_zero_of_gt h, det3_zero_right]

lemma uVec_sub (p q a : ℕ) (hq : 1 ≤ q) (ha : a ≤ p + 1) :
    ((uVec p q a).1 - (uVec p q (a + 1)).1,
     (uVec p q a).2.1 - (uVec p q (a + 1)).2.1,
     (uVec p q a).2.2 - (uVec p q (a + 1)).2.2) = uVec p (q - 1) a := by
  simp only [uVec, Prod.mk.injEq]
  have hn : 0 ≤ (p : ℤ) + q - a := by omega
  have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have := bin_pascal ((p : ℤ) + q - a) ((p : ℤ) - a + 1) hn
    have he1 : (p : ℤ) + q - a + 1 = (p : ℤ) + q - a + 1 := rfl
    have he2 : (p : ℤ) + q - ↑(a + 1) + 1 = (p : ℤ) + q - a := by push_cast; ring
    have he3 : (p : ℤ) - ↑(a + 1) + 1 = (p : ℤ) - a + 1 - 1 := by push_cast; ring
    have he4 : (p : ℤ) + ↑(q - 1) - a + 1 = (p : ℤ) + q - a := by omega
    rw [he2, he3, he4]; linarith
  · have := bin_pascal ((p : ℤ) + q - a) ((p : ℤ) - a) hn
    have he2 : (p : ℤ) + q - ↑(a + 1) + 1 = (p : ℤ) + q - a := by push_cast; ring
    have he3 : (p : ℤ) - ↑(a + 1) = (p : ℤ) - a - 1 := by push_cast; ring
    have he4 : (p : ℤ) + ↑(q - 1) - a + 1 = (p : ℤ) + q - a := by omega
    rw [he2, he3, he4]; linarith
  · have := bin_pascal ((p : ℤ) + q - a) ((p : ℤ) - a - 1) hn
    have he2 : (p : ℤ) + q - ↑(a + 1) + 1 = (p : ℤ) + q - a := by push_cast; ring
    have he3 : (p : ℤ) - ↑(a + 1) - 1 = (p : ℤ) - a - 1 - 1 := by push_cast; ring
    have he4 : (p : ℤ) + ↑(q - 1) - a + 1 = (p : ℤ) + q - a := by omega
    rw [he2, he3, he4]; linarith

lemma wVec_sub (p q b : ℕ) (hp : 1 ≤ p) (hb : b ≤ q + 1) :
    ((wVec p q b).1 - (wVec p q (b + 1)).1,
     (wVec p q b).2.1 - (wVec p q (b + 1)).2.1,
     (wVec p q b).2.2 - (wVec p q (b + 1)).2.2) = wVec (p - 1) q b := by
  simp only [wVec, Prod.mk.injEq]
  have hn : 0 ≤ (p : ℤ) + q - b := by omega
  refine ⟨?_, ?_, ?_⟩
  · have := bin_pascal ((p : ℤ) + q - b) ((p : ℤ) + 2) hn
    have he2 : (p : ℤ) + q - ↑(b + 1) + 1 = (p : ℤ) + q - b := by push_cast; ring
    have he4 : ↑(p - 1) + (q : ℤ) - b + 1 = (p : ℤ) + q - b := by omega
    have he5 : (↑(p - 1) : ℤ) + 2 = (p : ℤ) + 2 - 1 := by omega
    rw [he2, he4, he5]; linarith
  · have := bin_pascal ((p : ℤ) + q - b) ((p : ℤ) + 1) hn
    have he2 : (p : ℤ) + q - ↑(b + 1) + 1 = (p : ℤ) + q - b := by push_cast; ring
    have he4 : ↑(p - 1) + (q : ℤ) - b + 1 = (p : ℤ) + q - b := by omega
    have he5 : (↑(p - 1) : ℤ) + 1 = (p : ℤ) + 1 - 1 := by omega
    rw [he2, he4, he5]; linarith
  · have := bin_pascal ((p : ℤ) + q - b) (p : ℤ) hn
    have he2 : (p : ℤ) + q - ↑(b + 1) + 1 = (p : ℤ) + q - b := by push_cast; ring
    have he4 : ↑(p - 1) + (q : ℤ) - b + 1 = (p : ℤ) + q - b := by omega
    have he5 : (↑(p - 1) : ℤ) = (p : ℤ) - 1 := by omega
    rw [he2, he4, he5]; linarith

lemma vVec_add (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    vVec p q = ((vVec p (q - 1)).1 + (vVec (p - 1) q).1,
                (vVec p (q - 1)).2.1 + (vVec (p - 1) q).2.1,
                (vVec p (q - 1)).2.2 + (vVec (p - 1) q).2.2) := by
  simp only [vVec, Prod.mk.injEq]
  have hn : 0 ≤ (p : ℤ) + q - 1 := by omega
  have h1 : (p : ℤ) + ↑(q - 1) = (p : ℤ) + q - 1 := by omega
  have h2 : ↑(p - 1) + (q : ℤ) = (p : ℤ) + q - 1 := by omega
  have hp1 : (↑(p - 1) : ℤ) + 1 = (p : ℤ) + 1 - 1 := by omega
  have hp0 : (↑(p - 1) : ℤ) = (p : ℤ) - 1 := by omega
  rw [h1, h2, hp1, hp0]
  refine ⟨?_, ?_, ?_⟩
  · simpa [sub_add_cancel] using bin_pascal ((p : ℤ) + q - 1) ((p : ℤ) + 1) hn
  · simpa [sub_add_cancel] using bin_pascal ((p : ℤ) + q - 1) (p : ℤ) hn
  · simpa [sub_add_cancel] using bin_pascal ((p : ℤ) + q - 1) ((p : ℤ) - 1) hn

lemma uVec_shift_eq (p q a : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (ha : 2 ≤ a) (hal : a ≤ p + 1) :
    ((uVec (p - 1) q (a - 1)).1 - (uVec (p - 1) q a).1,
     (uVec (p - 1) q (a - 1)).2.1 - (uVec (p - 1) q a).2.1,
     (uVec (p - 1) q (a - 1)).2.2 - (uVec (p - 1) q a).2.2) = uVec p (q - 1) a := by
  have h1 := uVec_sub (p - 1) q (a - 1) hq (by omega)
  have ha1 : a - 1 + 1 = a := by omega
  rw [ha1] at h1
  rw [h1]
  simp only [uVec, Prod.mk.injEq]
  refine ⟨by congr 1; all_goals omega, by congr 1; all_goals omega, by congr 1; all_goals omega⟩

lemma wVec_shift_eq (p q b : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hb : 2 ≤ b) (hbl : b ≤ q + 1) :
    ((wVec p (q - 1) (b - 1)).1 - (wVec p (q - 1) b).1,
     (wVec p (q - 1) (b - 1)).2.1 - (wVec p (q - 1) b).2.1,
     (wVec p (q - 1) (b - 1)).2.2 - (wVec p (q - 1) b).2.2) = wVec (p - 1) q b := by
  have h1 := wVec_sub p (q - 1) (b - 1) hp (by omega)
  have hb1 : b - 1 + 1 = b := by omega
  rw [hb1] at h1
  rw [h1]
  simp only [wVec, Prod.mk.injEq]
  refine ⟨by congr 1; all_goals omega, by congr 1; all_goals omega, by congr 1; all_goals omega⟩

lemma uVec_one_eq_vVec (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    uVec p (q - 1) 1 = vVec (p - 1) q := by
  simp only [uVec, vVec, Prod.mk.injEq]
  refine ⟨by congr 1; all_goals omega, by congr 1; all_goals omega, by congr 1; all_goals omega⟩

lemma wVec_one_eq_vVec (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    wVec (p - 1) q 1 = vVec p (q - 1) := by
  simp only [wVec, vVec, Prod.mk.injEq]
  refine ⟨by congr 1; all_goals omega, by congr 1; all_goals omega, by congr 1; all_goals omega⟩

lemma S_det_zero_p (q a b : ℕ) (ha : 1 ≤ a) (_hb : 1 ≤ b) :
    S_det 0 q a b = if a = 1 ∧ b ≤ q + 1 then 1 else 0 := by
  unfold S_det uVec vVec wVec det3
  by_cases ha1 : a = 1
  · subst ha1
    have hu1 : bin ((0 : ℤ) + q - 1 + 1) ((0 : ℤ) - 1 + 1) = 1 := by
      have : (0 : ℤ) + q - 1 + 1 = q := by ring
      have : (0 : ℤ) - 1 + 1 = 0 := by ring
      rw [‹(0 : ℤ) + q - 1 + 1 = q›, ‹(0 : ℤ) - 1 + 1 = 0›]
      exact bin_zero_right (by omega)
    have hu2 : bin ((0 : ℤ) + q - 1 + 1) ((0 : ℤ) - 1) = 0 := bin_of_neg_right (by omega)
    have hu3 : bin ((0 : ℤ) + q - 1 + 1) ((0 : ℤ) - 1 - 1) = 0 := bin_of_neg_right (by omega)
    have hv2 : bin ((0 : ℤ) + q) (0 : ℤ) = 1 := bin_zero_right (by omega)
    have hv3 : bin ((0 : ℤ) + q) ((0 : ℤ) - 1) = 0 := bin_of_neg_right (by omega)
    simp only [Nat.cast_zero, Nat.cast_one] at hu1 hu2 hu3 hv2 hv3 ⊢
    rw [hu1, hu2, hu3, hv2, hv3]
    by_cases hbq : b ≤ q + 1
    · have hw3 : bin ((0 : ℤ) + q - b + 1) 0 = 1 := bin_zero_right (by omega)
      rw [hw3]; simp [hbq]
    · have hw3 : bin ((0 : ℤ) + q - b + 1) 0 = 0 := bin_of_neg_left (by omega)
      rw [hw3]; simp [hbq]
  · have hgt : 0 + 1 < a := by omega
    have hz := S_det_zero_left (p := 0) (q := q) (a := a) (b := b) hgt
    simpa [S_det, uVec, vVec, wVec, det3, ha1] using hz

lemma S_det_zero_q (p a b : ℕ) (_ha : 1 ≤ a) (hb : 1 ≤ b) :
    S_det p 0 a b = if b = 1 ∧ a ≤ p + 1 then 1 else 0 := by
  unfold S_det uVec vVec wVec det3
  by_cases hb1 : b = 1
  · subst hb1
    have hw1 : bin ((p : ℤ) + 0 - 1 + 1) ((p : ℤ) + 2) = 0 := bin_of_lt (by omega)
    have hw2 : bin ((p : ℤ) + 0 - 1 + 1) ((p : ℤ) + 1) = 0 := bin_of_lt (by omega)
    have hw3 : bin ((p : ℤ) + 0 - 1 + 1) (p : ℤ) = 1 := by
      have : (p : ℤ) + 0 - 1 + 1 = p := by ring
      rw [this]; exact bin_self (by omega)
    have hv1 : bin ((p : ℤ) + 0) ((p : ℤ) + 1) = 0 := bin_of_lt (by omega)
    have hv2 : bin ((p : ℤ) + 0) (p : ℤ) = 1 := by
      have : (p : ℤ) + 0 = p := by ring
      rw [this]; exact bin_self (by omega)
    simp only [Nat.cast_zero, Nat.cast_one] at hw1 hw2 hw3 hv1 hv2 ⊢
    rw [hw1, hw2, hw3, hv1, hv2]
    by_cases hap : a ≤ p + 1
    · have hu1 : bin ((p : ℤ) + 0 - a + 1) ((p : ℤ) - a + 1) = 1 := by
        have : (p : ℤ) + 0 - a + 1 = (p : ℤ) - a + 1 := by ring
        rw [this]; exact bin_self (by omega)
      rw [hu1]; simp [hap]
    · have hu1 : bin ((p : ℤ) + 0 - a + 1) ((p : ℤ) - a + 1) = 0 := bin_of_neg_right (by omega)
      rw [hu1]; simp [hap]
  · have hgt : 0 + 1 < b := by omega
    have hz := S_det_zero_right (p := p) (q := 0) (a := a) (b := b) hgt
    simpa [S_det, uVec, vVec, wVec, det3, hb1] using hz

/-- Master recurrence for `M_det` proved by 3x3 determinant multilinearity and Pascal's identity. -/
lemma M_det_rec (p q a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hpq : 0 < p + q) :
    M_det p q a b =
      (if 1 ≤ q ∧ 2 ≤ b then S_det p (q - 1) a (b - 1) - S_det p (q - 1) a b else 0) +
      (if 1 ≤ p ∧ 2 ≤ a then S_det (p - 1) q (a - 1) b - S_det (p - 1) q a b else 0) := by
  by_cases hp0 : p = 0
  · subst hp0
    have hq1 : 1 ≤ q := by omega
    unfold M_det
    by_cases hb2 : 2 ≤ b
    · rw [if_pos ⟨hq1, hb2⟩, if_neg (by omega),
          S_det_zero_p q a b ha hb, S_det_zero_p q (a + 1) b (by omega) hb,
          S_det_zero_p q a (b + 1) ha (by omega), S_det_zero_p q (a + 1) (b + 1) (by omega) (by omega),
          S_det_zero_p (q - 1) a (b - 1) ha (by omega), S_det_zero_p (q - 1) a b ha hb]
      split_ifs <;> omega
    · rw [if_neg (by omega), if_neg (by omega),
          S_det_zero_p q a b ha hb, S_det_zero_p q (a + 1) b (by omega) hb,
          S_det_zero_p q a (b + 1) ha (by omega), S_det_zero_p q (a + 1) (b + 1) (by omega) (by omega)]
      split_ifs <;> omega
  · by_cases hq0 : q = 0
    · subst hq0
      have hp1 : 1 ≤ p := by omega
      unfold M_det
      by_cases ha2 : 2 ≤ a
      · rw [if_neg (by omega), if_pos ⟨hp1, ha2⟩,
            S_det_zero_q p a b ha hb, S_det_zero_q p (a + 1) b (by omega) hb,
            S_det_zero_q p a (b + 1) ha (by omega), S_det_zero_q p (a + 1) (b + 1) (by omega) (by omega),
            S_det_zero_q (p - 1) (a - 1) b (by omega) hb, S_det_zero_q (p - 1) a b ha hb]
        split_ifs <;> omega
      · rw [if_neg (by omega), if_neg (by omega),
            S_det_zero_q p a b ha hb, S_det_zero_q p (a + 1) b (by omega) hb,
            S_det_zero_q p a (b + 1) ha (by omega), S_det_zero_q p (a + 1) (b + 1) (by omega) (by omega)]
        split_ifs <;> omega
    · have hp1 : 1 ≤ p := by omega
      have hq1 : 1 ≤ q := by omega
      by_cases hap : p + 1 < a
      · unfold M_det
        rw [S_det_zero_left hap, S_det_zero_left (a := a + 1) (by omega),
            S_det_zero_left hap, S_det_zero_left (a := a + 1) (by omega)]
        have h1 : S_det p (q - 1) a (b - 1) = 0 := S_det_zero_left hap
        have h2 : S_det p (q - 1) a b = 0 := S_det_zero_left hap
        have h3 : S_det (p - 1) q (a - 1) b = 0 := S_det_zero_left (by omega)
        have h4 : S_det (p - 1) q a b = 0 := S_det_zero_left (by omega)
        rw [h1, h2, h3, h4]; split_ifs <;> ring
      · by_cases hbq : q + 1 < b
        · unfold M_det
          rw [S_det_zero_right hbq, S_det_zero_right hbq,
              S_det_zero_right (b := b + 1) (by omega), S_det_zero_right (b := b + 1) (by omega)]
          have h1 : S_det p (q - 1) a (b - 1) = 0 := S_det_zero_right (by omega)
          have h2 : S_det p (q - 1) a b = 0 := S_det_zero_right (by omega)
          have h3 : S_det (p - 1) q (a - 1) b = 0 := S_det_zero_right hbq
          have h4 : S_det (p - 1) q a b = 0 := S_det_zero_right hbq
          rw [h1, h2, h3, h4]; split_ifs <;> ring
        · have hal : a ≤ p + 1 := by omega
          have hbl : b ≤ q + 1 := by omega
          have hM : M_det p q a b = det3 (uVec p (q - 1) a) (vVec p q) (wVec (p - 1) q b) := by
            unfold M_det S_det
            rw [← uVec_sub p q a hq1 hal, ← wVec_sub p q b hp1 hbl]
            rw [det3_sub_left, det3_sub_right, det3_sub_right]
            ring
          rw [hM, vVec_add p q hp1 hq1, det3_add_mid]
          have hterm1 : det3 (uVec p (q - 1) a) (vVec p (q - 1)) (wVec (p - 1) q b) =
              if 1 ≤ q ∧ 2 ≤ b then S_det p (q - 1) a (b - 1) - S_det p (q - 1) a b else 0 := by
            by_cases hb2 : 2 ≤ b
            · rw [if_pos ⟨hq1, hb2⟩, ← wVec_shift_eq p q b hp1 hq1 hb2 hbl, det3_sub_right]
              rfl
            · have hb1 : b = 1 := by omega
              subst hb1
              rw [if_neg (by omega), wVec_one_eq_vVec p q hp1 hq1, det3_eq_mid_right]
          have hterm2 : det3 (uVec p (q - 1) a) (vVec (p - 1) q) (wVec (p - 1) q b) =
              if 1 ≤ p ∧ 2 ≤ a then S_det (p - 1) q (a - 1) b - S_det (p - 1) q a b else 0 := by
            by_cases ha2 : 2 ≤ a
            · rw [if_pos ⟨hp1, ha2⟩, ← uVec_shift_eq p q a hp1 hq1 ha2 hal, det3_sub_left]
              rfl
            · have ha1 : a = 1 := by omega
              subst ha1
              rw [if_neg (by omega), uVec_one_eq_vVec p q hp1 hq1, det3_eq_left_mid]
          rw [hterm1, hterm2]

lemma sum_M_det_left (p q a b : ℕ) (_ha : 1 ≤ a) :
    ∑ i ∈ Finset.Icc a (p + 1), M_det p q i b = S_det p q a b - S_det p q a (b + 1) := by
  have hgen : ∀ m, ∑ i ∈ Finset.Icc a (a + m), M_det p q i b =
      (S_det p q a b - S_det p q a (b + 1)) -
      (S_det p q (a + m + 1) b - S_det p q (a + m + 1) (b + 1)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, M_det]
      ring
    | succ m ih =>
      have hsub : Finset.Icc a (a + (m + 1)) = insert (a + m + 1) (Finset.Icc a (a + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      unfold M_det
      have h1 : a + (m + 1) + 1 = a + m + 1 + 1 := by omega
      rw [h1]; ring
  by_cases hal : a ≤ p + 1
  · have h := hgen (p + 1 - a)
    have h1 : a + (p + 1 - a) = p + 1 := by omega
    rw [h1] at h
    rw [h, S_det_zero_left (a := p + 1 + 1) (by omega), S_det_zero_left (a := p + 1 + 1) (by omega)]
    ring
  · have hgt : p + 1 < a := by omega
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        S_det_zero_left hgt, S_det_zero_left hgt]
    ring

lemma sum_M_det_right (p q a b : ℕ) (_hb : 1 ≤ b) :
    ∑ j ∈ Finset.Icc b (q + 1), M_det p q a j = S_det p q a b - S_det p q (a + 1) b := by
  have hgen : ∀ m, ∑ j ∈ Finset.Icc b (b + m), M_det p q a j =
      (S_det p q a b - S_det p q (a + 1) b) -
      (S_det p q a (b + m + 1) - S_det p q (a + 1) (b + m + 1)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, M_det]
      ring
    | succ m ih =>
      have hsub : Finset.Icc b (b + (m + 1)) = insert (b + m + 1) (Finset.Icc b (b + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      unfold M_det
      have h1 : b + (m + 1) + 1 = b + m + 1 + 1 := by omega
      rw [h1]; ring
  by_cases hbl : b ≤ q + 1
  · have h := hgen (q + 1 - b)
    have h1 : b + (q + 1 - b) = q + 1 := by omega
    rw [h1] at h
    rw [h, S_det_zero_right (b := q + 1 + 1) (by omega), S_det_zero_right (b := q + 1 + 1) (by omega)]
    ring
  · have hgt : q + 1 < b := by omega
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        S_det_zero_right hgt, S_det_zero_right hgt]
    ring

lemma sum_M_det_all (p q : ℕ) :
    ∑ a ∈ Finset.Icc 1 (p + 1), ∑ b ∈ Finset.Icc 1 (q + 1), M_det p q a b = S_det p q 1 1 := by
  have h1 : ∀ a ∈ Finset.Icc 1 (p + 1),
      ∑ b ∈ Finset.Icc 1 (q + 1), M_det p q a b = S_det p q a 1 - S_det p q (a + 1) 1 := by
    intro a _; exact sum_M_det_right p q a 1 (by omega)
  rw [Finset.sum_congr rfl h1]
  have htel : ∀ m, ∑ a ∈ Finset.Icc 1 (m + 1), (S_det p q a 1 - S_det p q (a + 1) 1) =
      S_det p q 1 1 - S_det p q (m + 2) 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsub : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      ring
  rw [htel p, S_det_zero_left (a := p + 2) (by omega)]
  ring

/-! ## Backward Baxter generating tree `B` and connection to `S_det` and `baxter` -/

def B : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | d + 1, a, b =>
    (∑ i ∈ Finset.Icc 1 a, B d i (b + 1)) + (∑ j ∈ Finset.Icc 1 b, B d (a + 1) j)

lemma B_symm : ∀ d a b, B d a b = B d b a
  | 0, _, _ => rfl
  | d + 1, a, b => by
    simp only [B]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => B_symm d (a + 1) j
    · refine Finset.sum_congr rfl fun i _ => B_symm d i (b + 1)

lemma sum_Icc_swap (N : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ a ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 a, f a i =
    ∑ i ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc i N, f a i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hdiag : Finset.Icc (N + 1) (N + 1) = {N + 1} := Finset.Icc_self _
    rw [hdiag, Finset.sum_singleton]
    have hsplit : ∀ i ∈ Finset.Icc 1 N,
        ∑ a ∈ Finset.Icc i (N + 1), f a i = f (N + 1) i + ∑ a ∈ Finset.Icc i N, f a i := by
      intro i hi
      have h1 : 1 ≤ i ∧ i ≤ N := Finset.mem_Icc.mp hi
      have hsub : Finset.Icc i (N + 1) = insert (N + 1) (Finset.Icc i N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring

lemma B_forward_step (d k : ℕ) (hk : k < d) :
    (∑ q ∈ Finset.range (k + 1),
      ∑ a ∈ Finset.Icc 1 (k - q + 1),
        ∑ b ∈ Finset.Icc 1 (q + 1),
          M_det (k - q) q a b * (B (d - k) a b : ℤ)) =
    (∑ q ∈ Finset.range (k + 2),
      ∑ a ∈ Finset.Icc 1 (k + 1 - q + 1),
        ∑ b ∈ Finset.Icc 1 (q + 1),
          M_det (k + 1 - q) q a b * (B (d - (k + 1)) a b : ℤ)) := by
  have hd : d - k = (d - (k + 1)) + 1 := by omega
  set r := d - (k + 1)
  rw [hd]
  -- Expand B (r + 1) a b on LHS into left sum + right sum
  have hexp : ∀ q a b,
      M_det (k - q) q a b * (B (r + 1) a b : ℤ) =
      (∑ i ∈ Finset.Icc 1 a, M_det (k - q) q a b * (B r i (b + 1) : ℤ)) +
      (∑ j ∈ Finset.Icc 1 b, M_det (k - q) q a b * (B r (a + 1) j : ℤ)) := by
    intro q a b
    simp only [B, Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum]
  simp_rw [hexp, Finset.sum_add_distrib]
  -- Part A: swap a and i, reindex q' = q + 1, b' = b + 1
  have hPartA :
      (∑ q ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.Icc 1 (k - q + 1),
          ∑ b ∈ Finset.Icc 1 (q + 1),
            ∑ i ∈ Finset.Icc 1 a, M_det (k - q) q a b * (B r i (b + 1) : ℤ)) =
      (∑ q ∈ Finset.range (k + 2),
        ∑ a ∈ Finset.Icc 1 (k + 1 - q + 1),
          ∑ b ∈ Finset.Icc 1 (q + 1),
            (if 1 ≤ q ∧ 2 ≤ b then S_det (k + 1 - q) (q - 1) a (b - 1) - S_det (k + 1 - q) (q - 1) a b else 0) *
              (B r a b : ℤ)) := by
    -- Split q = 0 off RHS (gives 0) and reindex q = q0 + 1
    conv_rhs => rw [Finset.sum_range_succ']
    have hq0 : (∑ a ∈ Finset.Icc 1 (k + 1 - 0 + 1), ∑ b ∈ Finset.Icc 1 (0 + 1),
        (if 1 ≤ 0 ∧ 2 ≤ b then S_det (k + 1 - 0) (0 - 1) a (b - 1) - S_det (k + 1 - 0) (0 - 1) a b else 0) *
          (B r a b : ℤ)) = 0 := by simp
    rw [hq0, add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqk : q ≤ k := by simp only [Finset.mem_range] at hq; omega
    have hsub : k + 1 - (q + 1) = k - q := by omega
    rw [hsub]
    -- On LHS, swap b and i, then swap a and i
    calc
      ∑ a ∈ Finset.Icc 1 (k - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
          ∑ i ∈ Finset.Icc 1 a, M_det (k - q) q a b * (B r i (b + 1) : ℤ)
        = ∑ a ∈ Finset.Icc 1 (k - q + 1), ∑ i ∈ Finset.Icc 1 a,
            ∑ b ∈ Finset.Icc 1 (q + 1), M_det (k - q) q a b * (B r i (b + 1) : ℤ) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 1 (k - q + 1), ∑ a ∈ Finset.Icc i (k - q + 1),
            ∑ b ∈ Finset.Icc 1 (q + 1), M_det (k - q) q a b * (B r i (b + 1) : ℤ) :=
          sum_Icc_swap (k - q + 1) (fun a i => ∑ b ∈ Finset.Icc 1 (q + 1), M_det (k - q) q a b * (B r i (b + 1) : ℤ))
      _ = ∑ i ∈ Finset.Icc 1 (k - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
            (∑ a ∈ Finset.Icc i (k - q + 1), M_det (k - q) q a b) * (B r i (b + 1) : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ a ∈ Finset.Icc 1 (k - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1 + 1),
            (if 1 ≤ q + 1 ∧ 2 ≤ b then S_det (k - q) (q + 1 - 1) a (b - 1) - S_det (k - q) (q + 1 - 1) a b else 0) *
              (B r a b : ℤ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          -- Split b = 1 off RHS and reindex b = b0 + 1
          have hIcc : Finset.Icc 1 (q + 1 + 1) = insert 1 (Finset.Icc 2 (q + 2)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hb1_zero : (if 1 ≤ q + 1 ∧ 2 ≤ 1 then S_det (k - q) (q + 1 - 1) i (1 - 1) - S_det (k - q) (q + 1 - 1) i 1 else 0) * (B r i 1 : ℤ) = 0 := by
            simp
          rw [hb1_zero, zero_add]
          refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
          · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
          · intro x _ y _ h; dsimp only at h; omega
          · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
            refine ⟨y - 1, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          · intro b hb
            have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
            simp only [show 1 ≤ q + 1 ∧ 2 ≤ b + 1 by omega, and_self, ↓reduceIte,
                       Nat.add_sub_cancel]
            rw [sum_M_det_left (k - q) q i b hi1]
  -- Part B: swap b and j, reindex a' = a + 1
  have hPartB :
      (∑ q ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.Icc 1 (k - q + 1),
          ∑ b ∈ Finset.Icc 1 (q + 1),
            ∑ j ∈ Finset.Icc 1 b, M_det (k - q) q a b * (B r (a + 1) j : ℤ)) =
      (∑ q ∈ Finset.range (k + 2),
        ∑ a ∈ Finset.Icc 1 (k + 1 - q + 1),
          ∑ b ∈ Finset.Icc 1 (q + 1),
            (if 1 ≤ k + 1 - q ∧ 2 ≤ a then S_det (k + 1 - q - 1) q (a - 1) b - S_det (k + 1 - q - 1) q a b else 0) *
              (B r a b : ℤ)) := by
    conv_rhs => rw [Finset.sum_range_succ]
    have hqlast : (∑ a ∈ Finset.Icc 1 (k + 1 - (k + 1) + 1), ∑ b ∈ Finset.Icc 1 (k + 1 + 1),
        (if 1 ≤ k + 1 - (k + 1) ∧ 2 ≤ a then S_det (k + 1 - (k + 1) - 1) (k + 1) (a - 1) b - S_det (k + 1 - (k + 1) - 1) (k + 1) a b else 0) *
          (B r a b : ℤ)) = 0 := by simp
    rw [hqlast, add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqk : q ≤ k := by simp only [Finset.mem_range] at hq; omega
    have hsub1 : k + 1 - q = (k - q) + 1 := by omega
    have hsub2 : k + 1 - q - 1 = k - q := by omega
    -- First swap b and j inside LHS
    have hinner : ∀ a,
        (∑ b ∈ Finset.Icc 1 (q + 1), ∑ j ∈ Finset.Icc 1 b, M_det (k - q) q a b * (B r (a + 1) j : ℤ)) =
        ∑ j ∈ Finset.Icc 1 (q + 1), (S_det (k - q) q a j - S_det (k - q) q (a + 1) j) * (B r (a + 1) j : ℤ) := by
      intro a
      calc
        ∑ b ∈ Finset.Icc 1 (q + 1), ∑ j ∈ Finset.Icc 1 b, M_det (k - q) q a b * (B r (a + 1) j : ℤ)
          = ∑ j ∈ Finset.Icc 1 (q + 1), ∑ b ∈ Finset.Icc j (q + 1), M_det (k - q) q a b * (B r (a + 1) j : ℤ) :=
            sum_Icc_swap (q + 1) (fun b j => M_det (k - q) q a b * (B r (a + 1) j : ℤ))
        _ = ∑ j ∈ Finset.Icc 1 (q + 1), (∑ b ∈ Finset.Icc j (q + 1), M_det (k - q) q a b) * (B r (a + 1) j : ℤ) := by
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        _ = ∑ j ∈ Finset.Icc 1 (q + 1), (S_det (k - q) q a j - S_det (k - q) q (a + 1) j) * (B r (a + 1) j : ℤ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [sum_M_det_right (k - q) q a j (Finset.mem_Icc.mp hj).1]
    simp_rw [hinner]
    -- Split a = 1 off RHS and reindex a = a0 + 1
    have hIcc : Finset.Icc 1 (k + 1 - q + 1) = insert 1 (Finset.Icc 2 (k - q + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have ha1_zero : (∑ b ∈ Finset.Icc 1 (q + 1),
        (if 1 ≤ k + 1 - q ∧ 2 ≤ 1 then S_det (k + 1 - q - 1) q (1 - 1) b - S_det (k + 1 - q - 1) q 1 b else 0) *
          (B r 1 b : ℤ)) = 0 := by simp
    rw [ha1_zero, zero_add]
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
    · intro x _ y _ h; dsimp only at h; omega
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
      refine ⟨y - 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    · intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [show 1 ≤ k + 1 - q ∧ 2 ≤ a + 1 by omega, and_self, ↓reduceIte,
                 hsub2, Nat.add_sub_cancel]
  rw [hPartA, hPartB]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqk : q ≤ k + 1 := by simp only [Finset.mem_range] at hq; omega
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  rw [← add_mul, ← M_det_rec (k + 1 - q) q a b ha1 hb1 (by omega)]

lemma B_eq_sum_S_det (d : ℕ) :
    (B d 1 1 : ℤ) = ∑ q ∈ Finset.range (d + 1), S_det (d - q) q 1 1 := by
  have hinv : ∀ k ≤ d, (B d 1 1 : ℤ) =
      ∑ q ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.Icc 1 (k - q + 1),
          ∑ b ∈ Finset.Icc 1 (q + 1),
            M_det (k - q) q a b * (B (d - k) a b : ℤ) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
                 Finset.Icc_self]
      have hM00 : M_det 0 0 1 1 = 1 := by
        unfold M_det
        rw [S_det_zero_p 0 1 1 (by omega) (by omega),
            S_det_zero_p 0 2 1 (by omega) (by omega),
            S_det_zero_p 0 1 2 (by omega) (by omega),
            S_det_zero_p 0 2 2 (by omega) (by omega)]
        norm_num
      rw [hM00, one_mul]
    | succ k ih =>
      rw [ih (by omega), B_forward_step d k (by omega)]
  have hd := hinv d le_rfl
  rw [hd]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Nat.sub_self, B, Nat.cast_one, mul_one]
  exact sum_M_det_all (d - q) q

/-! ## Algebraic equality between `S_det p q 1 1` and the Baxter summand -/

lemma choose_ratio_succ (n k : ℕ) :
    ((Nat.choose n (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) =
      ((Nat.choose n k : ℕ) : ℚ) * ((n : ℚ) - (k : ℚ)) := by
  by_cases h : k ≤ n
  · have hnat := Nat.choose_succ_right_eq n k
    have hq : ((Nat.choose n (k + 1) * (k + 1) : ℕ) : ℚ) = ((Nat.choose n k * (n - k) : ℕ) : ℚ) :=
      congrArg Nat.cast hnat
    push_cast [Nat.cast_sub h] at hq
    exact hq
  · have h1 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma bin_ratio_p1 (p q : ℕ) :
    (bin ((p : ℤ) + q) ((p : ℤ) + 1) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * (q : ℚ) / ((p : ℚ) + 1) := by
  have hb : bin ((p : ℤ) + q) ((p : ℤ) + 1) = (Nat.choose (p + q) (p + 1) : ℤ) := by
    simpa [Nat.cast_add] using bin_nat (p + q) (p + 1)
  rw [hb]; push_cast
  have hr := choose_ratio_succ (p + q) p
  have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hp1]
  push_cast at hr; linarith

lemma bin_ratio_p2 (p q : ℕ) :
    (bin ((p : ℤ) + q) ((p : ℤ) + 2) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * (q : ℚ) * ((q : ℚ) - 1) / (((p : ℚ) + 1) * ((p : ℚ) + 2)) := by
  have hb : bin ((p : ℤ) + q) ((p : ℤ) + 2) = (Nat.choose (p + q) (p + 2) : ℤ) := by
    simpa [Nat.cast_add] using bin_nat (p + q) (p + 2)
  rw [hb]; push_cast
  have hr1 := choose_ratio_succ (p + q) p
  have hr2 := choose_ratio_succ (p + q) (p + 1)
  have hden : ((p : ℚ) + 1) * ((p : ℚ) + 2) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  push_cast at hr1 hr2
  have hstep : ((Nat.choose (p + q) (p + 2) : ℚ) * ((p : ℚ) + 2)) * ((p : ℚ) + 1) =
      (((Nat.choose (p + q) (p + 1) : ℚ) * ((p : ℚ) + 1)) * ((q : ℚ) - 1)) := by
    calc
      ((Nat.choose (p + q) (p + 2) : ℚ) * ((p : ℚ) + 2)) * ((p : ℚ) + 1)
        = ((Nat.choose (p + q) (p + 1) : ℚ) * (((p : ℚ) + (q : ℚ)) - ((p : ℚ) + 1))) * ((p : ℚ) + 1) := by
          rw [show (p : ℚ) + 2 = (p : ℚ) + 1 + 1 by ring, hr2]
      _ = ((Nat.choose (p + q) (p + 1) : ℚ) * ((p : ℚ) + 1)) * ((q : ℚ) - 1) := by ring
  rw [hr1] at hstep
  linarith

lemma bin_ratio_m1 (p q : ℕ) :
    (bin ((p : ℤ) + q) ((p : ℤ) - 1) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * (p : ℚ) / ((q : ℚ) + 1) := by
  cases p with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) - 1 = -1 by ring, bin_of_neg_right (by omega)]
    simp
  | succ p =>
    have hb : bin (((p + 1 : ℕ) : ℤ) + q) (((p + 1 : ℕ) : ℤ) - 1) = (Nat.choose (p + 1 + q) p : ℤ) := by
      have he : ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ) := by omega
      rw [he]
      simpa [Nat.cast_add] using bin_nat (p + 1 + q) p
    rw [hb]; push_cast
    have hr := choose_ratio_succ (p + 1 + q) p
    have hq1 : ((q : ℚ) + 1) ≠ 0 := by positivity
    rw [eq_div_iff hq1]
    push_cast at hr; linarith

lemma bin_ratio_m2 (p q : ℕ) :
    (bin ((p : ℤ) + q) ((p : ℤ) - 2) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * (p : ℚ) * ((p : ℚ) - 1) / (((q : ℚ) + 1) * ((q : ℚ) + 2)) := by
  cases p with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) - 2 = -2 by ring, bin_of_neg_right (by omega)]
    simp
  | succ p =>
    cases p with
    | zero =>
      rw [show ((1 : ℕ) : ℤ) - 2 = -1 by ring, bin_of_neg_right (by omega)]
      simp
    | succ p =>
      have hb : bin (((p + 2 : ℕ) : ℤ) + q) (((p + 2 : ℕ) : ℤ) - 2) = (Nat.choose (p + 2 + q) p : ℤ) := by
        have he : ((p + 2 : ℕ) : ℤ) - 2 = (p : ℤ) := by omega
        rw [he]
        simpa [Nat.cast_add] using bin_nat (p + 2 + q) p
      rw [hb]; push_cast
      have hr1 := choose_ratio_succ (p + 2 + q) p
      have hr2 := choose_ratio_succ (p + 2 + q) (p + 1)
      have hden : ((q : ℚ) + 1) * ((q : ℚ) + 2) ≠ 0 := by positivity
      rw [eq_div_iff hden]
      push_cast at hr1 hr2
      have hstep : ((Nat.choose (p + 2 + q) p : ℚ) * ((q : ℚ) + 2)) * ((q : ℚ) + 1) =
          (((Nat.choose (p + 2 + q) (p + 1) : ℚ) * ((q : ℚ) + 1)) * ((p : ℚ) + 1)) := by
        have h1 : (Nat.choose (p + 2 + q) p : ℚ) * ((q : ℚ) + 2) =
            (Nat.choose (p + 2 + q) (p + 1) : ℚ) * ((p : ℚ) + 1) := by linarith
        rw [h1]; ring
      have h2 : (Nat.choose (p + 2 + q) (p + 1) : ℚ) * ((q : ℚ) + 1) =
          (Nat.choose (p + 2 + q) (p + 2) : ℚ) * ((p : ℚ) + 2) := by linarith
      rw [h2] at hstep
      linarith

lemma choose_top_add1 (n k : ℕ) (hk : k ≤ n) :
    ((Nat.choose (n + 1) k : ℕ) : ℚ) * ((n : ℚ) + 1 - k) =
      ((Nat.choose n k : ℕ) : ℚ) * ((n : ℚ) + 1) := by
  have hnat : Nat.choose (n + 1) k * (n + 1 - k) = Nat.choose n k * (n + 1) := by
    induction n generalizing k with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; simp
    | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
        have h1 := ih k (by omega)
        by_cases hkn : k + 1 ≤ n
        · have h2 := ih (k + 1) hkn
          have ha : n + 1 + 1 - (k + 1) = n + 1 - k := by omega
          rw [ha]
          have hL : (n + 1 + 1).choose (k + 1) = (n + 1).choose k + (n + 1).choose (k + 1) :=
            Nat.choose_succ_succ (n + 1) k
          have hR : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
            Nat.choose_succ_succ n k
          rw [hL]
          zify [show k ≤ n + 1 by omega, show k + 1 ≤ n + 1 by omega] at h1 h2 hR ⊢
          nlinarith
        · have hkn' : k = n := by omega
          subst hkn'
          have hcz1 : (k + 1 + 1).choose (k + 1) = k + 2 := by
            rw [← Nat.choose_symm (by omega), show k + 1 + 1 - (k + 1) = 1 by omega, Nat.choose_one_right]
          have hcz2 : (k + 1).choose (k + 1) = 1 := Nat.choose_self _
          have hsub : k + 1 + 1 - (k + 1) = 1 := by omega
          rw [hcz1, hcz2, hsub]; ring
  have hq : ((Nat.choose (n + 1) k * (n + 1 - k) : ℕ) : ℚ) = ((Nat.choose n k * (n + 1) : ℕ) : ℚ) :=
    congrArg Nat.cast hnat
  push_cast [Nat.cast_sub (by omega : k ≤ n + 1)] at hq
  exact hq

lemma choose_add2_q (p q : ℕ) :
    ((Nat.choose (p + q + 2) q : ℕ) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * ((p : ℚ) + q + 2) * ((p : ℚ) + q + 1) /
        (((p : ℚ) + 2) * ((p : ℚ) + 1)) := by
  have h1 := choose_top_add1 (p + q) q (by omega)
  have h2 := choose_top_add1 (p + q + 1) q (by omega)
  have hsym : Nat.choose (p + q) q = Nat.choose (p + q) p := by
    simpa [Nat.add_sub_cancel] using (Nat.choose_symm (show q ≤ p + q by omega)).symm
  rw [hsym] at h1
  have hden : ((p : ℚ) + 2) * ((p : ℚ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  push_cast at h1 h2
  have hstep : ((Nat.choose (p + q + 2) q : ℚ) * ((p : ℚ) + 2)) * ((p : ℚ) + 1) =
      ((Nat.choose (p + q + 1) q : ℚ) * ((p : ℚ) + 1)) * ((p : ℚ) + q + 2) := by
    have ha : (Nat.choose (p + q + 2) q : ℚ) * ((p : ℚ) + 2) =
        (Nat.choose (p + q + 1) q : ℚ) * ((p : ℚ) + q + 2) := by linarith
    rw [ha]; ring
  have hb : (Nat.choose (p + q + 1) q : ℚ) * ((p : ℚ) + 1) =
      (Nat.choose (p + q) p : ℚ) * ((p : ℚ) + q + 1) := by linarith
  rw [hb] at hstep; linarith

lemma choose_add2_q1 (p q : ℕ) :
    ((Nat.choose (p + q + 2) (q + 1) : ℕ) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * ((p : ℚ) + q + 2) * ((p : ℚ) + q + 1) /
        (((p : ℚ) + 1) * ((q : ℚ) + 1)) := by
  have hr := choose_ratio_succ (p + q + 2) q
  rw [choose_add2_q p q] at hr
  have hden : ((p : ℚ) + 1) * ((q : ℚ) + 1) ≠ 0 := by positivity
  have hq1 : ((q : ℚ) + 1) ≠ 0 := by positivity
  have hp2 : ((p : ℚ) + 2) ≠ 0 := by positivity
  have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
  push_cast at hr
  field_simp at hr ⊢
  apply mul_right_cancel₀ hp2
  nlinarith

lemma choose_add2_q2 (p q : ℕ) :
    ((Nat.choose (p + q + 2) (q + 2) : ℕ) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * ((p : ℚ) + q + 2) * ((p : ℚ) + q + 1) /
        (((q : ℚ) + 2) * ((q : ℚ) + 1)) := by
  have hsym : Nat.choose (p + q + 2) (q + 2) = Nat.choose (p + q + 2) p := by
    have := (Nat.choose_symm (show q + 2 ≤ p + q + 2 by omega)).symm
    simpa [show p + q + 2 - (q + 2) = p by omega] using this
  rw [hsym, show p + q + 2 = q + p + 2 by omega, choose_add2_q q p]
  have hsym2 : Nat.choose (q + p) q = Nat.choose (p + q) p := by
    rw [Nat.add_comm q p]
    simpa [Nat.add_sub_cancel] using (Nat.choose_symm (show q ≤ p + q by omega)).symm
  rw [hsym2]; ring

/-- Key algebraic identity: `S_det p q 1 1` equals the `(q+1)`-th summand of `baxter (p + q + 1)`. -/
lemma S_det_eq_baxter_term (p q : ℕ) :
    (S_det p q 1 1 : ℚ) =
      (((p + q + 2).choose q : ℚ) * ((p + q + 2).choose (q + 1) : ℚ) *
        ((p + q + 2).choose (q + 2) : ℚ)) /
      (((p + q + 2).choose 1 : ℚ) * ((p + q + 2).choose 2 : ℚ)) := by
  unfold S_det uVec vVec wVec det3
  dsimp only
  have he : ((p : ℤ) + q - (1 : ℕ) + 1) = (p : ℤ) + q := by omega
  have he1 : ((p : ℤ) - (1 : ℕ) + 1) = (p : ℤ) := by omega
  have he3 : ((p : ℤ) - (1 : ℕ) - 1) = (p : ℤ) - 2 := by omega
  have he2 : ((p : ℤ) - (1 : ℕ)) = (p : ℤ) - 1 := by omega
  rw [he, he1, he3, he2]
  have hb0 : (bin ((p : ℤ) + q) (p : ℤ) : ℚ) = ((Nat.choose (p + q) p : ℕ) : ℚ) := by
    have : bin ((p : ℤ) + q) (p : ℤ) = (Nat.choose (p + q) p : ℤ) := by
      simpa [Nat.cast_add] using bin_nat (p + q) p
    rw [this]; push_cast; rfl
  push_cast
  rw [hb0, bin_ratio_p1, bin_ratio_p2, bin_ratio_m1, bin_ratio_m2,
      choose_add2_q, choose_add2_q1, choose_add2_q2]
  have hc1 : ((Nat.choose (p + q + 2) 1 : ℕ) : ℚ) = (p : ℚ) + q + 2 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have hc2 : ((Nat.choose (p + q + 2) 2 : ℕ) : ℚ) = ((p : ℚ) + q + 2) * ((p : ℚ) + q + 1) / 2 := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ (p + q + 2) * (p + q + 1) := by
      simpa [Nat.mul_comm] using Nat.even_mul_succ_self (p + q + 1) |>.two_dvd
    have hq : (((p + q + 2) * (p + q + 1) / 2 : ℕ) : ℚ) * 2 =
        (((p + q + 2) * (p + q + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel heven
    have : p + q + 2 - 1 = p + q + 1 := by omega
    rw [this]
    push_cast at hq; linarith
  rw [hc1, hc2]
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  have hp2 : (p : ℚ) + 2 ≠ 0 := by positivity
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have hq2 : (q : ℚ) + 2 ≠ 0 := by positivity
  have hpq1 : (p : ℚ) + q + 1 ≠ 0 := by positivity
  have hpq2 : (p : ℚ) + q + 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ## Part 2: Exact convolution identity between Poset tree `(P, Q)` and Baxter tree `B` -/

def P : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | d + 1, a, b =>
    (∑ i ∈ Finset.Icc 1 a, P d i (b + 1)) +
    (∑ j ∈ Finset.Icc 1 b, P d (a + 1) j) +
    Q d a b 1
where
  Q : ℕ → ℕ → ℕ → ℕ → ℕ
    | 0, _, _, _ => 1
    | d + 1, a, b, c =>
      Q d a b (c + 1) +
      (∑ r ∈ Finset.Icc 1 c, P d r 1) +
      (∑ i ∈ Finset.Icc 1 a, P d (i + c) 1) +
      (∑ j ∈ Finset.Icc 1 b, P d (j + c) 1)

def hSeq : ℕ → ℕ
  | 0 => 1
  | k + 1 => B k 2 1

lemma two_mul_hSeq_succ (k : ℕ) : 2 * hSeq (k + 1) = B (k + 1) 1 1 := by
  simp only [hSeq, B, Finset.Icc_self, Finset.sum_singleton]
  have h11 : (1 : ℕ) + 1 = 2 := rfl
  rw [h11, B_symm k 1 2]
  omega

lemma conv_PQ_B (d : ℕ) :
    (∀ a b, 1 ≤ a → 1 ≤ b →
      ∑ k ∈ Finset.range (d + 1), P k a b * hSeq (d - k) = B d (a + 1) (b + 1)) ∧
    (∀ a b c, 1 ≤ c →
      (∑ k ∈ Finset.range (d + 1), P.Q k a b c * hSeq (d - k)) + B d (c + 1) 1 =
        B d (a + c + 1) 1 + B d (b + c + 1) 1) := by
  induction d with
  | zero =>
    constructor
    · intro a b _ _; simp [P, hSeq, B]
    · intro a b c _; simp [P.Q, hSeq, B]
  | succ d ih =>
    obtain ⟨ihP, ihQ⟩ := ih
    constructor
    · intro a b ha hb
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, P, one_mul]
      simp_rw [Nat.add_sub_add_right, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc 1 a)]
      rw [Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc 1 b)]
      have hS1 : ∑ i ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (d + 1), P k i (b + 1) * hSeq (d - k) =
          ∑ i ∈ Finset.Icc 1 a, B d (i + 1) (b + 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact ihP i (b + 1) (Finset.mem_Icc.mp hi).1 (by omega)
      have hS2 : ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.range (d + 1), P k (a + 1) j * hSeq (d - k) =
          ∑ j ∈ Finset.Icc 1 b, B d (a + 2) (j + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        exact ihP (a + 1) j (by omega) (Finset.mem_Icc.mp hj).1
      rw [hS1, hS2]
      have hQ1 := ihQ a b 1 (by omega)
      -- Expand B (d + 1) (a + 1) (b + 1)
      have hBexp : B (d + 1) (a + 1) (b + 1) =
          (B d 1 (b + 2) + ∑ i ∈ Finset.Icc 1 a, B d (i + 1) (b + 2)) +
          (B d (a + 2) 1 + ∑ j ∈ Finset.Icc 1 b, B d (a + 2) (j + 1)) := by
        simp only [B]
        congr 1
        · have hIcc : Finset.Icc 1 (a + 1) = insert 1 (Finset.Icc 2 (a + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          congr 1
          refine (Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_).symm
          · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
          · intro x _ y _ h; dsimp only at h; omega
          · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
            refine ⟨y - 1, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          · intro _ _; rfl
        · have hIcc : Finset.Icc 1 (b + 1) = insert 1 (Finset.Icc 2 (b + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          congr 1
          refine (Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_).symm
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro x _ y _ h; dsimp only at h; omega
          · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
            refine ⟨y - 1, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          · intro _ _; rfl
      rw [hBexp]
      have hsym : B d 1 (b + 2) = B d (b + 2) 1 := B_symm d 1 (b + 2)
      simp only [hSeq] at hQ1 ⊢
      have heq0 : (1 : ℕ) + 1 = 2 := rfl
      have heq1 : a + 1 + 1 = a + 2 := by omega
      have heq2 : b + 1 + 1 = b + 2 := by omega
      rw [heq0, heq1, heq2] at hQ1
      omega
    · intro a b c hc
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, P.Q, one_mul, Nat.add_sub_add_right, add_mul, Finset.sum_mul,
                 Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc 1 c)]
      rw [Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc 1 a)]
      rw [Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc 1 b)]
      have hSc : ∑ r ∈ Finset.Icc 1 c, ∑ k ∈ Finset.range (d + 1), P k r 1 * hSeq (d - k) =
          ∑ r ∈ Finset.Icc 1 c, B d (r + 1) 2 := by
        refine Finset.sum_congr rfl fun r hr => ihP r 1 (Finset.mem_Icc.mp hr).1 (by omega)
      have hSa : ∑ i ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (d + 1), P k (i + c) 1 * hSeq (d - k) =
          ∑ i ∈ Finset.Icc 1 a, B d (i + c + 1) 2 := by
        refine Finset.sum_congr rfl fun i hi => ihP (i + c) 1 (by have := (Finset.mem_Icc.mp hi).1; omega) (by omega)
      have hSb : ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.range (d + 1), P k (j + c) 1 * hSeq (d - k) =
          ∑ j ∈ Finset.Icc 1 b, B d (j + c + 1) 2 := by
        refine Finset.sum_congr rfl fun j hj => ihP (j + c) 1 (by have := (Finset.mem_Icc.mp hj).1; omega) (by omega)
      rw [hSc, hSa, hSb]
      have hQnext := ihQ a b (c + 1) (by omega)
      -- Expand B (d + 1) m 1 = (∑ k ∈ Icc 1 m, B d k 2) + B d (m + 1) 1
      have hB1 : ∀ m, B (d + 1) m 1 = (∑ k ∈ Finset.Icc 1 m, B d k 2) + B d (m + 1) 1 := by
        intro m; simp [B]
      rw [hB1 (c + 1), hB1 (a + c + 1), hB1 (b + c + 1)]
      -- Split ∑ k ∈ Icc 1 (m + c + 1) into B d 1 2 + ∑ r ∈ Icc 1 c, B d (r + 1) 2 + ∑ i ∈ Icc 1 m, B d (i + c + 1) 2
      have hsplit_c : ∑ k ∈ Finset.Icc 1 (c + 1), B d k 2 =
          B d 1 2 + ∑ r ∈ Finset.Icc 1 c, B d (r + 1) 2 := by
        have hIcc : Finset.Icc 1 (c + 1) = insert 1 (Finset.Icc 2 (c + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        congr 1
        refine (Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_).symm
        · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
        · intro x _ y _ h; dsimp only at h; omega
        · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
          refine ⟨y - 1, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · intro _ _; rfl
      have hsplit_mc : ∀ m, ∑ k ∈ Finset.Icc 1 (m + c + 1), B d k 2 =
          (∑ k ∈ Finset.Icc 1 (c + 1), B d k 2) + ∑ i ∈ Finset.Icc 1 m, B d (i + c + 1) 2 := by
        intro m
        have hdisj : Disjoint (Finset.Icc 1 (c + 1)) (Finset.Icc (c + 2) (m + c + 1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2; omega
        have hunion : Finset.Icc 1 (m + c + 1) =
            Finset.Icc 1 (c + 1) ∪ Finset.Icc (c + 2) (m + c + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        refine (Finset.sum_nbij (fun i => i + c + 1) ?_ ?_ ?_ ?_).symm
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro x _ y _ h; dsimp only at h; omega
        · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
          refine ⟨y - (c + 1), ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · intro _ _; rfl
      rw [hsplit_mc a, hsplit_mc b, hsplit_c]
      have hsym12 : B d 1 2 = B d 2 1 := B_symm d 1 2
      simp only [hSeq] at hQnext ⊢
      have ha1 : a + (c + 1) + 1 = a + c + 1 + 1 := by omega
      have hb1 : b + (c + 1) + 1 = b + c + 1 + 1 := by omega
      rw [ha1, hb1] at hQnext
      omega

lemma Q001_conv_hSeq (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), P.Q k 0 0 1 * hSeq (d - k) = hSeq (d + 1) := by
  have h := (conv_PQ_B d).2 0 0 1 (by omega)
  simp only [Nat.zero_add, hSeq] at h ⊢
  have h11 : (1 : ℕ) + 1 = 2 := rfl
  rw [h11] at h
  omega


/-- Validity of a width-<=2 ordered poset on `Fin n`, matching `OMA.S_oeis_a356111.a`. -/
def IsValid {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  (∀ x y, r x y = true → x < y) ∧
  (∀ x y z, r x y = true → r y z = true → r x z = true) ∧
  (∀ x y z, ¬ ((x ≠ y ∧ r x y = false ∧ r y x = false) ∧
               (y ≠ z ∧ r y z = false ∧ r z y = false) ∧
               (x ≠ z ∧ r x z = false ∧ r z x = false)))

instance {n : ℕ} (r : Fin n → Fin n → Bool) : Decidable (IsValid r) := by
  unfold IsValid; infer_instance

def ValidSet (n : ℕ) : Finset (Fin n → Fin n → Bool) :=
  Finset.univ.filter IsValid

def leR {n : ℕ} (r : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x = y ∨ r x y = true

instance {n : ℕ} (r : Fin n → Fin n → Bool) (x y : Fin n) : Decidable (leR r x y) := by
  unfold leR; infer_instance

def incomp {n : ℕ} (r : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x ≠ y ∧ r x y = false ∧ r y x = false

instance {n : ℕ} (r : Fin n → Fin n → Bool) (x y : Fin n) : Decidable (incomp r x y) := by
  unfold incomp; infer_instance

lemma leR_refl {n : ℕ} (r : Fin n → Fin n → Bool) (x : Fin n) : leR r x x := Or.inl rfl

lemma leR_le {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {x y : Fin n}
    (h : leR r x y) : x ≤ y := by
  rcases h with rfl | h
  · exact le_rfl
  · exact le_of_lt (hr.1 x y h)

lemma leR_trans {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {x y z : Fin n}
    (h1 : leR r x y) (h2 : leR r y z) : leR r x z := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (hr.2.1 x y z h1 h2)

lemma leR_antisymm {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {x y : Fin n}
    (h1 : leR r x y) (h2 : leR r y x) : x = y :=
  le_antisymm (leR_le hr h1) (leR_le hr h2)

lemma r_irrefl {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) (x : Fin n) :
    r x x = false := by
  cases h : r x x
  · rfl
  · exact False.elim ((lt_irrefl x) (hr.1 x x h))

lemma r_asymm {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {x y : Fin n}
    (h : r x y = true) : r y x = false := by
  cases h2 : r y x
  · rfl
  · exact False.elim (lt_asymm (hr.1 x y h) (hr.1 y x h2))

lemma incomp_iff {n : ℕ} (r : Fin n → Fin n → Bool) (x y : Fin n) :
    incomp r x y ↔ ¬ leR r x y ∧ ¬ leR r y x := by
  simp only [incomp, leR, not_or, Bool.not_eq_true]
  constructor
  · rintro ⟨hne, h1, h2⟩; exact ⟨⟨hne, h1⟩, ⟨hne.symm, h2⟩⟩
  · rintro ⟨⟨hne, h1⟩, ⟨_, h2⟩⟩; exact ⟨hne, h1, h2⟩

lemma incomp_symm {n : ℕ} {r : Fin n → Fin n → Bool} {x y : Fin n}
    (h : incomp r x y) : incomp r y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

def upSet {n : ℕ} (r : Fin n → Fin n → Bool) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => leR r u v)

@[simp] lemma mem_upSet {n : ℕ} (r : Fin n → Fin n → Bool) (u v : Fin n) :
    v ∈ upSet r u ↔ leR r u v := by
  simp [upSet]

lemma self_mem_upSet {n : ℕ} (r : Fin n → Fin n → Bool) (u : Fin n) : u ∈ upSet r u := by
  simp [leR_refl]

lemma upSet_subset_of_leR {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {u v : Fin n}
    (h : leR r u v) : upSet r v ⊆ upSet r u := by
  intro w hw
  rw [mem_upSet] at hw ⊢
  exact leR_trans hr h hw

lemma upSet_inj {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {u v : Fin n}
    (h : upSet r u = upSet r v) : u = v := by
  have h1 : v ∈ upSet r u := h ▸ self_mem_upSet r v
  have h2 : u ∈ upSet r v := h.symm ▸ self_mem_upSet r u
  exact leR_antisymm hr (mem_upSet r u v |>.mp h1) (mem_upSet r v u |>.mp h2)

def IsChain {n : ℕ} (S : Finset (Fin n)) (r : Fin n → Fin n → Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, leR r x y ∨ leR r y x

instance {n : ℕ} (S : Finset (Fin n)) (r : Fin n → Fin n → Bool) : Decidable (IsChain S r) := by
  unfold IsChain; infer_instance

lemma IsChain.subset {n : ℕ} {S T : Finset (Fin n)} {r : Fin n → Fin n → Bool}
    (hT : IsChain T r) (hST : S ⊆ T) : IsChain S r :=
  fun x hx y hy => hT x (hST hx) y (hST hy)

lemma IsChain.leR_iff_le {n : ℕ} {S : Finset (Fin n)} {r : Fin n → Fin n → Bool}
    (hr : IsValid r) (hS : IsChain S r) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) :
    leR r x y ↔ x ≤ y := by
  constructor
  · exact leR_le hr
  · intro hxy
    rcases hS x hx y hy with h | h
    · exact h
    · have hyx := leR_le hr h
      have heq : x = y := le_antisymm hxy hyx
      subst heq; exact leR_refl r x

/-- For any chain `C` and any disjoint set `A`, if `upSet r u = (C.filter (leR r u ·)) ∪ A`
for all `u ∈ C`, then summing `f (upSet r u).card` over `u ∈ C` equals
`∑ k ∈ Icc 1 C.card, f (k + A.card)`. -/
lemma sum_over_chain {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    (C A : Finset (Fin n)) (hC : IsChain C r) (hdisj : Disjoint C A)
    (hup : ∀ u ∈ C, upSet r u = C.filter (fun v => leR r u v) ∪ A) (f : ℕ → ℕ) :
    ∑ u ∈ C, f (upSet r u).card = ∑ k ∈ Finset.Icc 1 C.card, f (k + A.card) := by
  let e : Fin C.card ↪o Fin n := C.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin C.card, e i ∈ C := fun i => Finset.orderEmbOfFin_mem C rfl i
  have hcard_u : ∀ i : Fin C.card, (upSet r (e i)).card = (C.card - i.val) + A.card := by
    intro i
    rw [hup (e i) (he_mem i)]
    have hd : Disjoint (C.filter (fun v => leR r (e i) v)) A :=
      Disjoint.mono_left (Finset.filter_subset _ C) hdisj
    rw [Finset.card_union_of_disjoint hd]
    congr 1
    have hfilt : C.filter (fun v => leR r (e i) v) =
        (Finset.univ.filter (fun j : Fin C.card => i ≤ j)).map e.toEmbedding := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
                 RelEmbedding.coe_toEmbedding]
      constructor
      · intro ⟨hvC, hle⟩
        have hv_mem : v ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]; exact hvC
        obtain ⟨j, rfl⟩ := hv_mem
        refine ⟨j, ?_, rfl⟩
        have hle' : e i ≤ e j := leR_le hr hle
        exact e.le_iff_le.mp hle'
      · rintro ⟨j, hij, rfl⟩
        refine ⟨he_mem j, (hC.leR_iff_le hr (he_mem i) (he_mem j)).mpr (e.le_iff_le.mpr hij)⟩
    rw [hfilt, Finset.card_map]
    -- Count `{j : Fin C.card | i ≤ j}` = `C.card - i.val`
    have hbij : (Finset.univ.filter (fun j : Fin C.card => i ≤ j)).card =
        (Finset.Ico i.val C.card).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Ico]; exact ⟨hj, j.isLt⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; simp only [Finset.mem_Ico] at hk
        refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk.1
    rw [hbij, Nat.card_Ico]
  -- Reindex sum over C via `e` and then `i ↦ C.card - i.val`
  have hsumC : ∑ u ∈ C, f (upSet r u).card = ∑ i : Fin C.card, f ((C.card - i.val) + A.card) := by
    have hCeq : C = Finset.univ.map e.toEmbedding := by
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      have := Finset.range_orderEmbOfFin C rfl
      exact (Set.ext_iff.mp this v).symm
    conv_lhs => rw [hCeq]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => by simp only [RelEmbedding.coe_toEmbedding, hcard_u i]
  rw [hsumC]
  refine Finset.sum_nbij (fun i : Fin C.card => C.card - i.val) ?_ ?_ ?_ ?_
  · intro i _; simp only [Finset.mem_Icc]; omega
  · intro i _ j _ h; dsimp only at h; exact Fin.ext (by omega)
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨⟨C.card - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _; rfl

def CU {n : ℕ} (r : Fin n → Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun u => IsChain (upSet r u) r)

@[simp] lemma mem_CU {n : ℕ} (r : Fin n → Fin n → Bool) (u : Fin n) :
    u ∈ CU r ↔ IsChain (upSet r u) r := by
  simp [CU]

lemma CU_upward {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {u v : Fin n}
    (hu : u ∈ CU r) (huv : leR r u v) : v ∈ CU r := by
  rw [mem_CU] at hu ⊢
  exact hu.subset (upSet_subset_of_leR hr huv)

def maxElts {n : ℕ} (r : Fin n → Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun m => ∀ v, r m v = false)

@[simp] lemma mem_maxElts {n : ℕ} (r : Fin n → Fin n → Bool) (m : Fin n) :
    m ∈ maxElts r ↔ ∀ v, r m v = false := by
  simp [maxElts]

lemma maxElts_mem_CU {n : ℕ} {r : Fin n → Fin n → Bool} {m : Fin n}
    (hm : m ∈ maxElts r) : m ∈ CU r := by
  rw [mem_CU]
  intro x hx y hy
  rw [mem_upSet] at hx hy
  have hxm : x = m := by
    rcases hx with rfl | h
    · rfl
    · rw [(mem_maxElts r m).mp hm x] at h; contradiction
  have hym : y = m := by
    rcases hy with rfl | h
    · rfl
    · rw [(mem_maxElts r m).mp hm y] at h; contradiction
  subst hxm; subst hym; exact Or.inl (leR_refl r _)

lemma exists_max_above {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) (u : Fin n) :
    ∃ m ∈ maxElts r, leR r u m := by
  -- Strong induction on `n - 1 - u.val`
  suffices ∀ k, ∀ x : Fin n, n - 1 - x.val ≤ k → ∃ m ∈ maxElts r, leR r x m from
    this (n - 1 - u.val) u le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    refine ⟨x, ?_, leR_refl r x⟩
    rw [mem_maxElts]; intro v
    cases h : r x v
    · rfl
    · have hlt := hr.1 x v h
      have := v.isLt; omega
  | succ k ih =>
    intro x hx
    by_cases hm : ∀ v, r x v = false
    · exact ⟨x, (mem_maxElts r x).mpr hm, leR_refl r x⟩
    · push Not at hm
      obtain ⟨v, hv⟩ := hm
      have hvtrue : r x v = true := by cases h : r x v <;> simp_all
      have hlt : x < v := hr.1 x v hvtrue
      have hvk : n - 1 - v.val ≤ k := by have := v.isLt; omega
      obtain ⟨m, hm_max, hvm⟩ := ih v hvk
      exact ⟨m, hm_max, leR_trans hr (Or.inr hvtrue) hvm⟩

/-! ## Restriction and extension between `Fin n` and `Fin (n + 1)` -/

def restrict {n : ℕ} (r' : Fin (n + 1) → Fin (n + 1) → Bool) : Fin n → Fin n → Bool :=
  fun x y => r' x.castSucc y.castSucc

lemma restrict_valid {n : ℕ} {r' : Fin (n + 1) → Fin (n + 1) → Bool} (hr' : IsValid r') :
    IsValid (restrict r') := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    have := hr'.1 x.castSucc y.castSucc h
    exact Fin.castSucc_lt_castSucc_iff.mp this
  · intro x y z h1 h2
    exact hr'.2.1 x.castSucc y.castSucc z.castSucc h1 h2
  · intro x y z h
    apply hr'.2.2 x.castSucc y.castSucc z.castSucc
    simpa [restrict, Fin.castSucc_inj] using h

def extend {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n)) :
    Fin (n + 1) → Fin (n + 1) → Bool := fun x y =>
  if hx : x.val < n then
    if hy : y.val < n then
      r ⟨x.val, hx⟩ ⟨y.val, hy⟩
    else
      match opt with
      | none => true
      | some u => !(decide (leR r u ⟨x.val, hx⟩))
  else
    false

lemma extend_castSucc_castSucc {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n))
    (x y : Fin n) : extend r opt x.castSucc y.castSucc = r x y := by
  simp [extend, x.isLt, y.isLt]

lemma extend_castSucc_last {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n))
    (x : Fin n) :
    extend r opt x.castSucc (Fin.last n) =
      match opt with
      | none => true
      | some u => !(decide (leR r u x)) := by
  simp [extend, x.isLt]

lemma extend_last {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n))
    (y : Fin (n + 1)) : extend r opt (Fin.last n) y = false := by
  simp [extend]

lemma restrict_extend {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n)) :
    restrict (extend r opt) = r := by
  funext x y; exact extend_castSucc_castSucc r opt x y

lemma extend_valid {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    (opt : Option (Fin n)) (hopt : ∀ u, opt = some u → u ∈ CU r) :
    IsValid (extend r opt) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    by_cases hx : x.val < n
    · by_cases hy : y.val < n
      · simp only [extend, hx, hy, ↓reduceDIte] at h
        exact hr.1 ⟨x.val, hx⟩ ⟨y.val, hy⟩ h
      · have : y.val = n := by have := y.isLt; omega
        exact Fin.mk_lt_mk.mpr (by omega)
    · simp only [extend, hx, ↓reduceDIte] at h
      contradiction
  · intro x y z
    refine Fin.lastCases ?_ (fun z0 => ?_) z
    · refine Fin.lastCases ?_ (fun x0 => ?_) x
      · intro h1 _; rw [extend_last] at h1; contradiction
      · refine Fin.lastCases ?_ (fun y0 => ?_) y
        · intro _ h2; rw [extend_last] at h2; contradiction
        · intro h1 h2
          rw [extend_castSucc_castSucc] at h1
          rw [extend_castSucc_last] at h2 ⊢
          cases opt with
          | none => rfl
          | some u =>
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2 ⊢
            intro hux; exact h2 (leR_trans hr hux (Or.inr h1))
    · refine Fin.lastCases ?_ (fun y0 => ?_) y
      · intro _ h2; rw [extend_last] at h2; contradiction
      · refine Fin.lastCases ?_ (fun x0 => ?_) x
        · intro h1 _; rw [extend_last] at h1; contradiction
        · intro h1 h2
          rw [extend_castSucc_castSucc] at h1 h2 ⊢
          exact hr.2.1 x0 y0 z0 h1 h2
  · intro x y z
    have haux : ∀ a b : Fin n,
        (a.castSucc ≠ b.castSucc ∧ extend r opt a.castSucc b.castSucc = false ∧ extend r opt b.castSucc a.castSucc = false) →
        extend r opt a.castSucc (Fin.last n) = false →
        extend r opt b.castSucc (Fin.last n) = false → False := by
      intro a b ⟨hab, h1, h2⟩ haL hbL
      rw [extend_castSucc_castSucc] at h1 h2
      rw [extend_castSucc_last] at haL hbL
      cases hopt_eq : opt with
      | none => rw [hopt_eq] at haL; contradiction
      | some u =>
        rw [hopt_eq] at haL hbL
        simp only [Bool.not_eq_false', decide_eq_true_eq] at haL hbL
        have hch := (mem_CU r u).mp (hopt u hopt_eq)
        rcases hch a ((mem_upSet r u a).mpr haL) b ((mem_upSet r u b).mpr hbL) with h | h
        · rcases h with rfl | h
          · exact hab rfl
          · rw [h] at h1; contradiction
        · rcases h with rfl | h
          · exact hab rfl
          · rw [h] at h2; contradiction
    refine Fin.lastCases ?_ (fun x0 => ?_) x
    · refine Fin.lastCases (fun ⟨hxy, _, _⟩ => hxy.1 rfl) (fun y0 => ?_) y
      · refine Fin.lastCases (fun ⟨_, _, hxz⟩ => hxz.1 rfl) (fun z0 ⟨hxy, hyz, hxz⟩ => ?_) z
        · exact haux y0 z0 hyz hxy.2.2 hxz.2.2
    · refine Fin.lastCases ?_ (fun y0 => ?_) y
      · refine Fin.lastCases (fun ⟨_, hyz, _⟩ => hyz.1 rfl) (fun z0 ⟨hxy, hyz, hxz⟩ => ?_) z
        · exact haux x0 z0 hxz hxy.2.1 hyz.2.2
      · refine Fin.lastCases (fun ⟨hxy, hyz, hxz⟩ => haux x0 y0 hxy hxz.2.1 hyz.2.1) (fun z0 ⟨hxy, hyz, hxz⟩ => ?_) z
        · apply hr.2.2 x0 y0 z0
          simp only [extend_castSucc_castSucc, ne_eq, Fin.castSucc_inj] at hxy hyz hxz
          exact ⟨hxy, hyz, hxz⟩

lemma extend_inj {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {opt₁ opt₂ : Option (Fin n)} (heq : extend r opt₁ = extend r opt₂) : opt₁ = opt₂ := by
  cases opt₁ with
  | none =>
    cases opt₂ with
    | none => rfl
    | some u₂ =>
      have h := congrFun (congrFun heq u₂.castSucc) (Fin.last n)
      simp only [extend_castSucc_last, leR_refl, decide_true, Bool.not_true] at h
      contradiction
  | some u₁ =>
    cases opt₂ with
    | none =>
      have h := congrFun (congrFun heq u₁.castSucc) (Fin.last n)
      simp only [extend_castSucc_last, leR_refl, decide_true, Bool.not_true] at h
      contradiction
    | some u₂ =>
      congr 1
      apply upSet_inj hr
      ext x
      have h := congrFun (congrFun heq x.castSucc) (Fin.last n)
      simp only [extend_castSucc_last, Bool.not_inj_iff, decide_eq_decide] at h
      simp only [mem_upSet, h]

lemma exists_extend_of_restrict {n : ℕ} {r' : Fin (n + 1) → Fin (n + 1) → Bool}
    (hr' : IsValid r') :
    ∃ opt : Option (Fin n), (∀ u, opt = some u → u ∈ CU (restrict r')) ∧
      r' = extend (restrict r') opt := by
  let r := restrict r'
  have hr : IsValid r := restrict_valid hr'
  let U : Finset (Fin n) := Finset.univ.filter (fun x => r' x.castSucc (Fin.last n) = false)
  by_cases hU : U = ∅
  · refine ⟨none, by simp, ?_⟩
    funext x y
    refine Fin.lastCases ?_ (fun y0 => ?_) y
    · refine Fin.lastCases ?_ (fun x0 => ?_) x
      · rw [extend_last, r_irrefl hr']
      · rw [extend_castSucc_last]
        cases h : r' x0.castSucc (Fin.last n)
        · have hxU : x0 ∈ U := by simp [U, h]
          rw [hU] at hxU; exact False.elim (Finset.notMem_empty x0 hxU)
        · rfl
    · refine Fin.lastCases ?_ (fun x0 => ?_) x
      · rw [extend_last]
        cases h : r' (Fin.last n) y0.castSucc
        · rfl
        · have hlt := hr'.1 (Fin.last n) y0.castSucc h
          exact False.elim (not_lt.mpr (Fin.le_last y0.castSucc) hlt)
      · rw [extend_castSucc_castSucc]; rfl
  · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
    let u := U.min' hUne
    have huU : u ∈ U := Finset.min'_mem U hUne
    have hUchain : IsChain U r := by
      intro x hx y hy
      by_contra hnot
      push Not at hnot
      have hinc : incomp r x y := (incomp_iff r x y).mpr hnot
      have hx' : r' x.castSucc (Fin.last n) = false := (Finset.mem_filter.mp hx).2
      have hy' : r' y.castSucc (Fin.last n) = false := (Finset.mem_filter.mp hy).2
      have hLx : r' (Fin.last n) x.castSucc = false := by
        cases h : r' (Fin.last n) x.castSucc
        · rfl
        · exact False.elim (not_lt.mpr (Fin.le_last _) (hr'.1 _ _ h))
      have hLy : r' (Fin.last n) y.castSucc = false := by
        cases h : r' (Fin.last n) y.castSucc
        · rfl
        · exact False.elim (not_lt.mpr (Fin.le_last _) (hr'.1 _ _ h))
      apply hr'.2.2 x.castSucc y.castSucc (Fin.last n)
      refine ⟨⟨by simpa [Fin.castSucc_inj] using hinc.1, hinc.2.1, hinc.2.2⟩,
              ⟨Fin.castSucc_ne_last y, hy', hLy⟩,
              ⟨Fin.castSucc_ne_last x, hx', hLx⟩⟩
    have hUeq : upSet r u = U := by
      ext x
      rw [mem_upSet]
      constructor
      · intro hux
        rcases hux with rfl | hux
        · exact huU
        · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hxL : r' x.castSucc (Fin.last n)
          · rfl
          · have huL := hr'.2.1 u.castSucc x.castSucc (Fin.last n) hux hxL
            have huF := (Finset.mem_filter.mp huU).2
            rw [huF] at huL; contradiction
      · intro hxU
        exact (hUchain.leR_iff_le hr huU hxU).mpr (Finset.min'_le U x hxU)
    have huCU : u ∈ CU r := by
      rw [mem_CU, hUeq]; exact hUchain
    refine ⟨some u, ?_, ?_⟩
    · intro w hw; cases hw; exact huCU
    · funext x y
      refine Fin.lastCases ?_ (fun y0 => ?_) y
      · refine Fin.lastCases ?_ (fun x0 => ?_) x
        · rw [extend_last, r_irrefl hr']
        · rw [extend_castSucc_last]
          have hmem : leR r u x0 ↔ r' x0.castSucc (Fin.last n) = false := by
            have := (Finset.ext_iff.mp hUeq x0)
            simpa [mem_upSet, U] using this
          cases h : r' x0.castSucc (Fin.last n)
          · have h1 : leR (restrict r') u x0 := hmem.mpr h
            simp [h1]
          · have hnot : ¬ leR (restrict r') u x0 := fun hc => by rw [hmem.mp hc] at h; contradiction
            simp [hnot]
      · refine Fin.lastCases ?_ (fun x0 => ?_) x
        · rw [extend_last]
          cases h : r' (Fin.last n) y0.castSucc
          · rfl
          · exact False.elim (not_lt.mpr (Fin.le_last _) (hr'.1 _ _ h))
        · rw [extend_castSucc_castSucc]; rfl

/-! ## Two-type state predicates `IsStateT2` and `IsStateT1` and their transitions -/

def IsStateT2 {n : ℕ} (r : Fin n → Fin n → Bool) (a b : ℕ) : Prop :=
  ∃ m₁ m₂ : Fin n, m₁ ≠ m₂ ∧ maxElts r = {m₁, m₂} ∧
    ((CU r).filter (fun u => leR r u m₁)).card = a ∧
    ((CU r).filter (fun u => leR r u m₂)).card = b

def IsStateT1 {n : ℕ} (r : Fin n → Fin n → Bool) (a b c : ℕ) : Prop :=
  ∃ m : Fin n, maxElts r = {m} ∧
    let C₀ := (CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)
    ∃ C₁ C₂ : Finset (Fin n),
      Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧
      CU r = C₀ ∪ C₁ ∪ C₂ ∧
      IsChain C₁ r ∧ IsChain C₂ r ∧
      (∀ u ∈ C₁, ∀ v ∈ C₂, incomp r u v) ∧
      C₁.card = a ∧ C₂.card = b ∧ C₀.card = c

lemma IsStateT2.symm {n : ℕ} {r : Fin n → Fin n → Bool} {a b : ℕ}
    (h : IsStateT2 r a b) : IsStateT2 r b a := by
  obtain ⟨m₁, m₂, hne, hmax, hc1, hc2⟩ := h
  refine ⟨m₂, m₁, hne.symm, ?_, hc2, hc1⟩
  rw [hmax, Finset.pair_comm]

lemma maxElts_leR_eq {n : ℕ} {r : Fin n → Fin n → Bool} {m x : Fin n}
    (hm : m ∈ maxElts r) (h : leR r m x) : x = m := by
  rcases h with rfl | h
  · rfl
  · rw [(mem_maxElts r m).mp hm x] at h; contradiction

/-- Structural decomposition of `CU r` in state `T2`. -/
lemma T2_decomp {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {m₁ m₂ : Fin n} (hne : m₁ ≠ m₂) (hmax : maxElts r = {m₁, m₂}) :
    let C₁ := (CU r).filter (fun u => leR r u m₁)
    let C₂ := (CU r).filter (fun u => leR r u m₂)
    Disjoint C₁ C₂ ∧ CU r = C₁ ∪ C₂ ∧ IsChain C₁ r ∧ IsChain C₂ r ∧
    (∀ u ∈ C₁, ∀ v ∈ C₂, incomp r u v) ∧
    (∀ u ∈ C₁, upSet r u = C₁.filter (fun v => leR r u v)) ∧
    (∀ u ∈ C₂, upSet r u = C₂.filter (fun v => leR r u v)) := by
  intro C₁ C₂
  have hm₁ : m₁ ∈ maxElts r := by rw [hmax]; simp
  have hm₂ : m₂ ∈ maxElts r := by rw [hmax]; simp
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have huCU : u ∈ CU r := (Finset.mem_filter.mp hu1).1
    have h1 : leR r u m₁ := (Finset.mem_filter.mp hu1).2
    have h2 : leR r u m₂ := (Finset.mem_filter.mp hu2).2
    rcases (mem_CU r u).mp huCU m₁ ((mem_upSet r u m₁).mpr h1) m₂ ((mem_upSet r u m₂).mpr h2) with h | h
    · exact hne (maxElts_leR_eq hm₁ h).symm
    · exact hne (maxElts_leR_eq hm₂ h)
  have hunion : CU r = C₁ ∪ C₂ := by
    ext u
    simp only [Finset.mem_union, C₁, C₂, Finset.mem_filter]
    constructor
    · intro hu
      obtain ⟨m, hm, hum⟩ := exists_max_above hr u
      rw [hmax, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact Or.inl ⟨hu, hum⟩
      · exact Or.inr ⟨hu, hum⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hincomp : ∀ u ∈ C₁, ∀ v ∈ C₂, incomp r u v := by
    intro u hu v hv
    rw [incomp_iff]
    constructor
    · intro huv
      have hum2 : leR r u m₂ := leR_trans hr huv (Finset.mem_filter.mp hv).2
      exact Finset.disjoint_left.mp hdisj hu (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hum2⟩)
    · intro hvu
      have hvm1 : leR r v m₁ := leR_trans hr hvu (Finset.mem_filter.mp hu).2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hvm1⟩) hv
  have hC1chain : IsChain C₁ r := by
    intro x hx y hy
    by_contra hnot
    push Not at hnot
    have hxy : incomp r x y := (incomp_iff r x y).mpr hnot
    have hm2C2 : m₂ ∈ C₂ := Finset.mem_filter.mpr ⟨maxElts_mem_CU hm₂, leR_refl r m₂⟩
    have hxm2 : incomp r x m₂ := hincomp x hx m₂ hm2C2
    have hym2 : incomp r y m₂ := hincomp y hy m₂ hm2C2
    exact hr.2.2 x y m₂ ⟨hxy, hym2, hxm2⟩
  have hC2chain : IsChain C₂ r := by
    intro x hx y hy
    by_contra hnot
    push Not at hnot
    have hxy : incomp r x y := (incomp_iff r x y).mpr hnot
    have hm1C1 : m₁ ∈ C₁ := Finset.mem_filter.mpr ⟨maxElts_mem_CU hm₁, leR_refl r m₁⟩
    have hxm1 : incomp r x m₁ := incomp_symm (hincomp m₁ hm1C1 x hx)
    have hym1 : incomp r y m₁ := incomp_symm (hincomp m₁ hm1C1 y hy)
    exact hr.2.2 x y m₁ ⟨hxy, hym1, hxm1⟩
  have hup1 : ∀ u ∈ C₁, upSet r u = C₁.filter (fun v => leR r u v) := by
    intro u hu
    have huCU := (Finset.mem_filter.mp hu).1
    have hum1 := (Finset.mem_filter.mp hu).2
    ext v
    simp only [mem_upSet, Finset.mem_filter, C₁]
    constructor
    · intro huv
      refine ⟨⟨CU_upward hr huCU huv, ?_⟩, huv⟩
      rcases (mem_CU r u).mp huCU v ((mem_upSet r u v).mpr huv) m₁ ((mem_upSet r u m₁).mpr hum1) with h | h
      · exact h
      · rw [maxElts_leR_eq hm₁ h]; exact leR_refl r m₁
    · exact fun h => h.2
  have hup2 : ∀ u ∈ C₂, upSet r u = C₂.filter (fun v => leR r u v) := by
    intro u hu
    have huCU := (Finset.mem_filter.mp hu).1
    have hum2 := (Finset.mem_filter.mp hu).2
    ext v
    simp only [mem_upSet, Finset.mem_filter, C₂]
    constructor
    · intro huv
      refine ⟨⟨CU_upward hr huCU huv, ?_⟩, huv⟩
      rcases (mem_CU r u).mp huCU v ((mem_upSet r u v).mpr huv) m₂ ((mem_upSet r u m₂).mpr hum2) with h | h
      · exact h
      · rw [maxElts_leR_eq hm₂ h]; exact leR_refl r m₂
    · exact fun h => h.2
  exact ⟨hdisj, hunion, hC1chain, hC2chain, hincomp, hup1, hup2⟩

/-- Helper: `upSet (extend r none) x.castSucc = (upSet r x).map castSucc ∪ {last n}`. -/
lemma upSet_extend_none_cast {n : ℕ} (r : Fin n → Fin n → Bool) (x : Fin n) :
    upSet (extend r none) x.castSucc =
      insert (Fin.last n) ((upSet r x).map Fin.castSuccEmb) := by
  ext y
  refine Fin.lastCases ?_ (fun y0 => ?_) y
  · simp [mem_upSet, leR, extend_castSucc_last]
  · simp [mem_upSet, leR, extend_castSucc_castSucc, Fin.castSucc_ne_last]

lemma upSet_extend_none_last {n : ℕ} (r : Fin n → Fin n → Bool) :
    upSet (extend r none) (Fin.last n) = {Fin.last n} := by
  ext y
  refine Fin.lastCases ?_ (fun y0 => ?_) y
  · simp [mem_upSet, leR]
  · simp [mem_upSet, leR, extend_last, (Fin.castSucc_ne_last y0).symm]

lemma CU_extend_none {n : ℕ} (r : Fin n → Fin n → Bool) :
    CU (extend r none) = insert (Fin.last n) ((CU r).map Fin.castSuccEmb) := by
  ext x
  refine Fin.lastCases ?_ (fun x0 => ?_) x
  · simp only [mem_CU, upSet_extend_none_last, Finset.mem_insert, true_or, iff_true]
    intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb
    exact Or.inl (leR_refl _ _)
  · simp only [mem_CU, Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
               Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
    rw [upSet_extend_none_cast]
    constructor
    · intro hch a ha b hb
      have ha' : a.castSucc ∈ insert (Fin.last n) ((upSet r x0).map Fin.castSuccEmb) :=
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      have hb' : b.castSucc ∈ insert (Fin.last n) ((upSet r x0).map Fin.castSuccEmb) :=
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
      rcases hch a.castSucc ha' b.castSucc hb' with h | h
      · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
      · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
    · intro hch a ha b hb
      simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply] at ha hb
      rcases ha with rfl | ⟨a0, ha0, rfl⟩
      · rcases hb with rfl | ⟨b0, _, rfl⟩
        · exact Or.inl (leR_refl _ _)
        · exact Or.inr (Or.inr (extend_castSucc_last r none b0))
      · rcases hb with rfl | ⟨b0, hb0, rfl⟩
        · exact Or.inl (Or.inr (extend_castSucc_last r none a0))
        · rcases hch a0 ha0 b0 hb0 with h | h
          · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
          · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)

lemma maxElts_extend_none {n : ℕ} (r : Fin n → Fin n → Bool) :
    maxElts (extend r none) = {Fin.last n} := by
  ext x
  refine Fin.lastCases ?_ (fun x0 => ?_) x
  · simp [mem_maxElts, extend_last]
  · simp only [mem_maxElts, Finset.mem_singleton, Fin.castSucc_ne_last, iff_false, not_forall]
    exact ⟨Fin.last n, by simp [extend_castSucc_last]⟩

/-- Transition `T2 a b` with `none` -> `T1 a b 1`. -/
lemma trans_T2_none {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {a b : ℕ}
    (h : IsStateT2 r a b) : IsStateT1 (extend r none) a b 1 := by
  obtain ⟨m₁, m₂, hne, hmax, hc1, hc2⟩ := h
  have hm₁ : m₁ ∈ maxElts r := by rw [hmax]; simp
  have hm₂ : m₂ ∈ maxElts r := by rw [hmax]; simp
  obtain ⟨hdisj, hunion, hC1ch, hC2ch, hinc, _, _⟩ := T2_decomp hr hne hmax
  set C₁ := (CU r).filter (fun u => leR r u m₁)
  set C₂ := (CU r).filter (fun u => leR r u m₂)
  refine ⟨Fin.last n, maxElts_extend_none r, ?_⟩
  dsimp only
  set C₀' := (CU (extend r none)).filter
    (fun u => ∀ v ∈ CU (extend r none), leR (extend r none) u v ∨ leR (extend r none) v u)
  have hC0' : C₀' = {Fin.last n} := by
    ext x
    simp only [C₀', Finset.mem_filter, CU_extend_none, Finset.mem_insert, Finset.mem_map,
               Fin.castSuccEmb_apply, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨x0, hx0, rfl⟩, hall⟩
      · rfl
      · exfalso
        rw [hunion, Finset.mem_union] at hx0
        rcases hx0 with hx1 | hx2
        · have hm2CU : m₂ ∈ CU r := maxElts_mem_CU hm₂
          have hm2C2 : m₂ ∈ C₂ := Finset.mem_filter.mpr ⟨hm2CU, leR_refl r m₂⟩
          have hcomp := hall m₂.castSucc (Or.inr ⟨m₂, hm2CU, rfl⟩)
          have hin := hinc x0 hx1 m₂ hm2C2
          rw [incomp_iff] at hin
          rcases hcomp with h1 | h2
          · exact hin.1 (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h1)
          · exact hin.2 (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h2)
        · have hm1CU : m₁ ∈ CU r := maxElts_mem_CU hm₁
          have hm1C1 : m₁ ∈ C₁ := Finset.mem_filter.mpr ⟨hm1CU, leR_refl r m₁⟩
          have hcomp := hall m₁.castSucc (Or.inr ⟨m₁, hm1CU, rfl⟩)
          have hin := hinc m₁ hm1C1 x0 hx2
          rw [incomp_iff] at hin
          rcases hcomp with h1 | h2
          · exact hin.2 (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h1)
          · exact hin.1 (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h2)
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro v (rfl | ⟨v0, _, rfl⟩)
      · exact Or.inl (leR_refl _ _)
      · exact Or.inr (Or.inr (extend_castSucc_last r none v0))
  refine ⟨C₁.map Fin.castSuccEmb, C₂.map Fin.castSuccEmb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC0']; simp [Fin.castSucc_ne_last]
  · rw [hC0']; simp [Fin.castSucc_ne_last]
  · exact Finset.disjoint_map Fin.castSuccEmb |>.mpr hdisj
  · rw [hC0', CU_extend_none, hunion, Finset.map_union]
    ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
  · intro x hx y hy
    simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := hx; obtain ⟨y0, hy0, rfl⟩ := hy
    rcases hC1ch x0 hx0 y0 hy0 with h | h
    · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
    · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
  · intro x hx y hy
    simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := hx; obtain ⟨y0, hy0, rfl⟩ := hy
    rcases hC2ch x0 hx0 y0 hy0 with h | h
    · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
    · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
  · intro x hx y hy
    simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := hx; obtain ⟨y0, hy0, rfl⟩ := hy
    have hi := hinc x0 hx0 y0 hy0
    exact ⟨by simpa [Fin.castSucc_inj] using hi.1,
           by simpa [extend_castSucc_castSucc] using hi.2.1,
           by simpa [extend_castSucc_castSucc] using hi.2.2⟩
  · rw [Finset.card_map, hc1]
  · rw [Finset.card_map, hc2]
  · rw [hC0', Finset.card_singleton]

/-- Transition `T1 a b c` with `none` -> `T1 a b (c + 1)`. -/
lemma trans_T1_none {n : ℕ} {r : Fin n → Fin n → Bool} {a b c : ℕ}
    (h : IsStateT1 r a b c) : IsStateT1 (extend r none) a b (c + 1) := by
  obtain ⟨m, hmax, C₁, C₂, hd01, hd02, hd12, hunion, hC1ch, hC2ch, hinc, hc1, hc2, hc0⟩ := h
  set C₀ := (CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)
  refine ⟨Fin.last n, maxElts_extend_none r, ?_⟩
  dsimp only
  set C₀' := (CU (extend r none)).filter
    (fun u => ∀ v ∈ CU (extend r none), leR (extend r none) u v ∨ leR (extend r none) v u)
  have hC0' : C₀' = insert (Fin.last n) (C₀.map Fin.castSuccEmb) := by
    ext x
    refine Fin.lastCases ?_ (fun x0 => ?_) x
    · simp only [C₀', Finset.mem_filter, CU_extend_none, Finset.mem_insert, true_or, true_and,
                 iff_true]
      intro v hv
      simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hv
      rcases hv with rfl | ⟨v0, _, rfl⟩
      · exact Or.inl (leR_refl _ _)
      · exact Or.inr (Or.inr (extend_castSucc_last r none v0))
    · simp only [C₀', C₀, Finset.mem_filter, CU_extend_none, Finset.mem_insert, Finset.mem_map,
                 Fin.castSuccEmb_apply, Fin.castSucc_ne_last, false_or, Fin.castSucc_inj,
                 exists_eq_right]
      constructor
      · rintro ⟨hx0, hall⟩
        refine ⟨hx0, fun v hv => ?_⟩
        rcases hall v.castSucc (Or.inr ⟨v, hv, rfl⟩) with h1 | h2
        · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h1)
        · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h2)
      · rintro ⟨hx0, hall⟩
        refine ⟨hx0, ?_⟩
        rintro v (rfl | ⟨v0, hv0, rfl⟩)
        · exact Or.inl (Or.inr (extend_castSucc_last r none x0))
        · rcases hall v0 hv0 with h1 | h2
          · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h1)
          · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h2)
  refine ⟨C₁.map Fin.castSuccEmb, C₂.map Fin.castSuccEmb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC0', Finset.disjoint_insert_left]
    exact ⟨by simp [Fin.castSucc_ne_last], (Finset.disjoint_map Fin.castSuccEmb).mpr hd01⟩
  · rw [hC0', Finset.disjoint_insert_left]
    exact ⟨by simp [Fin.castSucc_ne_last], (Finset.disjoint_map Fin.castSuccEmb).mpr hd02⟩
  · exact (Finset.disjoint_map Fin.castSuccEmb).mpr hd12
  · rw [hC0', CU_extend_none, hunion, Finset.map_union, Finset.map_union]
    ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
  · intro x hx y hy
    simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := hx; obtain ⟨y0, hy0, rfl⟩ := hy
    rcases hC1ch x0 hx0 y0 hy0 with h | h
    · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
    · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
  · intro x hx y hy
    simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := hx; obtain ⟨y0, hy0, rfl⟩ := hy
    rcases hC2ch x0 hx0 y0 hy0 with h | h
    · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
    · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
  · intro x hx y hy
    simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := hx; obtain ⟨y0, hy0, rfl⟩ := hy
    have hi := hinc x0 hx0 y0 hy0
    exact ⟨by simpa [Fin.castSucc_inj] using hi.1,
           by simpa [extend_castSucc_castSucc] using hi.2.1,
           by simpa [extend_castSucc_castSucc] using hi.2.2⟩
  · rw [Finset.card_map, hc1]
  · rw [Finset.card_map, hc2]
  · rw [hC0', Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map, hc0]

/-- Helper for `extend r (some u)`: `upSet r' x.castSucc` when `leR r u x`. -/
lemma upSet_extend_some_in {n : ℕ} (r : Fin n → Fin n → Bool) (u x : Fin n) (hux : leR r u x) :
    upSet (extend r (some u)) x.castSucc = (upSet r x).map Fin.castSuccEmb := by
  ext y
  refine Fin.lastCases ?_ (fun y0 => ?_) y
  · rw [mem_upSet, leR, extend_castSucc_last]
    simp [hux, Fin.castSucc_ne_last]
  · simp [mem_upSet, leR, extend_castSucc_castSucc]

/-- Helper for `extend r (some u)`: `upSet r' x.castSucc` when `¬ leR r u x`. -/
lemma upSet_extend_some_out {n : ℕ} (r : Fin n → Fin n → Bool) (u x : Fin n) (hux : ¬ leR r u x) :
    upSet (extend r (some u)) x.castSucc =
      insert (Fin.last n) ((upSet r x).map Fin.castSuccEmb) := by
  ext y
  refine Fin.lastCases ?_ (fun y0 => ?_) y
  · rw [mem_upSet, leR, extend_castSucc_last]
    simp [hux]
  · simp [mem_upSet, leR, extend_castSucc_castSucc, Fin.castSucc_ne_last]

lemma upSet_extend_some_last {n : ℕ} (r : Fin n → Fin n → Bool) (u : Fin n) :
    upSet (extend r (some u)) (Fin.last n) = {Fin.last n} := by
  ext y
  refine Fin.lastCases ?_ (fun y0 => ?_) y
  · simp [mem_upSet, leR]
  · simp [mem_upSet, leR, extend_last, (Fin.castSucc_ne_last y0).symm]

/-- Transition `T1` with `some u` (`u ∈ CU r`) -> `T2 (upSet r u).card 1`. -/
lemma trans_T1_some {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {m : Fin n} (hmax : maxElts r = {m}) {u : Fin n} (hu : u ∈ CU r) :
    IsStateT2 (extend r (some u)) (upSet r u).card 1 := by
  have hall_m : ∀ x : Fin n, leR r x m := by
    intro x
    obtain ⟨m', hm', hxm'⟩ := exists_max_above hr x
    rw [hmax, Finset.mem_singleton] at hm'
    subst hm'; exact hxm'
  have hum : leR r u m := hall_m u
  have hmax' : maxElts (extend r (some u)) = {m.castSucc, Fin.last n} := by
    ext x
    refine Fin.lastCases ?_ (fun x0 => ?_) x
    · simp [mem_maxElts, extend_last]
    · simp only [mem_maxElts, Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj,
                 Fin.castSucc_ne_last, or_false]
      constructor
      · intro hx
        rcases hall_m x0 with rfl | hxm
        · rfl
        · have := hx m.castSucc
          rw [extend_castSucc_castSucc] at this
          rw [hxm] at this; contradiction
      · intro hx0m y
        subst hx0m
        refine Fin.lastCases ?_ (fun y0 => ?_) y
        · simp [extend_castSucc_last, hum]
        · rw [extend_castSucc_castSucc]
          exact (mem_maxElts r x0).mp (by rw [hmax]; simp) y0
  refine ⟨m.castSucc, Fin.last n, Fin.castSucc_ne_last m, hmax', ?_, ?_⟩
  · -- C₁' = (upSet r u).map castSuccEmb
    have hC1' : (CU (extend r (some u))).filter (fun x => leR (extend r (some u)) x m.castSucc) =
        (upSet r u).map Fin.castSuccEmb := by
      ext x
      refine Fin.lastCases ?_ (fun x0 => ?_) x
      · simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last,
                   and_false, exists_false, iff_false, not_and]
        rintro _ (h | h)
        · exact Fin.castSucc_ne_last m h.symm
        · rw [extend_last] at h; contradiction
      · simp only [Finset.mem_filter, mem_CU, Finset.mem_map, Fin.castSuccEmb_apply,
                   Fin.castSucc_inj, exists_eq_right, mem_upSet]
        constructor
        · rintro ⟨hch, _⟩
          by_contra hnot
          -- Then x0 is below BOTH m.castSucc and Fin.last n in extend r (some u)
          have hm_in : m.castSucc ∈ upSet (extend r (some u)) x0.castSucc := by
            rw [mem_upSet]; simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using hall_m x0
          have hL_in : Fin.last n ∈ upSet (extend r (some u)) x0.castSucc := by
            rw [upSet_extend_some_out r u x0 hnot]; simp
          rcases hch m.castSucc hm_in (Fin.last n) hL_in with h | h
          · rcases h with h | h
            · exact Fin.castSucc_ne_last m h
            · simp [extend_castSucc_last, hum] at h
          · rcases h with h | h
            · exact Fin.castSucc_ne_last m h.symm
            · rw [extend_last] at h; contradiction
        · intro hux
          refine ⟨?_, by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using hall_m x0⟩
          rw [upSet_extend_some_in r u x0 hux]
          have hx0CU : x0 ∈ CU r := CU_upward hr hu hux
          intro a ha b hb
          simp only [Finset.mem_map, Fin.castSuccEmb_apply] at ha hb
          obtain ⟨a0, ha0, rfl⟩ := ha; obtain ⟨b0, hb0, rfl⟩ := hb
          rcases (mem_CU r x0).mp hx0CU a0 ha0 b0 hb0 with h | h
          · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
          · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
    rw [hC1', Finset.card_map]
  · -- C₂' = {Fin.last n}
    have hC2' : (CU (extend r (some u))).filter (fun x => leR (extend r (some u)) x (Fin.last n)) =
        {Fin.last n} := by
      ext x
      refine Fin.lastCases ?_ (fun x0 => ?_) x
      · simp only [Finset.mem_filter, mem_CU, upSet_extend_some_last, Finset.mem_singleton,
                   iff_true]
        refine ⟨fun a ha b hb => ?_, leR_refl _ _⟩
        simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb
        exact Or.inl (leR_refl _ _)
      · simp only [Finset.mem_filter, mem_CU, Finset.mem_singleton, Fin.castSucc_ne_last, iff_false]
        rintro ⟨hch, hxL⟩
        have hnot : ¬ leR r u x0 := by
          rcases hxL with h | h
          · exact False.elim (Fin.castSucc_ne_last x0 h)
          · simp only [extend_castSucc_last, Bool.not_eq_true', decide_eq_false_iff_not] at h
            exact h
        have hm_in : m.castSucc ∈ upSet (extend r (some u)) x0.castSucc := by
          rw [mem_upSet]; simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using hall_m x0
        have hL_in : Fin.last n ∈ upSet (extend r (some u)) x0.castSucc := by
          rw [mem_upSet]; exact hxL
        rcases hch m.castSucc hm_in (Fin.last n) hL_in with h | h
        · rcases h with h | h
          · exact Fin.castSucc_ne_last m h
          · simp [extend_castSucc_last, hum] at h
        · rcases h with h | h
          · exact Fin.castSucc_ne_last m h.symm
          · rw [extend_last] at h; contradiction
    rw [hC2', Finset.card_singleton]

/-- Transition `T2 a b` with `some u` where `u ∈ C₁` (`leR r u m₁`) -> `T2 (upSet r u).card (b + 1)`. -/
lemma trans_T2_some_left {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {m₁ m₂ : Fin n} (hne : m₁ ≠ m₂) (hmax : maxElts r = {m₁, m₂})
    {u : Fin n} (hu : u ∈ (CU r).filter (fun x => leR r x m₁)) :
    IsStateT2 (extend r (some u)) (upSet r u).card (((CU r).filter (fun x => leR r x m₂)).card + 1) := by
  have hm₁ : m₁ ∈ maxElts r := by rw [hmax]; simp
  have hm₂ : m₂ ∈ maxElts r := by rw [hmax]; simp
  have huCU : u ∈ CU r := (Finset.mem_filter.mp hu).1
  have hum₁ : leR r u m₁ := (Finset.mem_filter.mp hu).2
  obtain ⟨hdisj, hunion, _, _, hinc, _, _⟩ := T2_decomp hr hne hmax
  set C₁ := (CU r).filter (fun x => leR r x m₁)
  set C₂ := (CU r).filter (fun x => leR r x m₂)
  have hnot_um₂ : ¬ leR r u m₂ := by
    intro h
    exact Finset.disjoint_left.mp hdisj hu (Finset.mem_filter.mpr ⟨huCU, h⟩)
  have hmax' : maxElts (extend r (some u)) = {m₁.castSucc, Fin.last n} := by
    ext x
    refine Fin.lastCases ?_ (fun x0 => ?_) x
    · simp [mem_maxElts, extend_last]
    · simp only [mem_maxElts, Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj,
                 Fin.castSucc_ne_last, or_false]
      constructor
      · intro hx
        have hx_max : x0 ∈ maxElts r := by
          rw [mem_maxElts]; intro v
          simpa [extend_castSucc_castSucc] using hx v.castSucc
        rw [hmax, Finset.mem_insert, Finset.mem_singleton] at hx_max
        rcases hx_max with rfl | rfl
        · rfl
        · have hL := hx (Fin.last n)
          simp only [extend_castSucc_last, Bool.not_eq_false', decide_eq_true_eq] at hL
          exact False.elim (hnot_um₂ hL)
      · intro hx0m y
        subst hx0m
        refine Fin.lastCases ?_ (fun y0 => ?_) y
        · simp [extend_castSucc_last, hum₁]
        · rw [extend_castSucc_castSucc]
          exact (mem_maxElts r x0).mp hm₁ y0
  refine ⟨m₁.castSucc, Fin.last n, Fin.castSucc_ne_last m₁, hmax', ?_, ?_⟩
  · -- C₁' = (upSet r u).map castSuccEmb
    have hC1' : (CU (extend r (some u))).filter (fun x => leR (extend r (some u)) x m₁.castSucc) =
        (upSet r u).map Fin.castSuccEmb := by
      ext x
      refine Fin.lastCases ?_ (fun x0 => ?_) x
      · simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last,
                   and_false, exists_false, iff_false, not_and]
        rintro _ (h | h)
        · exact Fin.castSucc_ne_last m₁ h.symm
        · rw [extend_last] at h; contradiction
      · simp only [Finset.mem_filter, mem_CU, Finset.mem_map, Fin.castSuccEmb_apply,
                   Fin.castSucc_inj, exists_eq_right, mem_upSet]
        constructor
        · rintro ⟨hch, hxm1⟩
          by_contra hnot
          have hm1_in : m₁.castSucc ∈ upSet (extend r (some u)) x0.castSucc :=
            (mem_upSet _ _ _).mpr hxm1
          have hL_in : Fin.last n ∈ upSet (extend r (some u)) x0.castSucc := by
            rw [upSet_extend_some_out r u x0 hnot]; simp
          rcases hch m₁.castSucc hm1_in (Fin.last n) hL_in with h | h
          · rcases h with h | h
            · exact Fin.castSucc_ne_last m₁ h
            · simp [extend_castSucc_last, hum₁] at h
          · rcases h with h | h
            · exact Fin.castSucc_ne_last m₁ h.symm
            · rw [extend_last] at h; contradiction
        · intro hux
          have hxm1 : leR r x0 m₁ := by
            rcases (mem_CU r u).mp huCU x0 ((mem_upSet r u x0).mpr hux) m₁ ((mem_upSet r u m₁).mpr hum₁) with h | h
            · exact h
            · rw [maxElts_leR_eq hm₁ h]; exact leR_refl r m₁
          refine ⟨?_, by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using hxm1⟩
          rw [upSet_extend_some_in r u x0 hux]
          have hx0CU : x0 ∈ CU r := CU_upward hr huCU hux
          intro a ha b hb
          simp only [Finset.mem_map, Fin.castSuccEmb_apply] at ha hb
          obtain ⟨a0, ha0, rfl⟩ := ha; obtain ⟨b0, hb0, rfl⟩ := hb
          rcases (mem_CU r x0).mp hx0CU a0 ha0 b0 hb0 with h | h
          · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
          · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
    rw [hC1', Finset.card_map]
  · -- C₂' = insert (Fin.last n) (C₂.map castSuccEmb)
    have hC2' : (CU (extend r (some u))).filter (fun x => leR (extend r (some u)) x (Fin.last n)) =
        insert (Fin.last n) (C₂.map Fin.castSuccEmb) := by
      ext x
      refine Fin.lastCases ?_ (fun x0 => ?_) x
      · simp only [Finset.mem_filter, mem_CU, upSet_extend_some_last, Finset.mem_insert,
                   true_or, iff_true]
        refine ⟨fun a ha b hb => ?_, leR_refl _ _⟩
        simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb
        exact Or.inl (leR_refl _ _)
      · simp only [Finset.mem_filter, mem_CU, Finset.mem_insert, Fin.castSucc_ne_last, false_or,
                   Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, C₂]
        constructor
        · rintro ⟨hch, hxL⟩
          have hnot_ux : ¬ leR r u x0 := by
            rcases hxL with h | h
            · exact False.elim (Fin.castSucc_ne_last x0 h)
            · simp only [extend_castSucc_last, Bool.not_eq_true', decide_eq_false_iff_not] at h
              exact h
          have hx0CU : x0 ∈ CU r := by
            rw [mem_CU]
            intro a ha b hb
            have ha' : a.castSucc ∈ upSet (extend r (some u)) x0.castSucc := by
              rw [upSet_extend_some_out r u x0 hnot_ux]
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
            have hb' : b.castSucc ∈ upSet (extend r (some u)) x0.castSucc := by
              rw [upSet_extend_some_out r u x0 hnot_ux]
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
            rcases hch a.castSucc ha' b.castSucc hb' with h | h
            · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
            · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
          have hnot_xm1 : ¬ leR r x0 m₁ := by
            intro hxm1
            have hm1_in : m₁.castSucc ∈ upSet (extend r (some u)) x0.castSucc := by
              rw [mem_upSet]; simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using hxm1
            have hL_in : Fin.last n ∈ upSet (extend r (some u)) x0.castSucc :=
              (mem_upSet _ _ _).mpr hxL
            rcases hch m₁.castSucc hm1_in (Fin.last n) hL_in with h | h
            · rcases h with h | h
              · exact Fin.castSucc_ne_last m₁ h
              · simp [extend_castSucc_last, hum₁] at h
            · rcases h with h | h
              · exact Fin.castSucc_ne_last m₁ h.symm
              · rw [extend_last] at h; contradiction
          have hx0_in_C2 : x0 ∈ C₂ := by
            have := hunion ▸ hx0CU
            rw [Finset.mem_union] at this
            rcases this with hx1 | hx2
            · exact False.elim (hnot_xm1 (Finset.mem_filter.mp hx1).2)
            · exact hx2
          exact ⟨(mem_CU r x0).mp hx0CU, (Finset.mem_filter.mp hx0_in_C2).2⟩
        · rintro ⟨hx0CU', hxm2⟩
          have hx0CU : x0 ∈ CU r := (mem_CU r x0).mpr hx0CU'
          have hx0C2 : x0 ∈ C₂ := Finset.mem_filter.mpr ⟨hx0CU, hxm2⟩
          have hnot_ux : ¬ leR r u x0 := ((incomp_iff r u x0).mp (hinc u hu x0 hx0C2)).1
          have hxL : leR (extend r (some u)) x0.castSucc (Fin.last n) :=
            Or.inr (by simp [extend_castSucc_last, hnot_ux])
          refine ⟨?_, hxL⟩
          rw [upSet_extend_some_out r u x0 hnot_ux]
          intro a ha b hb
          simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply] at ha hb
          rcases ha with rfl | ⟨a0, ha0, rfl⟩
          · rcases hb with rfl | ⟨b0, hb0, rfl⟩
            · exact Or.inl (leR_refl _ _)
            · -- b0 ∈ upSet r x0, so b0 ∈ C₂, so ¬ leR r u b0, hence b0 < last n
              have hb0C2 : b0 ∈ C₂ := by
                have hbCU := CU_upward hr hx0CU ((mem_upSet r x0 b0).mp hb0)
                have hbm2 : leR r b0 m₂ := by
                  rcases (mem_CU r x0).mp hx0CU b0 hb0 m₂ ((mem_upSet r x0 m₂).mpr hxm2) with h | h
                  · exact h
                  · rw [maxElts_leR_eq hm₂ h]; exact leR_refl r m₂
                exact Finset.mem_filter.mpr ⟨hbCU, hbm2⟩
              have hnot_ub : ¬ leR r u b0 := ((incomp_iff r u b0).mp (hinc u hu b0 hb0C2)).1
              exact Or.inr (Or.inr (by simp [extend_castSucc_last, hnot_ub]))
          · rcases hb with rfl | ⟨b0, hb0, rfl⟩
            · have ha0C2 : a0 ∈ C₂ := by
                have haCU := CU_upward hr hx0CU ((mem_upSet r x0 a0).mp ha0)
                have ham2 : leR r a0 m₂ := by
                  rcases (mem_CU r x0).mp hx0CU a0 ha0 m₂ ((mem_upSet r x0 m₂).mpr hxm2) with h | h
                  · exact h
                  · rw [maxElts_leR_eq hm₂ h]; exact leR_refl r m₂
                exact Finset.mem_filter.mpr ⟨haCU, ham2⟩
              have hnot_ua : ¬ leR r u a0 := ((incomp_iff r u a0).mp (hinc u hu a0 ha0C2)).1
              exact Or.inl (Or.inr (by simp [extend_castSucc_last, hnot_ua]))
            · rcases (mem_CU r x0).mp hx0CU a0 ha0 b0 hb0 with h | h
              · exact Or.inl (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
              · exact Or.inr (by simpa [leR, extend_castSucc_castSucc, Fin.castSucc_inj] using h)
    rw [hC2', Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]

/-! ## Structural decomposition of `CU r` in state `T1` and backward `descCount` -/

lemma T1_decomp {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {C₁ C₂ : Finset (Fin n)}
    (hd01 : Disjoint ((CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)) C₁)
    (hd02 : Disjoint ((CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)) C₂)
    (hunion : CU r = ((CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)) ∪ C₁ ∪ C₂)
    (hinc : ∀ u ∈ C₁, ∀ v ∈ C₂, incomp r u v) :
    let C₀ := (CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)
    IsChain C₀ r ∧
    (∀ u ∈ C₀, upSet r u = C₀.filter (fun v => leR r u v) ∪ ∅) ∧
    (∀ u ∈ C₁, upSet r u = C₁.filter (fun v => leR r u v) ∪ C₀) ∧
    (∀ u ∈ C₂, upSet r u = C₂.filter (fun v => leR r u v) ∪ C₀) := by
  intro C₀
  have hC0ch : IsChain C₀ r := by
    intro x hx y hy
    exact (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).1
  have hC0_up : ∀ u ∈ C₀, ∀ w, leR r u w → w ∈ C₀ := by
    intro u hu w huw
    have huCU := (Finset.mem_filter.mp hu).1
    have hall := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨CU_upward hr huCU huw, fun v hv => ?_⟩
    rcases hall v hv with huv | hvu
    · exact (mem_CU r u).mp huCU w ((mem_upSet r u w).mpr huw) v ((mem_upSet r u v).mpr huv)
    · exact Or.inr (leR_trans hr hvu huw)
  have hup0 : ∀ u ∈ C₀, upSet r u = C₀.filter (fun v => leR r u v) ∪ ∅ := by
    intro u hu
    ext w
    simp only [Finset.union_empty, mem_upSet, Finset.mem_filter]
    exact ⟨fun huw => ⟨hC0_up u hu w huw, huw⟩, fun h => h.2⟩
  have hC1_sub : C₁ ⊆ CU r := by
    intro u hu; rw [hunion]; simp [hu]
  have hC2_sub : C₂ ⊆ CU r := by
    intro u hu; rw [hunion]; simp [hu]
  have hup1 : ∀ u ∈ C₁, upSet r u = C₁.filter (fun v => leR r u v) ∪ C₀ := by
    intro u hu
    ext w
    simp only [mem_upSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro huw
      have hwCU : w ∈ CU r := CU_upward hr (hC1_sub hu) huw
      rw [hunion, Finset.mem_union, Finset.mem_union] at hwCU
      rcases hwCU with (hw0 | hw1) | hw2
      · exact Or.inr hw0
      · exact Or.inl ⟨hw1, huw⟩
      · exact False.elim (((incomp_iff r u w).mp (hinc u hu w hw2)).1 huw)
    · rintro (⟨_, huw⟩ | hw0)
      · exact huw
      · rcases (Finset.mem_filter.mp hw0).2 u (hC1_sub hu) with hwu | huw
        · exact False.elim (Finset.disjoint_left.mp hd01 (hC0_up w hw0 u hwu) hu)
        · exact huw
  have hup2 : ∀ u ∈ C₂, upSet r u = C₂.filter (fun v => leR r u v) ∪ C₀ := by
    intro u hu
    ext w
    simp only [mem_upSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro huw
      have hwCU : w ∈ CU r := CU_upward hr (hC2_sub hu) huw
      rw [hunion, Finset.mem_union, Finset.mem_union] at hwCU
      rcases hwCU with (hw0 | hw1) | hw2
      · exact Or.inr hw0
      · exact False.elim (((incomp_iff r w u).mp (hinc w hw1 u hu)).2 huw)
      · exact Or.inl ⟨hw2, huw⟩
    · rintro (⟨_, huw⟩ | hw0)
      · exact huw
      · rcases (Finset.mem_filter.mp hw0).2 u (hC2_sub hu) with hwu | huw
        · exact False.elim (Finset.disjoint_left.mp hd02 (hC0_up w hw0 u hwu) hu)
        · exact huw
  exact ⟨hC0ch, hup0, hup1, hup2⟩

/-- Backward descendant count: number of valid extensions `d` steps deeper from `r`. -/
def descCount : (d : ℕ) → {n : ℕ} → (Fin n → Fin n → Bool) → ℕ
  | 0, _, _ => 1
  | d + 1, n, r =>
    ∑ r' ∈ (ValidSet (n + 1)).filter (fun r' => restrict r' = r), descCount d r'

/-- Express `descCount (d + 1) r` as sum over `none` and `u ∈ CU r`. -/
lemma descCount_succ_eq {n d : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) :
    descCount (d + 1) r =
      descCount d (extend r none) + ∑ u ∈ CU r, descCount d (extend r (some u)) := by
  let S := (ValidSet (n + 1)).filter (fun r' => restrict r' = r)
  let T : Finset (Fin (n + 1) → Fin (n + 1) → Bool) :=
    insert (extend r none) ((CU r).image (fun u => extend r (some u)))
  have hST : S = T := by
    ext r'
    simp only [S, T, ValidSet, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hr', hres⟩
      obtain ⟨opt, hopt, heq⟩ := exists_extend_of_restrict hr'
      rw [hres] at hopt heq
      cases opt with
      | none => exact Or.inl heq
      | some u => exact Or.inr ⟨u, hopt u rfl, heq.symm⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨extend_valid hr none (by simp), restrict_extend r none⟩
      · exact ⟨extend_valid hr (some u) (fun w hw => by cases hw; exact hu), restrict_extend r (some u)⟩
  change ∑ r' ∈ S, descCount d r' = _
  rw [hST]
  have hnotmem : extend r none ∉ (CU r).image (fun u => extend r (some u)) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro u _ h
    have := extend_inj hr h
    contradiction
  rw [Finset.sum_insert hnotmem]
  congr 1
  refine Finset.sum_image ?_
  intro x _ y _ h
  have := extend_inj hr h
  exact Option.some.inj this

/-- Exact equality between `descCount d r` and `P` / `P.Q` by induction on `d`. -/
lemma descCount_eq (d : ℕ) :
    (∀ {n : ℕ} (r : Fin n → Fin n → Bool), IsValid r → ∀ a b, IsStateT2 r a b →
      descCount d r = P d a b) ∧
    (∀ {n : ℕ} (r : Fin n → Fin n → Bool), IsValid r → ∀ a b c, IsStateT1 r a b c →
      descCount d r = P.Q d a b c) := by
  induction d with
  | zero =>
    exact ⟨fun _ _ _ _ _ => by simp [descCount, P], fun _ _ _ _ _ _ => by simp [descCount, P.Q]⟩
  | succ d ih =>
    obtain ⟨ihP, ihQ⟩ := ih
    constructor
    · intro n r hr a b hst
      rw [descCount_succ_eq hr]
      have hnone : descCount d (extend r none) = P.Q d a b 1 :=
        ihQ (extend r none) (extend_valid hr none (by simp)) a b 1 (trans_T2_none hr hst)
      obtain ⟨m₁, m₂, hne, hmax, hc1, hc2⟩ := hst
      obtain ⟨hdisj, hunion, hC1ch, hC2ch, _, hup1, hup2⟩ := T2_decomp hr hne hmax
      set C₁ := (CU r).filter (fun u => leR r u m₁)
      set C₂ := (CU r).filter (fun u => leR r u m₂)
      rw [hunion, Finset.sum_union hdisj]
      have hsum1 : ∑ u ∈ C₁, descCount d (extend r (some u)) = ∑ i ∈ Finset.Icc 1 a, P d i (b + 1) := by
        have hpt : ∀ u ∈ C₁, descCount d (extend r (some u)) = P d (upSet r u).card (b + 1) := by
          intro u hu
          have huCU := (Finset.mem_filter.mp hu).1
          have hst' := trans_T2_some_left hr hne hmax hu
          rw [hc2] at hst'
          exact ihP _ (extend_valid hr (some u) (fun w hw => by cases hw; exact huCU)) _ _ hst'
        rw [Finset.sum_congr rfl hpt]
        have hchain := sum_over_chain hr C₁ ∅ hC1ch (Finset.disjoint_empty_right C₁)
          (fun u hu => by rw [Finset.union_empty]; exact hup1 u hu) (fun k => P d k (b + 1))
        simpa [hc1] using hchain
      have hsum2 : ∑ u ∈ C₂, descCount d (extend r (some u)) = ∑ j ∈ Finset.Icc 1 b, P d (a + 1) j := by
        have hpt : ∀ u ∈ C₂, descCount d (extend r (some u)) = P d (a + 1) (upSet r u).card := by
          intro u hu
          have huCU := (Finset.mem_filter.mp hu).1
          have hmax_sw : maxElts r = {m₂, m₁} := by rw [hmax, Finset.pair_comm]
          have hst' := (trans_T2_some_left hr hne.symm hmax_sw hu).symm
          rw [hc1] at hst'
          exact ihP _ (extend_valid hr (some u) (fun w hw => by cases hw; exact huCU)) _ _ hst'
        rw [Finset.sum_congr rfl hpt]
        have hchain := sum_over_chain hr C₂ ∅ hC2ch (Finset.disjoint_empty_right C₂)
          (fun u hu => by rw [Finset.union_empty]; exact hup2 u hu) (fun k => P d (a + 1) k)
        simpa [hc2] using hchain
      rw [hnone, hsum1, hsum2]
      simp only [P]; omega
    · intro n r hr a b c hst
      rw [descCount_succ_eq hr]
      have hnone : descCount d (extend r none) = P.Q d a b (c + 1) :=
        ihQ (extend r none) (extend_valid hr none (by simp)) a b (c + 1) (trans_T1_none hst)
      obtain ⟨m, hmax, C₁, C₂, hd01, hd02, hd12, hunion, hC1ch, hC2ch, hinc, hc1, hc2, hc0⟩ := hst
      set C₀ := (CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)
      obtain ⟨hC0ch, hup0, hup1, hup2⟩ := T1_decomp hr hd01 hd02 hunion hinc
      have hpt : ∀ u ∈ CU r, descCount d (extend r (some u)) = P d (upSet r u).card 1 := by
        intro u hu
        exact ihP _ (extend_valid hr (some u) (fun w hw => by cases hw; exact hu)) _ _
          (trans_T1_some hr hmax hu)
      rw [Finset.sum_congr rfl hpt, hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
          Finset.sum_union hd01]
      have hsum0 : ∑ u ∈ C₀, P d (upSet r u).card 1 = ∑ k ∈ Finset.Icc 1 c, P d k 1 := by
        have := sum_over_chain hr C₀ ∅ hC0ch (Finset.disjoint_empty_right C₀) hup0 (fun k => P d k 1)
        simpa [hc0] using this
      have hsum1 : ∑ u ∈ C₁, P d (upSet r u).card 1 = ∑ i ∈ Finset.Icc 1 a, P d (i + c) 1 := by
        have := sum_over_chain hr C₁ C₀ hC1ch hd01.symm hup1 (fun k => P d k 1)
        simpa [hc1, hc0] using this
      have hsum2 : ∑ u ∈ C₂, P d (upSet r u).card 1 = ∑ j ∈ Finset.Icc 1 b, P d (j + c) 1 := by
        have := sum_over_chain hr C₂ C₀ hC2ch hd02.symm hup2 (fun k => P d k 1)
        simpa [hc2, hc0] using this
      rw [hnone, hsum0, hsum1, hsum2]
      simp only [P.Q]; omega

lemma card_ValidSet_add (d : ℕ) : ∀ n, (ValidSet (n + d)).card = ∑ r ∈ ValidSet n, descCount d r := by
  induction d with
  | zero =>
    intro n; simp [descCount]
  | succ d ih =>
    intro n
    have hadd : n + (d + 1) = (n + 1) + d := by omega
    rw [hadd, ih (n + 1)]
    have hmaps : ∀ r' ∈ ValidSet (n + 1), restrict r' ∈ ValidSet n := by
      intro r' hr'
      simp only [ValidSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      exact restrict_valid hr'
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rfl

lemma card_ValidSet_succ (d : ℕ) : (ValidSet (d + 1)).card = P.Q d 0 0 1 := by
  have h1 := card_ValidSet_add d 1
  rw [show 1 + d = d + 1 by omega] at h1
  rw [h1]
  let r₀ : Fin 1 → Fin 1 → Bool := fun _ _ => false
  have hr₀_valid : IsValid r₀ := by
    refine ⟨by intro x y h; simp [r₀] at h, by intro x y z h; simp [r₀] at h, ?_⟩
    intro x y z ⟨⟨hne, _⟩, _⟩
    exact hne (Subsingleton.elim x y)
  have hV1 : ValidSet 1 = {r₀} := by
    ext r
    simp only [ValidSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hr
      funext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy; exact r_irrefl hr x
    · rintro rfl; exact hr₀_valid
  rw [hV1, Finset.sum_singleton]
  have hst0 : IsStateT1 r₀ 0 0 1 := by
    refine ⟨0, ?_, ∅, ∅, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · ext x; simp [mem_maxElts, r₀, Subsingleton.elim x 0]
    · simp
    · simp
    · simp
    · ext x; simp [mem_CU, r₀, leR, Subsingleton.elim x 0]
    · simp [IsChain]
    · simp [IsChain]
    · simp
    · have hCU : CU r₀ = {0} := by
        ext x; simp [mem_CU, upSet, r₀, leR, Subsingleton.elim x 0, IsChain]
      have hC0 : (CU r₀).filter (fun u => ∀ v ∈ CU r₀, leR r₀ u v ∨ leR r₀ v u) = {0} := by
        rw [hCU]; ext x; simp [leR]; tauto
      rw [hC0, Finset.card_singleton]
  exact (descCount_eq d).2 r₀ hr₀_valid 0 0 1 hst0


/-! ## Part 4: Combining Parts 1, 2, 3 into the PowerSeries identity -/

lemma a_eq_card_ValidSet (n : ℕ) : OMA.S_oeis_a356111.a n = (ValidSet n).card := by
  unfold OMA.S_oeis_a356111.a ValidSet
  congr 1

lemma a_zero : OMA.S_oeis_a356111.a 0 = 1 := by
  rw [a_eq_card_ValidSet]
  have h : ValidSet 0 = {Fin.elim0} := by
    ext r
    simp only [ValidSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext x; exact x.elim0
    · rintro rfl; refine ⟨fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩
  rw [h, Finset.card_singleton]

lemma a_succ (d : ℕ) : OMA.S_oeis_a356111.a (d + 1) = P.Q d 0 0 1 := by
  rw [a_eq_card_ValidSet, card_ValidSet_succ]

lemma baxter_succ (d : ℕ) : OMA.S_oeis_a356111.baxter (d + 1) = (B d 1 1 : ℚ) := by
  have hB : (B d 1 1 : ℚ) = ∑ q ∈ Finset.range (d + 1), (S_det (d - q) q 1 1 : ℚ) := by
    have h1 := B_eq_sum_S_det d
    have h2 : ((B d 1 1 : ℤ) : ℚ) = ((∑ q ∈ Finset.range (d + 1), S_det (d - q) q 1 1 : ℤ) : ℚ) :=
      congrArg Int.cast h1
    simpa using h2
  rw [hB]
  unfold OMA.S_oeis_a356111.baxter
  rw [if_neg (Nat.succ_ne_zero d)]
  refine (Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_).symm
  · intro q hq; simp only [Finset.mem_range] at hq; simp only [Finset.mem_Icc]; omega
  · intro x _ y _ h; dsimp only at h; omega
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨k - 1, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_range]; omega
  · intro q hq
    simp only [Finset.mem_range] at hq
    have hadd : d - q + q + 2 = d + 1 + 1 := by omega
    have hterm := S_det_eq_baxter_term (d - q) q
    rw [hadd] at hterm
    simpa [Nat.add_sub_cancel] using hterm

lemma coeff_D_zero :
    PowerSeries.coeff 0
      (PowerSeries.mk (fun n => OMA.S_oeis_a356111.baxter n) - 1 + PowerSeries.X) = 0 := by
  simp [OMA.S_oeis_a356111.baxter]

lemma coeff_D_succ (k : ℕ) :
    PowerSeries.coeff (k + 1)
      (PowerSeries.mk (fun n => OMA.S_oeis_a356111.baxter n) - 1 + PowerSeries.X) =
    2 * (hSeq k : ℚ) := by
  cases k with
  | zero =>
    simp only [Nat.zero_add, map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
               PowerSeries.coeff_X, ↓reduceIte]
    rw [baxter_succ 0]
    simp only [B, hSeq, Nat.cast_one, mul_one]
    norm_num
  | succ k =>
    have hne0 : k + 1 + 1 ≠ 0 := by omega
    have hne1 : k + 1 + 1 ≠ 1 := by omega
    simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
               PowerSeries.coeff_X, hne0, hne1, ↓reduceIte, sub_zero, add_zero]
    rw [baxter_succ (k + 1), ← two_mul_hSeq_succ k]
    push_cast; ring

lemma main_proof :
    (PowerSeries.mk (fun n => (OMA.S_oeis_a356111.a n : ℚ))) *
        (PowerSeries.mk (fun n => OMA.S_oeis_a356111.baxter n) - 1 + PowerSeries.X)
      = 2 * (PowerSeries.mk (fun n => OMA.S_oeis_a356111.baxter n) - 1 + PowerSeries.X)
        - 2 * PowerSeries.X := by
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => (OMA.S_oeis_a356111.a n : ℚ))
  set D : PowerSeries ℚ :=
    PowerSeries.mk (fun n => OMA.S_oeis_a356111.baxter n) - 1 + PowerSeries.X
  have hA : ∀ i, PowerSeries.coeff i A = (OMA.S_oeis_a356111.a i : ℚ) := fun i =>
    PowerSeries.coeff_mk i _
  have hD0 : PowerSeries.coeff 0 D = 0 := coeff_D_zero
  have hDs : ∀ k, PowerSeries.coeff (k + 1) D = 2 * (hSeq k : ℚ) := coeff_D_succ
  ext m
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i A * PowerSeries.coeff j D)]
  rw [two_mul D, two_mul PowerSeries.X]
  simp only [map_sub, map_add]
  cases m with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
               Nat.sub_zero, hD0, mul_zero, PowerSeries.coeff_X, zero_ne_one, ↓reduceIte,
               add_zero, sub_zero]
  | succ m =>
    cases m with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                 Nat.sub_zero, Nat.sub_self, hD0, mul_zero, add_zero, PowerSeries.coeff_X,
                 ↓reduceIte, hA, a_zero, hDs 0, hSeq, Nat.cast_one]
      norm_num
    | succ d =>
      have hne1 : d + 1 + 1 ≠ 1 := by omega
      simp only [PowerSeries.coeff_X, hne1, ↓reduceIte, add_zero, sub_zero]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, hD0, mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, hA, a_zero, Nat.cast_one, one_mul, hDs (d + 1)]
      have hinner :
          ∑ k ∈ Finset.range (d + 1),
            (OMA.S_oeis_a356111.a (k + 1) : ℚ) * PowerSeries.coeff (d + 1 + 1 - (k + 1)) D =
          2 * (hSeq (d + 1) : ℚ) := by
        have hterm : ∀ k ∈ Finset.range (d + 1),
            (OMA.S_oeis_a356111.a (k + 1) : ℚ) * PowerSeries.coeff (d + 1 + 1 - (k + 1)) D =
            2 * ((P.Q k 0 0 1 * hSeq (d - k) : ℕ) : ℚ) := by
          intro k hk
          have hkd : k ≤ d := by simp only [Finset.mem_range] at hk; omega
          have hsub : d + 1 + 1 - (k + 1) = (d - k) + 1 := by omega
          rw [hsub, hDs (d - k), a_succ k]
          push_cast; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hconv : ((∑ k ∈ Finset.range (d + 1), P.Q k 0 0 1 * hSeq (d - k) : ℕ) : ℚ) =
            ((hSeq (d + 1) : ℕ) : ℚ) := congrArg Nat.cast (Q001_conv_hSeq d)
        rw [← Nat.cast_sum, hconv]
      rw [hinner]

end A356111Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a356111.main :=
  A356111Proof.main_proof
