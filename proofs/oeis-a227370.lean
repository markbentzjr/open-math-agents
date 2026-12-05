import OMAStatements.S_oeis_a227370

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace A227370Proof

open OMA.S_oeis_a227370

/-! ## Section 1: Bit-strings, `bitsVal`, and correspondence with `code` -/

def bitsToXs (prev : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (b != prev) :: bitsToXs b bs

def xsToBits (prev : Bool) : List Bool → List Bool
  | [] => []
  | x :: xs => let b := afterBit prev x; b :: xsToBits b xs

def bitsVal (acc : Nat) : List Bool → Nat
  | [] => acc
  | b :: bs => bitsVal (2 * acc + b.toNat) bs

def lastBit (prev : Bool) : List Bool → Bool
  | [] => prev
  | b :: bs => lastBit b bs

lemma afterBit_bne (prev b : Bool) : afterBit prev (b != prev) = b := by
  cases prev <;> cases b <;> rfl

lemma bne_afterBit (prev x : Bool) : (afterBit prev x != prev) = x := by
  cases prev <;> cases x <;> rfl

lemma xsToBits_bitsToXs (prev : Bool) (bs : List Bool) :
    xsToBits prev (bitsToXs prev bs) = bs := by
  induction bs generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    simp [bitsToXs, xsToBits, afterBit_bne, ih]

lemma bitsToXs_xsToBits (prev : Bool) (xs : List Bool) :
    bitsToXs prev (xsToBits prev xs) = xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp [xsToBits, bitsToXs, bne_afterBit, ih]

lemma bitsToXs_length (prev : Bool) (bs : List Bool) :
    (bitsToXs prev bs).length = bs.length := by
  induction bs generalizing prev with
  | nil => rfl
  | cons b bs ih => simp [bitsToXs, ih]

lemma xsToBits_length (prev : Bool) (xs : List Bool) :
    (xsToBits prev xs).length = xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [xsToBits, ih]

lemma appendMoves_eq_bitsVal (acc : Nat) (prev : Bool) (xs : List Bool) :
    appendMoves acc prev xs = bitsVal acc (xsToBits prev xs) := by
  induction xs generalizing acc prev with
  | nil => rfl
  | cons x xs ih => simp [appendMoves, xsToBits, bitsVal, ih]

lemma code_eq_bitsVal (xs : List Bool) : code xs = bitsVal 1 (xsToBits true xs) :=
  appendMoves_eq_bitsVal 1 true xs

lemma code_bitsToXs (bs : List Bool) : code (bitsToXs true bs) = bitsVal 1 bs := by
  rw [code_eq_bitsVal, xsToBits_bitsToXs]

lemma bitsToXs_append (prev : Bool) (bs₁ bs₂ : List Bool) :
    bitsToXs prev (bs₁ ++ bs₂) = bitsToXs prev bs₁ ++ bitsToXs (lastBit prev bs₁) bs₂ := by
  induction bs₁ generalizing prev with
  | nil => rfl
  | cons b bs₁ ih => simp [bitsToXs, lastBit, ih]

lemma lastBit_append (prev : Bool) (bs₁ bs₂ : List Bool) :
    lastBit prev (bs₁ ++ bs₂) = lastBit (lastBit prev bs₁) bs₂ := by
  induction bs₁ generalizing prev with
  | nil => rfl
  | cons b bs₁ ih => simp [lastBit, ih]

lemma bitsVal_eq (acc : Nat) (bs : List Bool) :
    bitsVal acc bs = acc * 2 ^ bs.length + bitsVal 0 bs := by
  induction bs generalizing acc with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [ih (2 * acc + b.toNat), ih b.toNat]
    ring

lemma bitsVal_zero_lt (bs : List Bool) : bitsVal 0 bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [bitsVal_eq b.toNat bs]
    cases b <;> simp <;> omega

lemma bitsVal_one_bounds (bs : List Bool) :
    2 ^ bs.length ≤ bitsVal 1 bs ∧ bitsVal 1 bs < 2 ^ (bs.length + 1) := by
  rw [bitsVal_eq 1 bs, one_mul]
  have h := bitsVal_zero_lt bs
  constructor
  · omega
  · rw [pow_succ]; omega

lemma code_pos (xs : List Bool) : 1 ≤ code xs := by
  rw [code_eq_bitsVal]
  have h := (bitsVal_one_bounds (xsToBits true xs)).1
  have h2 : 1 ≤ 2 ^ (xsToBits true xs).length := Nat.one_le_pow _ _ (by decide)
  omega

lemma bitsVal_lt_of_length_lt {bs₁ bs₂ : List Bool} (h : bs₁.length < bs₂.length) :
    bitsVal 1 bs₁ < bitsVal 1 bs₂ := by
  have h1 := (bitsVal_one_bounds bs₁).2
  have h2 := (bitsVal_one_bounds bs₂).1
  have h3 : 2 ^ (bs₁.length + 1) ≤ 2 ^ bs₂.length :=
    Nat.pow_le_pow_right (by decide) h
  omega

lemma bitsVal_append (acc : Nat) (bs₁ bs₂ : List Bool) :
    bitsVal acc (bs₁ ++ bs₂) = bitsVal (bitsVal acc bs₁) bs₂ := by
  induction bs₁ generalizing acc with
  | nil => rfl
  | cons b bs₁ ih => simp [bitsVal, ih]

lemma bitsVal_lt_of_prefix {p t₁ t₂ : List Bool} (hlen : t₁.length = t₂.length) :
    bitsVal 1 (p ++ false :: t₁) < bitsVal 1 (p ++ true :: t₂) := by
  simp only [bitsVal_append, bitsVal, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  rw [bitsVal_eq (2 * bitsVal 1 p) t₁, bitsVal_eq (2 * bitsVal 1 p + 1) t₂, hlen]
  have h1 := bitsVal_zero_lt t₁
  rw [hlen] at h1
  nlinarith

lemma bitsVal_lt_decomp_aux {acc : Nat} {bs₁ bs₂ : List Bool}
    (hlen : bs₁.length = bs₂.length) (hlt : bitsVal acc bs₁ < bitsVal acc bs₂) :
    ∃ p t₁ t₂, bs₁ = p ++ false :: t₁ ∧ bs₂ = p ++ true :: t₂ ∧ t₁.length = t₂.length := by
  induction bs₁ generalizing acc bs₂ with
  | nil =>
    cases bs₂ with
    | nil => simp [bitsVal] at hlt
    | cons _ _ => simp at hlen
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ bs₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [bitsVal] at hlt
      cases b₁ <;> cases b₂
      · obtain ⟨p, t₁, t₂, h1, h2, hl⟩ := ih hlen hlt
        exact ⟨false :: p, t₁, t₂, by simp [h1], by simp [h2], hl⟩
      · exact ⟨[], bs₁, bs₂, rfl, rfl, hlen⟩
      · exfalso
        simp only [Bool.toNat_true, Bool.toNat_false] at hlt
        rw [bitsVal_eq (2 * acc + 1) bs₁, bitsVal_eq (2 * acc + 0) bs₂, hlen] at hlt
        have h2 := bitsVal_zero_lt bs₂
        nlinarith
      · obtain ⟨p, t₁, t₂, h1, h2, hl⟩ := ih hlen hlt
        exact ⟨true :: p, t₁, t₂, by simp [h1], by simp [h2], hl⟩

lemma bitsVal_lt_decomp {bs₁ bs₂ : List Bool}
    (hlen : bs₁.length = bs₂.length) (hlt : bitsVal 1 bs₁ < bitsVal 1 bs₂) :
    ∃ p t₁ t₂, bs₁ = p ++ false :: t₁ ∧ bs₂ = p ++ true :: t₂ ∧ t₁.length = t₂.length :=
  bitsVal_lt_decomp_aux hlen hlt

lemma bitsVal_inj {bs₁ bs₂ : List Bool} (h : bitsVal 1 bs₁ = bitsVal 1 bs₂) : bs₁ = bs₂ := by
  have hlen : bs₁.length = bs₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.ne_of_lt (bitsVal_lt_of_length_lt hlt) h
    · exact Nat.ne_of_gt (bitsVal_lt_of_length_lt hgt) h
  suffices ∀ acc (l₁ l₂ : List Bool), l₁.length = l₂.length → bitsVal acc l₁ = bitsVal acc l₂ → l₁ = l₂ from
    this 1 bs₁ bs₂ hlen h
  intro acc l₁
  induction l₁ generalizing acc with
  | nil => intro l₂ hl _; cases l₂ <;> [rfl; simp at hl]
  | cons b₁ l₁ ih =>
    intro l₂ hl heq
    cases l₂ with
    | nil => simp at hl
    | cons b₂ l₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [bitsVal] at heq
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          simp only [Bool.toNat_true, Bool.toNat_false] at heq
          rw [bitsVal_eq (2 * acc + 0) l₁, bitsVal_eq (2 * acc + 1) l₂, hl] at heq
          have h1 := bitsVal_zero_lt l₁
          rw [hl] at h1
          nlinarith
        · exfalso
          simp only [Bool.toNat_true, Bool.toNat_false] at heq
          rw [bitsVal_eq (2 * acc + 1) l₁, bitsVal_eq (2 * acc + 0) l₂, hl] at heq
          have h2 := bitsVal_zero_lt l₂
          nlinarith
        · rfl
      subst hb
      exact congrArg (b₁ :: ·) (ih _ l₂ hl heq)

lemma code_injective : Function.Injective code := by
  intro xs₁ xs₂ h
  rw [code_eq_bitsVal, code_eq_bitsVal] at h
  have hbits := bitsVal_inj h
  have := congrArg (bitsToXs true) hbits
  simpa [bitsToXs_xsToBits] using this

/-! ## Section 2: `pStats`, affine `partitionData`, and obstruction lemma -/

def pStats : List Bool → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | true :: u => let p := pStats u; (p.1, p.2.1 + 1, p.2.2 + p.1)
  | false :: u => let p := pStats u; (p.1 + 1, p.2.1, p.2.2 + 1)

lemma pStats_len (u : List Bool) : (pStats u).1 + (pStats u).2.1 = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [pStats] <;> omega

lemma partitionData_append (u v : List Bool) :
    partitionData (u ++ v) =
      ((partitionData v).1 + (pStats u).1,
       (partitionData v).2 + (pStats u).2.1 * (partitionData v).1 + (pStats u).2.2) := by
  induction u with
  | nil => simp [pStats]
  | cons b u ih =>
    cases b
    · simp only [List.cons_append, partitionData, pStats, ih]
      ext <;> ring
    · simp only [List.cons_append, partitionData, pStats, ih]
      ext <;> ring

lemma partitionData_eq_pStats (u : List Bool) :
    partitionData u = (1 + (pStats u).1, 1 + (pStats u).2.1 + (pStats u).2.2) := by
  have h := partitionData_append u []
  simp only [List.append_nil, partitionData, Nat.mul_one] at h
  exact h

lemma partitionData_pos (u : List Bool) : 1 ≤ (partitionData u).2 := by
  rw [partitionData_eq_pStats]
  omega

lemma pStats_append (u₁ u₂ : List Bool) :
    pStats (u₁ ++ u₂) =
      ((pStats u₁).1 + (pStats u₂).1,
       (pStats u₁).2.1 + (pStats u₂).2.1,
       (pStats u₁).2.2 + (pStats u₂).2.2 + (pStats u₁).2.1 * (pStats u₂).1) := by
  induction u₁ with
  | nil => simp [pStats]
  | cons b u₁ ih =>
    cases b <;> simp only [List.cons_append, pStats, ih] <;> ext <;> ring

lemma pStats_replicate_true (k : Nat) : pStats (List.replicate k true) = (0, k, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, pStats, ih]

lemma pStats_replicate_false (k : Nat) : pStats (List.replicate k false) = (k, 0, k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, pStats, ih]

lemma partitionData_le_prod (v : List Bool) :
    (partitionData v).2 ≤ (1 + (pStats v).2.1) * (1 + (pStats v).1) := by
  induction v with
  | nil => simp [partitionData, pStats]
  | cons b v ih =>
    cases b
    · simp only [partitionData, pStats]
      nlinarith
    · simp only [partitionData, pStats]
      have h1 : (partitionData v).1 = 1 + (pStats v).1 := by
        rw [partitionData_eq_pStats]
      nlinarith

lemma partitionData_eq_of_t_zero {v : List Bool} (ht : (pStats v).2.1 = 0) :
    partitionData v = (1 + v.length, 1 + v.length) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · simp only [pStats] at ht
      simp only [partitionData, List.length_cons, ih ht]
      ext <;> omega
    · simp [pStats] at ht

lemma weight_quad_bound (xs : List Bool) :
    4 * (partitionData xs).2 ≤ (xs.length + 2) ^ 2 := by
  have h1 := partitionData_le_prod xs
  have h2 := pStats_len xs
  zify at h1 h2 ⊢
  nlinarith [sq_nonneg (((pStats xs).1 : Int) - ((pStats xs).2.1 : Int))]

lemma obstruction_lemma {u : List Bool} {s m : Nat}
    (hobs :
      let A := (pStats u).2.1 + 1
      let B := s + 1
      let C := (pStats u).2.2
      4 * C + (A + B) ^ 2 < 4 * m ∨
      (B ≤ A ∧ C + A * B < m) ∨
      (B ≤ A ∧ m < C + A * B ∧ (B = 1 ∨ C + (A + 1) * (B - 1) < m))) :
    ∀ v : List Bool, v.length = s → (partitionData (u ++ v)).2 ≠ m := by
  intro v hv
  set A := (pStats u).2.1 + 1
  set B := s + 1
  set C := (pStats u).2.2
  set t := (pStats v).2.1
  set f := (pStats v).1
  have htf : f + t = s := by rw [← hv]; exact pStats_len v
  have hpart : (partitionData (u ++ v)).2 =
      (partitionData v).2 + (pStats u).2.1 * (1 + f) + C := by
    rw [partitionData_append]
    have h1 : (partitionData v).1 = 1 + f := by rw [partitionData_eq_pStats]
    simp [h1, C]
  have hbound : (partitionData (u ++ v)).2 ≤ C + (A + t) * (1 + f) := by
    have hvle : (partitionData v).2 ≤ (1 + t) * (1 + f) := partitionData_le_prod v
    have hAdef : A = (pStats u).2.1 + 1 := rfl
    nlinarith
  rcases hobs with h1 | ⟨hBA, h2⟩ | ⟨hBA, hgt, h3⟩
  · have hq : 4 * ((A + t) * (1 + f)) ≤ (A + B) ^ 2 := by
      have hAB : A + t + (1 + f) = A + B := by omega
      zify at hAB ⊢
      nlinarith [sq_nonneg ((A : Int) + t - (1 + f))]
    omega
  · have hq : (A + t) * (1 + f) ≤ A * B := by
      have h1f : (1 + f : Int) = (B : Int) - (t : Int) := by omega
      have hA : (B : Int) ≤ (A : Int) := by exact_mod_cast hBA
      have ht0 : (0 : Int) ≤ (t : Int) := by omega
      have : ((A : Int) + t) * (1 + f) ≤ (A : Int) * B := by nlinarith
      exact_mod_cast this
    omega
  · by_cases ht0 : t = 0
    · have hv0 := partitionData_eq_of_t_zero ht0
      rw [partitionData_append, hv0, hv]
      dsimp only
      have : 1 + s + (pStats u).2.1 * (1 + s) + (pStats u).2.2 = C + A * B := by
        simp [A, B, C]; ring
      omega
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      rcases h3 with hB1 | h3
      · omega
      · have hq : (A + t) * (1 + f) ≤ (A + 1) * (B - 1) := by
          have hB2 : 1 ≤ B := by omega
          have h1f : (1 + f : Int) = (B : Int) - (t : Int) := by omega
          have hA : (B : Int) ≤ (A : Int) := by exact_mod_cast hBA
          have ht1' : (1 : Int) ≤ (t : Int) := by exact_mod_cast ht1
          have hBm1 : ((B - 1 : Nat) : Int) = (B : Int) - 1 := by omega
          have : ((A : Int) + t) * (1 + f) ≤ ((A : Int) + 1) * ((B : Int) - 1) := by nlinarith
          rw [← hBm1] at this
          exact_mod_cast this
        omega

/-! ## Section 3: The two canonical bit-string shapes `tailP0` and `tailP1` -/

def rep10 : Nat → List Bool
  | 0 => []
  | k + 1 => true :: false :: rep10 k

lemma rep10_length (k : Nat) : (rep10 k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep10, ih]; omega

lemma lastBit_rep10 (k : Nat) : lastBit false (rep10 k) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep10, lastBit, ih]

lemma bitsToXs_rep10 (k : Nat) :
    bitsToXs false (rep10 k) = List.replicate (2 * k) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [rep10, bitsToXs, ih, Nat.mul_succ, List.replicate_succ]

lemma lastBit_replicate_false (k : Nat) :
    lastBit false (List.replicate k false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, lastBit, ih]

lemma bitsToXs_replicate_false (k : Nat) :
    bitsToXs false (List.replicate k false) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsToXs, ih]

lemma bitsToXs_replicate_true_succ (k : Nat) :
    bitsToXs false (List.replicate (k + 1) true) = true :: List.replicate k false := by
  simp only [List.replicate_succ, bitsToXs, Bool.bne_false]
  congr 1
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsToXs, ih]

lemma bitsToXs_replicate_true_false (r : Nat) :
    bitsToXs false (List.replicate (r + 1) true ++ [false]) =
      true :: List.replicate r false ++ [true] := by
  have hlast : lastBit false (List.replicate (r + 1) true) = true := by
    simp only [List.replicate_succ, lastBit]
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, lastBit, ih]
  rw [bitsToXs_append, bitsToXs_replicate_true_succ, hlast]
  rfl

def tailP0 (j z q s : Nat) : List Bool :=
  false :: rep10 j ++ List.replicate z false ++ rep10 q ++ List.replicate s false

def tailP1 (j z q u s : Nat) : List Bool :=
  false :: rep10 j ++ List.replicate z false ++ rep10 q ++ List.replicate u false ++
    List.replicate s true

lemma tailP0_length (j z q s : Nat) :
    (tailP0 j z q s).length = 2 * j + 1 + z + 2 * q + s := by
  simp [tailP0, rep10_length]; omega

lemma tailP1_length (j z q u s : Nat) :
    (tailP1 j z q u s).length = 2 * j + 1 + z + 2 * q + u + s := by
  simp [tailP1, rep10_length]; omega

lemma bitsToXs_tailP0 (j z q s : Nat) :
    bitsToXs true (tailP0 j z q s) =
      List.replicate (2 * j + 1) true ++ List.replicate z false ++
        List.replicate (2 * q) true ++ List.replicate s false := by
  simp only [tailP0, List.cons_append, bitsToXs, Bool.false_bne, bitsToXs_append,
    lastBit_append, lastBit_rep10, lastBit_replicate_false,
    bitsToXs_rep10, bitsToXs_replicate_false]
  rw [List.replicate_succ]
  simp [List.append_assoc]

lemma bitsToXs_tailP1 (j z q u s : Nat) :
    bitsToXs true (tailP1 j z q u (s + 1)) =
      List.replicate (2 * j + 1) true ++ List.replicate z false ++
        List.replicate (2 * q) true ++ List.replicate u false ++
        (true :: List.replicate s false) := by
  simp only [tailP1, List.cons_append, bitsToXs, Bool.false_bne, bitsToXs_append,
    lastBit_append, lastBit_rep10, lastBit_replicate_false,
    bitsToXs_rep10, bitsToXs_replicate_false, bitsToXs_replicate_true_succ]
  rw [List.replicate_succ]
  simp [List.append_assoc]

lemma weight_tailP0 (j z q s : Nat) :
    (partitionData (bitsToXs true (tailP0 j z q s))).2 =
      2 * (j + q + 1) * (s + 1) + 2 * (j + 1) * z := by
  rw [bitsToXs_tailP0, partitionData_eq_pStats]
  simp only [pStats_append, pStats_replicate_true, pStats_replicate_false]
  ring

lemma weight_tailP1 (j z q u s : Nat) :
    (partitionData (bitsToXs true (tailP1 j z q u (s + 1)))).2 =
      (2 * (j + q + 1) + 1) * (s + 1) + 2 * (j + 1) * z + 2 * (j + q + 1) * u := by
  rw [bitsToXs_tailP1, partitionData_eq_pStats]
  have h1 : pStats (true :: List.replicate s false) = (s, 1, 2 * s) := by
    simp [pStats, pStats_replicate_false]; ring
  simp only [pStats_append, pStats_replicate_true, pStats_replicate_false, h1]
  ring

/-! ## Section 4: Splitting `p ++ true :: t` on `tailP0` and `tailP1` -/

lemma list_append_eq_append_true {xs ys p t : List Bool}
    (h : xs ++ ys = p ++ true :: t) :
    (∃ t', xs = p ++ true :: t') ∨ (∃ p', p = xs ++ p' ∧ ys = p' ++ true :: t) := by
  induction xs generalizing p with
  | nil => exact Or.inr ⟨p, rfl, h⟩
  | cons x xs ih =>
    cases p with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨xs, by simp [h.1]⟩
    | cons b p =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨t', ht'⟩ | ⟨p', hp', hy⟩
      · exact Or.inl ⟨t', by simp [h.1, ht']⟩
      · exact Or.inr ⟨p', by simp [h.1, hp'], hy⟩

lemma replicate_false_ne_append_true (k : Nat) (p t : List Bool) :
    List.replicate k false ≠ p ++ true :: t := by
  intro h
  have hmem : true ∈ List.replicate k false := by
    rw [h]; simp
  simp at hmem

lemma rep10_eq_append_true {k : Nat} {p t : List Bool}
    (h : rep10 k = p ++ true :: t) :
    ∃ r < k, p = rep10 r := by
  induction k generalizing p with
  | zero => simp [rep10] at h
  | succ k ih =>
    cases p with
    | nil => exact ⟨0, Nat.zero_lt_succ k, rfl⟩
    | cons b₁ p =>
      cases p with
      | nil =>
        simp [rep10] at h
      | cons b₂ p =>
        simp only [rep10, List.cons_append, List.cons.injEq] at h
        obtain ⟨r, hr, hp⟩ := ih h.2.2
        exact ⟨r + 1, Nat.succ_lt_succ hr, by simp [rep10, h.1, h.2.1, hp]⟩

lemma replicate_true_eq_append_true {k : Nat} {p t : List Bool}
    (h : List.replicate k true = p ++ true :: t) :
    ∃ r < k, p = List.replicate r true := by
  have hlen : p.length + 1 + t.length = k := by
    have := congrArg List.length h
    simp at this
    omega
  refine ⟨p.length, by omega, ?_⟩
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, ?_⟩
  intro x hx
  have hmem : x ∈ List.replicate k true := by
    rw [h]; exact List.mem_append_left _ hx
  exact (List.mem_replicate.mp hmem).2

lemma tailP0_split_true {j z q s : Nat} {p t : List Bool}
    (h : tailP0 j z q s = p ++ true :: t) :
    (∃ r < j, p = false :: rep10 r) ∨
    (∃ r < q, p = false :: rep10 j ++ List.replicate z false ++ rep10 r) := by
  cases p with
  | nil => simp [tailP0] at h
  | cons b p =>
    simp only [tailP0, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, h⟩
    rw [List.append_assoc, List.append_assoc] at h
    rcases list_append_eq_append_true h with ⟨t', ht'⟩ | ⟨p1, rfl, h1⟩
    · obtain ⟨r, hr, rfl⟩ := rep10_eq_append_true ht'
      exact Or.inl ⟨r, hr, rfl⟩
    · rcases list_append_eq_append_true h1 with ⟨t', ht'⟩ | ⟨p2, rfl, h2⟩
      · exact False.elim (replicate_false_ne_append_true z _ _ ht')
      · rcases list_append_eq_append_true h2 with ⟨t', ht'⟩ | ⟨p3, rfl, h3⟩
        · obtain ⟨r, hr, rfl⟩ := rep10_eq_append_true ht'
          exact Or.inr ⟨r, hr, by simp [List.append_assoc]⟩
        · exact False.elim (replicate_false_ne_append_true s _ _ h3)

lemma tailP1_split_true {j z q u s : Nat} {p t : List Bool}
    (h : tailP1 j z q u s = p ++ true :: t) :
    (∃ r < j, p = false :: rep10 r) ∨
    (∃ r < q, p = false :: rep10 j ++ List.replicate z false ++ rep10 r) ∨
    (∃ r < s, p = false :: rep10 j ++ List.replicate z false ++ rep10 q ++
      List.replicate u false ++ List.replicate r true) := by
  cases p with
  | nil => simp [tailP1] at h
  | cons b p =>
    simp only [tailP1, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, h⟩
    rw [List.append_assoc, List.append_assoc, List.append_assoc] at h
    rcases list_append_eq_append_true h with ⟨t', ht'⟩ | ⟨p1, rfl, h1⟩
    · obtain ⟨r, hr, rfl⟩ := rep10_eq_append_true ht'
      exact Or.inl ⟨r, hr, rfl⟩
    · rcases list_append_eq_append_true h1 with ⟨t', ht'⟩ | ⟨p2, rfl, h2⟩
      · exact False.elim (replicate_false_ne_append_true z _ _ ht')
      · rcases list_append_eq_append_true h2 with ⟨t', ht'⟩ | ⟨p3, rfl, h3⟩
        · obtain ⟨r, hr, rfl⟩ := rep10_eq_append_true ht'
          exact Or.inr (Or.inl ⟨r, hr, by simp [List.append_assoc]⟩)
        · rcases list_append_eq_append_true h3 with ⟨t', ht'⟩ | ⟨p4, rfl, h4⟩
          · exact False.elim (replicate_false_ne_append_true u _ _ ht')
          · obtain ⟨r, hr, rfl⟩ := replicate_true_eq_append_true h4
            exact Or.inr (Or.inr ⟨r, hr, by simp [List.append_assoc]⟩)

/-! ## Section 5: Unified optimality theorems for `tailP0` and `tailP1` -/

lemma pStats_prefixA (r : Nat) :
    pStats (bitsToXs true ((false :: rep10 r) ++ [false])) =
      (1, 2 * r + 1, 2 * (r + 1)) := by
  simp only [List.cons_append, bitsToXs, Bool.false_bne, bne_self_eq_false, bitsToXs_append,
    lastBit_rep10, bitsToXs_rep10]
  have h2 : true :: (List.replicate (2 * r) true ++ [false]) =
      List.replicate (2 * r + 1) true ++ [false] := by
    rw [List.replicate_succ]; rfl
  rw [h2, pStats_append, pStats_replicate_true]
  have h3 : pStats [false] = (1, 0, 1) := rfl
  rw [h3]
  ext <;> ring

lemma pStats_prefixB (j z r : Nat) :
    pStats (bitsToXs true ((false :: rep10 j ++ List.replicate z false ++ rep10 r) ++ [false])) =
      (z + 1, 2 * (j + r) + 1, 2 * (j + 1) * z + 2 * (j + r + 1)) := by
  simp only [List.cons_append, bitsToXs, Bool.false_bne, bne_self_eq_false, bitsToXs_append,
    lastBit_append, lastBit_rep10, lastBit_replicate_false,
    bitsToXs_rep10, bitsToXs_replicate_false]
  have h2 : true :: (List.replicate (2 * j) true ++ List.replicate z false ++
      List.replicate (2 * r) true ++ [false]) =
      List.replicate (2 * j + 1) true ++ List.replicate z false ++
      List.replicate (2 * r) true ++ [false] := by
    rw [List.replicate_succ]; simp [List.append_assoc]
  rw [h2]
  have h3 : pStats [false] = (1, 0, 1) := rfl
  simp only [pStats_append, pStats_replicate_true, pStats_replicate_false, h3]
  ext <;> ring

lemma pStats_prefixC_zero (j z q u : Nat) :
    pStats (bitsToXs true ((false :: rep10 j ++ List.replicate z false ++ rep10 q ++
      List.replicate u false) ++ [false])) =
      (z + u + 1, 2 * (j + q) + 1, 2 * (j + 1) * z + 2 * (j + q + 1) * (u + 1)) := by
  simp only [List.cons_append, bitsToXs, Bool.false_bne, bne_self_eq_false, bitsToXs_append,
    lastBit_append, lastBit_rep10, lastBit_replicate_false,
    bitsToXs_rep10, bitsToXs_replicate_false]
  have h2 : true :: (List.replicate (2 * j) true ++ List.replicate z false ++
      List.replicate (2 * q) true ++ List.replicate u false ++ [false]) =
      List.replicate (2 * j + 1) true ++ List.replicate z false ++
      List.replicate (2 * q) true ++ List.replicate u false ++ [false] := by
    rw [List.replicate_succ]; simp [List.append_assoc]
  rw [h2]
  have h3 : pStats [false] = (1, 0, 1) := rfl
  simp only [pStats_append, pStats_replicate_true, pStats_replicate_false, h3]
  ext <;> ring

lemma lastBit_replicate_true_succ (r : Nat) :
    lastBit false (List.replicate (r + 1) true) = true := by
  simp only [List.replicate_succ, lastBit]
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, lastBit, ih]

lemma pStats_prefixC_succ (j z q u r : Nat) :
    pStats (bitsToXs true ((false :: rep10 j ++ List.replicate z false ++ rep10 q ++
      List.replicate u false ++ List.replicate (r + 1) true) ++ [false])) =
      (z + u + r, 2 * (j + q) + 3,
       2 * (j + 1) * z + 2 * (j + q + 1) * u + (2 * (j + q + 1) + 1) * r) := by
  simp only [List.cons_append, bitsToXs, Bool.false_bne, bitsToXs_append,
    lastBit_append, lastBit_rep10, lastBit_replicate_false, lastBit_replicate_true_succ,
    bitsToXs_rep10, bitsToXs_replicate_false, bitsToXs_replicate_true_succ]
  have h2 : true :: (List.replicate (2 * j) true ++ List.replicate z false ++
      List.replicate (2 * q) true ++ List.replicate u false ++
      (true :: List.replicate r false) ++ [true]) =
      List.replicate (2 * j + 1) true ++ List.replicate z false ++
      List.replicate (2 * q) true ++ List.replicate u false ++
      (true :: List.replicate r false) ++ [true] := by
    rw [List.replicate_succ]; simp [List.append_assoc]
  rw [h2]
  have ht1 : pStats [true] = (0, 1, 0) := rfl
  have htr : pStats (true :: List.replicate r false) = (r, 1, 2 * r) := by
    simp [pStats, pStats_replicate_false]; ring
  simp only [pStats_append, pStats_replicate_true, pStats_replicate_false, htr, ht1]
  ext <;> ring

lemma minimumCode_eq_of_cand {bs : List Bool} {m : Nat}
    (hw : (partitionData (bitsToXs true bs)).2 = m)
    (hshort : (bs.length + 1) ^ 2 < 4 * m)
    (hsame : ∀ p t₁ t₂ : List Bool,
      bs = p ++ true :: t₂ → t₁.length = t₂.length →
      (partitionData (bitsToXs true (p ++ false :: t₁))).2 ≠ m) :
    minimumCode m = bitsVal 1 bs := by
  unfold minimumCode
  apply le_antisymm
  · exact Nat.sInf_le ⟨bitsToXs true bs, hw, code_bitsToXs bs⟩
  · refine le_csInf ⟨bitsVal 1 bs, bitsToXs true bs, hw, code_bitsToXs bs⟩ ?_
    rintro v ⟨xs, hxw, rfl⟩
    by_contra hlt
    push Not at hlt
    rw [code_eq_bitsVal] at hlt
    set bs' := xsToBits true xs
    have hxs : xs = bitsToXs true bs' := (bitsToXs_xsToBits true xs).symm
    have hlen_le : bs'.length ≤ bs.length := by
      by_contra hgt
      push Not at hgt
      exact absurd hlt (Nat.not_lt.mpr (Nat.le_of_lt (bitsVal_lt_of_length_lt hgt)))
    rcases Nat.lt_or_eq_of_le hlen_le with hlen_lt | hlen_eq
    · have hq := weight_quad_bound xs
      have hxl : xs.length = bs'.length := by rw [hxs, bitsToXs_length]
      rw [hxw, hxl] at hq
      have : xs.length + 2 ≤ bs.length + 1 := by omega
      nlinarith
    · obtain ⟨p, t₁, t₂, hbs', hbs, htlen⟩ := bitsVal_lt_decomp hlen_eq hlt
      rw [hxs, hbs'] at hxw
      exact hsame p t₁ t₂ hbs htlen hxw

lemma tailP0_optimal {j z q s : Nat}
    (hshort : (2 * j + 2 + z + 2 * q + s) ^ 2 <
      4 * (2 * (j + q + 1) * (s + 1) + 2 * (j + 1) * z))
    (hA : j ≠ 0 → 8 * j + (2 * j + 2 + z + 2 * q + s) ^ 2 <
      4 * (2 * (j + q + 1) * (s + 1) + 2 * (j + 1) * z))
    (hB : q ≠ 0 → 8 * (j + 1) * z + 8 * (j + q) + (2 * j + 2 + 2 * q + s) ^ 2 <
      4 * (2 * (j + q + 1) * (s + 1) + 2 * (j + 1) * z)) :
    minimumCode (2 * (j + q + 1) * (s + 1) + 2 * (j + 1) * z) =
      bitsVal 1 (tailP0 j z q s) := by
  apply minimumCode_eq_of_cand (weight_tailP0 j z q s)
  · rw [tailP0_length]; convert hshort using 2; omega
  · intro p t₁ t₂ hbs htlen
    have ht2len : p.length + 1 + t₂.length = 2 * j + 1 + z + 2 * q + s := by
      have := congrArg List.length hbs
      rw [tailP0_length] at this
      simp at this
      omega
    have hsplit_xs : bitsToXs true (p ++ false :: t₁) =
        bitsToXs true (p ++ [false]) ++ bitsToXs (lastBit true (p ++ [false])) t₁ := by
      have : p ++ false :: t₁ = (p ++ [false]) ++ t₁ := by simp [List.append_assoc]
      rw [this, bitsToXs_append]
    rw [hsplit_xs]
    apply obstruction_lemma (s := t₁.length)
    · rcases tailP0_split_true hbs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · left
        rw [pStats_prefixA]; dsimp only
        simp only [List.length_cons, rep10_length] at ht2len
        have hAB : (2 * r + 1 + 1) + (t₁.length + 1) = 2 * j + 2 + z + 2 * q + s := by omega
        rw [hAB]
        have hj : j ≠ 0 := by omega
        have := hA hj
        omega
      · left
        rw [pStats_prefixB]; dsimp only
        simp only [List.length_cons, List.length_append, rep10_length, List.length_replicate] at ht2len
        have hAB : (2 * (j + r) + 1 + 1) + (t₁.length + 1) = 2 * j + 2 + 2 * q + s := by omega
        rw [hAB]
        have hq : q ≠ 0 := by omega
        have := hB hq
        nlinarith
    · rw [bitsToXs_length]

lemma tailP1_optimal {j z q u s : Nat}
    (hshort : (2 * j + 2 + z + 2 * q + u + (s + 1)) ^ 2 <
      4 * ((2 * (j + q + 1) + 1) * (s + 1) + 2 * (j + 1) * z + 2 * (j + q + 1) * u))
    (hA : j ≠ 0 → 8 * j + (2 * j + 2 + z + 2 * q + u + (s + 1)) ^ 2 <
      4 * ((2 * (j + q + 1) + 1) * (s + 1) + 2 * (j + 1) * z + 2 * (j + q + 1) * u))
    (hB : q ≠ 0 → 8 * (j + 1) * z + 8 * (j + q) + (2 * j + 2 + 2 * q + u + (s + 1)) ^ 2 <
      4 * ((2 * (j + q + 1) + 1) * (s + 1) + 2 * (j + 1) * z + 2 * (j + q + 1) * u))
    (hC : s + 1 = 2 * (j + q + 1) - 1 ∨
      (s + 1 = 2 * (j + q + 1) + 1 ∧
        8 * (j + 1) * z + 8 * (j + q + 1) * (u + 1) + (4 * (j + q + 1) + 1) ^ 2 <
        4 * ((2 * (j + q + 1) + 1) * (s + 1) + 2 * (j + 1) * z + 2 * (j + q + 1) * u))) :
    minimumCode ((2 * (j + q + 1) + 1) * (s + 1) + 2 * (j + 1) * z + 2 * (j + q + 1) * u) =
      bitsVal 1 (tailP1 j z q u (s + 1)) := by
  apply minimumCode_eq_of_cand (weight_tailP1 j z q u s)
  · rw [tailP1_length]; convert hshort using 2; omega
  · intro p t₁ t₂ hbs htlen
    have ht2len : p.length + 1 + t₂.length = 2 * j + 1 + z + 2 * q + u + (s + 1) := by
      have := congrArg List.length hbs
      rw [tailP1_length] at this
      simp at this
      omega
    have hsplit_xs : bitsToXs true (p ++ false :: t₁) =
        bitsToXs true (p ++ [false]) ++ bitsToXs (lastBit true (p ++ [false])) t₁ := by
      have : p ++ false :: t₁ = (p ++ [false]) ++ t₁ := by simp [List.append_assoc]
      rw [this, bitsToXs_append]
    rw [hsplit_xs]
    apply obstruction_lemma (s := t₁.length)
    · rcases tailP1_split_true hbs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · left
        rw [pStats_prefixA]; dsimp only
        simp only [List.length_cons, rep10_length] at ht2len
        have hAB : (2 * r + 1 + 1) + (t₁.length + 1) = 2 * j + 2 + z + 2 * q + u + (s + 1) := by
          omega
        rw [hAB]
        have hj : j ≠ 0 := by omega
        have := hA hj
        omega
      · left
        rw [pStats_prefixB]; dsimp only
        simp only [List.length_cons, List.length_append, rep10_length, List.length_replicate] at ht2len
        have hAB : (2 * (j + r) + 1 + 1) + (t₁.length + 1) = 2 * j + 2 + 2 * q + u + (s + 1) := by
          omega
        rw [hAB]
        have hq : q ≠ 0 := by omega
        have := hB hq
        nlinarith
      · simp only [List.length_cons, List.length_append, rep10_length, List.length_replicate] at ht2len
        have ht1 : t₁.length + 1 = s + 1 - r := by omega
        cases r with
        | zero =>
          simp only [List.replicate_zero, List.append_nil]
          rw [pStats_prefixC_zero]; dsimp only
          rcases hC with hC1 | ⟨hC2, hC2lt⟩
          · right; right
            have hB : t₁.length + 1 = 2 * (j + q + 1) - 1 := by omega
            have h2K : 1 ≤ 2 * (j + q + 1) := by omega
            refine ⟨by omega, ?_, ?_⟩
            · rw [hB, hC1]; zify [h2K]; nlinarith
            · by_cases hB1 : t₁.length + 1 = 1
              · exact Or.inl hB1
              · right
                have hBm1 : t₁.length + 1 - 1 = 2 * (j + q + 1) - 2 := by omega
                have h2K2 : 2 ≤ 2 * (j + q + 1) := by omega
                rw [hBm1, hC1]
                zify [h2K, h2K2]; nlinarith
          · left
            have hAB : (2 * (j + q) + 1 + 1) + (t₁.length + 1) = 4 * (j + q + 1) + 1 := by omega
            rw [hAB]
            nlinarith
        | succ r =>
          right; left
          rw [pStats_prefixC_succ]; dsimp only
          have hs_le : s + 1 ≤ 2 * (j + q + 1) + 1 := by omega
          have hB : t₁.length + 1 = s - r := by omega
          refine ⟨by omega, ?_⟩
          rw [hB]
          have hsr : r ≤ s := by omega
          have hdiff : ((s - r : Nat) : Int) = (s : Int) - (r : Int) := by omega
          have : ((2 * (j + 1) * z + 2 * (j + q + 1) * u + (2 * (j + q + 1) + 1) * r : Nat) : Int) +
              ((2 * (j + q) + 3 + 1 : Nat) : Int) * ((s - r : Nat) : Int) <
              (((2 * (j + q + 1) + 1) * (s + 1) + 2 * (j + 1) * z + 2 * (j + q + 1) * u : Nat) : Int) := by
            rw [hdiff]
            push_cast
            nlinarith
          exact_mod_cast this
    · rw [bitsToXs_length]

/-! ## Section 6: Exact closed-form formulas for all 12 families -/

lemma minimumCode_zero : minimumCode 0 = 0 := by
  unfold minimumCode
  have hempty : {v | ∃ xs : List Bool, (partitionData xs).2 = 0 ∧ code xs = v} = ∅ := by
    ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨xs, h0, _⟩
    have := partitionData_pos xs
    omega
  rw [hempty, Nat.sInf_empty]

lemma minimumCode_one : minimumCode 1 = bitsVal 1 [] := by
  apply minimumCode_eq_of_cand (bs := []) (m := 1)
  · rfl
  · decide
  · intro p t₁ t₂ h; simp at h

-- Family 1 (n = 4a, a ≥ 1, 1 ≤ j ≤ a): m = 4a² + 2j - 1
lemma minCode_4a_odd (a j : Nat) (hj : j < a) :
    minimumCode (4 * a ^ 2 + 2 * j + 1) =
      bitsVal 1 (tailP1 j 1 (a - 1 - j) 0 (2 * a - 1)) := by
  have ha : 1 ≤ a := by omega
  have h2a : 1 ≤ 2 * a := by omega
  have h4a : 1 ≤ 4 * a := by omega
  have heq_m : 4 * a ^ 2 + 2 * j + 1 =
      (2 * (j + (a - 1 - j) + 1) + 1) * ((2 * a - 2) + 1) +
        2 * (j + 1) * 1 + 2 * (j + (a - 1 - j) + 1) * 0 := by
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS : (2 * a - 2) + 1 = 2 * a - 1 := by omega
    rw [hK, hS]
    zify [ha, h2a]
    ring
  have hS : 2 * a - 1 = (2 * a - 2) + 1 := by omega
  rw [heq_m, hS]
  apply tailP1_optimal
  · have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS' : 2 * a - 2 + 1 = 2 * a - 1 := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + 0 + (2 * a - 2 + 1) = 4 * a := by omega
    rw [h1, hK, hS']
    zify [ha, h2a]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS' : 2 * a - 2 + 1 = 2 * a - 1 := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + 0 + (2 * a - 2 + 1) = 4 * a := by omega
    rw [h1, hK, hS']
    zify [ha, h2a]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS' : 2 * a - 2 + 1 = 2 * a - 1 := by omega
    have h1 : 2 * j + 2 + 2 * (a - 1 - j) + 0 + (2 * a - 2 + 1) = 4 * a - 1 := by omega
    have h2 : j + (a - 1 - j) = a - 1 := by omega
    rw [h1, hK, h2, hS']
    zify [ha, h2a, h4a]; nlinarith
  · left; omega

-- Family 2 (n = 4a, a ≥ 1, 1 ≤ j ≤ a): m = 4a² + 2j
lemma minCode_4a_even (a j : Nat) (hj : j < a) :
    minimumCode (4 * a ^ 2 + 2 * j + 2) =
      bitsVal 1 (tailP0 j 1 (a - 1 - j) (2 * a - 1)) := by
  have ha : 1 ≤ a := by omega
  have h4a : 1 ≤ 4 * a := by omega
  have heq_m : 4 * a ^ 2 + 2 * j + 2 =
      2 * (j + (a - 1 - j) + 1) * ((2 * a - 1) + 1) + 2 * (j + 1) * 1 := by
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS : (2 * a - 1) + 1 = 2 * a := by omega
    rw [hK, hS]; ring
  rw [heq_m]
  apply tailP0_optimal
  · have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS : (2 * a - 1) + 1 = 2 * a := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + (2 * a - 1) = 4 * a := by omega
    rw [h1, hK, hS]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS : (2 * a - 1) + 1 = 2 * a := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + (2 * a - 1) = 4 * a := by omega
    rw [h1, hK, hS]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS : (2 * a - 1) + 1 = 2 * a := by omega
    have h1 : 2 * j + 2 + 2 * (a - 1 - j) + (2 * a - 1) = 4 * a - 1 := by omega
    have h2 : j + (a - 1 - j) = a - 1 := by omega
    rw [h1, hK, h2, hS]
    zify [ha, h4a]; nlinarith

-- Family 3 (n = 4a+1, a ≥ 1, 1 ≤ j ≤ a): m = 4a² + 2a + 2j - 1
lemma minCode_4a1_odd (a j : Nat) (hj : j < a) :
    minimumCode (4 * a ^ 2 + 2 * a + 2 * j + 1) =
      bitsVal 1 (tailP1 j 1 (a - 1 - j) 1 (2 * a - 1)) := by
  have ha : 1 ≤ a := by omega
  have h2a : 1 ≤ 2 * a := by omega
  have heq_m : 4 * a ^ 2 + 2 * a + 2 * j + 1 =
      (2 * (j + (a - 1 - j) + 1) + 1) * ((2 * a - 2) + 1) +
        2 * (j + 1) * 1 + 2 * (j + (a - 1 - j) + 1) * 1 := by
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS : (2 * a - 2) + 1 = 2 * a - 1 := by omega
    rw [hK, hS]; zify [ha, h2a]; ring
  have hS : 2 * a - 1 = (2 * a - 2) + 1 := by omega
  rw [heq_m, hS]
  apply tailP1_optimal
  · have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS' : 2 * a - 2 + 1 = 2 * a - 1 := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + 1 + (2 * a - 2 + 1) = 4 * a + 1 := by omega
    rw [h1, hK, hS']; zify [ha, h2a]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS' : 2 * a - 2 + 1 = 2 * a - 1 := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + 1 + (2 * a - 2 + 1) = 4 * a + 1 := by omega
    rw [h1, hK, hS']; zify [ha, h2a]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have hS' : 2 * a - 2 + 1 = 2 * a - 1 := by omega
    have h1 : 2 * j + 2 + 2 * (a - 1 - j) + 1 + (2 * a - 2 + 1) = 4 * a := by omega
    have h2 : j + (a - 1 - j) = a - 1 := by omega
    rw [h1, hK, h2, hS']; zify [ha, h2a]; nlinarith
  · left; omega

-- Family 4 (n = 4a+1, a ≥ 1, 1 ≤ j ≤ a): m = 4a² + 2a + 2j
lemma minCode_4a1_even (a j : Nat) (hj : j < a) :
    minimumCode (4 * a ^ 2 + 2 * a + 2 * j + 2) =
      bitsVal 1 (tailP0 j 1 (a - 1 - j) (2 * a)) := by
  have ha : 1 ≤ a := by omega
  have heq_m : 4 * a ^ 2 + 2 * a + 2 * j + 2 =
      2 * (j + (a - 1 - j) + 1) * (2 * a + 1) + 2 * (j + 1) * 1 := by
    have hK : j + (a - 1 - j) + 1 = a := by omega
    rw [hK]; ring
  rw [heq_m]
  apply tailP0_optimal
  · have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + 2 * a = 4 * a + 1 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + 2 * a = 4 * a + 1 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 2 * (a - 1 - j) + 2 * a = 4 * a := by omega
    have h2 : j + (a - 1 - j) = a - 1 := by omega
    rw [h1, hK, h2]; zify [ha]; nlinarith

-- Family 5 (n = 4a+1, a ≥ 1): m = (2a+1)²
lemma minCode_4a1_top (a : Nat) (ha : 1 ≤ a) :
    minimumCode ((2 * a + 1) ^ 2) =
      bitsVal 1 (tailP1 (a - 1) 0 0 0 (2 * a + 1)) := by
  have heq_m : (2 * a + 1) ^ 2 =
      (2 * ((a - 1) + 0 + 1) + 1) * (2 * a + 1) +
        2 * ((a - 1) + 1) * 0 + 2 * ((a - 1) + 0 + 1) * 0 := by
    have hK : a - 1 + 0 + 1 = a := by omega
    rw [hK]; ring
  rw [heq_m]
  apply tailP1_optimal (j := a - 1) (z := 0) (q := 0) (u := 0) (s := 2 * a)
  · have hK : a - 1 + 0 + 1 = a := by omega
    have h1 : 2 * (a - 1) + 2 + 0 + 2 * 0 + 0 + (2 * a + 1) = 4 * a + 1 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : a - 1 + 0 + 1 = a := by omega
    have h1 : 2 * (a - 1) + 2 + 0 + 2 * 0 + 0 + (2 * a + 1) = 4 * a + 1 := by omega
    rw [h1, hK]; zify [ha]; nlinarith
  · intro h; omega
  · right
    have hK : a - 1 + 0 + 1 = a := by omega
    rw [hK]; refine ⟨rfl, ?_⟩; nlinarith

-- Family 6 (n = 4a+2, a ≥ 1, 1 ≤ j ≤ a): m = 4a² + 4a + 2j
lemma minCode_4a2_even (a j : Nat) (hj : j < a) :
    minimumCode (4 * a ^ 2 + 4 * a + 2 * j + 2) =
      bitsVal 1 (tailP0 j 1 (a - 1 - j) (2 * a + 1)) := by
  have ha : 1 ≤ a := by omega
  have heq_m : 4 * a ^ 2 + 4 * a + 2 * j + 2 =
      2 * (j + (a - 1 - j) + 1) * ((2 * a + 1) + 1) + 2 * (j + 1) * 1 := by
    have hK : j + (a - 1 - j) + 1 = a := by omega
    rw [hK]; ring
  rw [heq_m]
  apply tailP0_optimal
  · have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + (2 * a + 1) = 4 * a + 2 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + (2 * a + 1) = 4 * a + 2 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 2 * (a - 1 - j) + (2 * a + 1) = 4 * a + 1 := by omega
    have h2 : j + (a - 1 - j) = a - 1 := by omega
    rw [h1, hK, h2]; zify [ha]; nlinarith

-- Family 7 (n = 4a+2, a ≥ 1, 1 ≤ j ≤ a): m = 4a² + 4a + 2j + 1
lemma minCode_4a2_odd (a j : Nat) (hj : j < a) :
    minimumCode (4 * a ^ 2 + 4 * a + 2 * j + 3) =
      bitsVal 1 (tailP1 j 1 (a - 1 - j) 0 (2 * a + 1)) := by
  have ha : 1 ≤ a := by omega
  have heq_m : 4 * a ^ 2 + 4 * a + 2 * j + 3 =
      (2 * (j + (a - 1 - j) + 1) + 1) * (2 * a + 1) +
        2 * (j + 1) * 1 + 2 * (j + (a - 1 - j) + 1) * 0 := by
    have hK : j + (a - 1 - j) + 1 = a := by omega
    rw [hK]; ring
  rw [heq_m]
  apply tailP1_optimal
  · have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + 0 + (2 * a + 1) = 4 * a + 2 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + 0 + (2 * a + 1) = 4 * a + 2 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 2 * (a - 1 - j) + 0 + (2 * a + 1) = 4 * a + 1 := by omega
    have h2 : j + (a - 1 - j) = a - 1 := by omega
    rw [h1, hK, h2]; zify [ha]; nlinarith
  · right
    have hK : j + (a - 1 - j) + 1 = a := by omega
    rw [hK]; refine ⟨rfl, ?_⟩; nlinarith

-- Family 8 (n = 4a+2, a ≥ 0): m = (2a+1)(2a+2) = 4a² + 6a + 2
lemma minCode_4a2_top (a : Nat) :
    minimumCode (4 * a ^ 2 + 6 * a + 2) =
      bitsVal 1 (tailP0 a 0 0 (2 * a)) := by
  have heq_m : 4 * a ^ 2 + 6 * a + 2 =
      2 * (a + 0 + 1) * (2 * a + 1) + 2 * (a + 1) * 0 := by ring
  rw [heq_m]
  apply tailP0_optimal (j := a) (z := 0) (q := 0) (s := 2 * a)
  · nlinarith
  · intro _; nlinarith
  · intro h; omega

-- Family 9 (n = 4a+3, a ≥ 1, 1 ≤ j ≤ a): m = 4a² + 6a + 2j + 1
lemma minCode_4a3_odd (a j : Nat) (hj : j < a) :
    minimumCode (4 * a ^ 2 + 6 * a + 2 * j + 3) =
      bitsVal 1 (tailP1 j 1 (a - 1 - j) 1 (2 * a + 1)) := by
  have ha : 1 ≤ a := by omega
  have heq_m : 4 * a ^ 2 + 6 * a + 2 * j + 3 =
      (2 * (j + (a - 1 - j) + 1) + 1) * (2 * a + 1) +
        2 * (j + 1) * 1 + 2 * (j + (a - 1 - j) + 1) * 1 := by
    have hK : j + (a - 1 - j) + 1 = a := by omega
    rw [hK]; ring
  rw [heq_m]
  apply tailP1_optimal
  · have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + 1 + (2 * a + 1) = 4 * a + 3 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - 1 - j) + 1 + (2 * a + 1) = 4 * a + 3 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : j + (a - 1 - j) + 1 = a := by omega
    have h1 : 2 * j + 2 + 2 * (a - 1 - j) + 1 + (2 * a + 1) = 4 * a + 2 := by omega
    have h2 : j + (a - 1 - j) = a - 1 := by omega
    rw [h1, hK, h2]; zify [ha]; nlinarith
  · right
    have hK : j + (a - 1 - j) + 1 = a := by omega
    rw [hK]; refine ⟨rfl, ?_⟩; nlinarith

-- Family 10 (n = 4a+3, a ≥ 1, 1 ≤ j ≤ a): m = 4a² + 6a + 2j + 2
lemma minCode_4a3_even (a j : Nat) (hj : j < a) :
    minimumCode (4 * a ^ 2 + 6 * a + 2 * j + 4) =
      bitsVal 1 (tailP0 j 1 (a - j) (2 * a)) := by
  have ha : 1 ≤ a := by omega
  have heq_m : 4 * a ^ 2 + 6 * a + 2 * j + 4 =
      2 * (j + (a - j) + 1) * (2 * a + 1) + 2 * (j + 1) * 1 := by
    have hK : j + (a - j) + 1 = a + 1 := by omega
    rw [hK]; ring
  rw [heq_m]
  apply tailP0_optimal
  · have hK : j + (a - j) + 1 = a + 1 := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - j) + 2 * a = 4 * a + 3 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : j + (a - j) + 1 = a + 1 := by omega
    have h1 : 2 * j + 2 + 1 + 2 * (a - j) + 2 * a = 4 * a + 3 := by omega
    rw [h1, hK]; nlinarith
  · intro _
    have hK : j + (a - j) + 1 = a + 1 := by omega
    have h1 : 2 * j + 2 + 2 * (a - j) + 2 * a = 4 * a + 2 := by omega
    have h2 : j + (a - j) = a := by omega
    rw [h1, hK, h2]; nlinarith

-- Family 11 (n = 4a+3, a ≥ 0): m = (2a+2)² - 1 = 4a² + 8a + 3
lemma minCode_4a3_top_odd (a : Nat) :
    minimumCode (4 * a ^ 2 + 8 * a + 3) =
      bitsVal 1 (tailP1 a 0 0 0 (2 * a + 1)) := by
  have heq_m : 4 * a ^ 2 + 8 * a + 3 =
      (2 * (a + 0 + 1) + 1) * (2 * a + 1) + 2 * (a + 1) * 0 + 2 * (a + 0 + 1) * 0 := by ring
  rw [heq_m]
  apply tailP1_optimal (j := a) (z := 0) (q := 0) (u := 0) (s := 2 * a)
  · nlinarith
  · intro _; nlinarith
  · intro h; omega
  · left; omega

-- Family 12 (n = 4a+3, a ≥ 0): m = (2a+2)² = 4a² + 8a + 4
lemma minCode_4a3_top_even (a : Nat) :
    minimumCode (4 * a ^ 2 + 8 * a + 4) =
      bitsVal 1 (tailP0 a 0 0 (2 * a + 1)) := by
  have heq_m : 4 * a ^ 2 + 8 * a + 4 =
      2 * (a + 0 + 1) * ((2 * a + 1) + 1) + 2 * (a + 1) * 0 := by ring
  rw [heq_m]
  apply tailP0_optimal (j := a) (z := 0) (q := 0) (s := 2 * a + 1)
  · nlinarith
  · intro _; nlinarith
  · intro h; omega

/-! ## Section 7: `Nat.sqrt` characterization, `exchange` properties, and `StrictMono` -/

lemma sqrt_two_mul_even_iff (k : Nat) :
    (Nat.sqrt (2 * k)) % 2 = 0 ↔ ∃ a : Nat, 2 * a ^ 2 ≤ k ∧ k ≤ 2 * a ^ 2 + 2 * a := by
  constructor
  · intro h
    refine ⟨Nat.sqrt (2 * k) / 2, ?_, ?_⟩
    · have hsq : (Nat.sqrt (2 * k)) ^ 2 ≤ 2 * k := by
        rw [sq]; exact Nat.sqrt_le (2 * k)
      have heq : Nat.sqrt (2 * k) = 2 * (Nat.sqrt (2 * k) / 2) := by omega
      rw [heq] at hsq
      nlinarith
    · have hlt : 2 * k < (Nat.sqrt (2 * k) + 1) ^ 2 := by
        rw [sq]; exact Nat.lt_succ_sqrt (2 * k)
      have heq : Nat.sqrt (2 * k) = 2 * (Nat.sqrt (2 * k) / 2) := by omega
      rw [heq] at hlt
      nlinarith
  · rintro ⟨a, h1, h2⟩
    have hge : 2 * a ≤ Nat.sqrt (2 * k) := Nat.le_sqrt.mpr (by nlinarith)
    have hlt : Nat.sqrt (2 * k) < 2 * a + 1 := Nat.sqrt_lt.mpr (by nlinarith)
    omega

lemma exchange_involutive : Function.Involutive exchange := by
  intro m
  by_cases hm0 : m = 0
  · subst hm0; rfl
  · by_cases hsq : (Nat.sqrt (m + m % 2)) % 2 = 0
    · by_cases hm1 : m % 2 = 1
      · have h1 : exchange m = m + 1 := by
          unfold exchange; rw [if_neg hm0, if_pos hsq, if_pos hm1]
        rw [h1]
        have hne : m + 1 ≠ 0 := by omega
        have hsame : m + 1 + (m + 1) % 2 = m + m % 2 := by omega
        have hmod : (m + 1) % 2 ≠ 1 := by omega
        unfold exchange
        rw [if_neg hne, hsame, if_pos hsq, if_neg hmod]
        omega
      · have h1 : exchange m = m - 1 := by
          unfold exchange; rw [if_neg hm0, if_pos hsq, if_neg hm1]
        rw [h1]
        have hne : m - 1 ≠ 0 := by omega
        have hsame : m - 1 + (m - 1) % 2 = m + m % 2 := by omega
        have hmod : (m - 1) % 2 = 1 := by omega
        unfold exchange
        rw [if_neg hne, hsame, if_pos hsq, if_pos hmod]
        omega
    · have h1 : exchange m = m := by
        unfold exchange; rw [if_neg hm0, if_neg hsq]
      rw [h1, h1]

lemma exchange_of_sqrt_even {m : Nat} (hm : 1 ≤ m) (he : (Nat.sqrt (m + m % 2)) % 2 = 0) :
    exchange m = if m % 2 = 1 then m + 1 else m - 1 := by
  unfold exchange
  have hm0 : m ≠ 0 := by omega
  rw [if_neg hm0, if_pos he]

lemma exchange_of_sqrt_odd {m : Nat} (hm : 1 ≤ m) (ho : (Nat.sqrt (m + m % 2)) % 2 ≠ 0) :
    exchange m = m := by
  unfold exchange
  have hm0 : m ≠ 0 := by omega
  rw [if_neg hm0, if_neg ho]

lemma sqrt_eq_of_bounds {n s : Nat} (h1 : s * s ≤ n) (h2 : n < (s + 1) * (s + 1)) :
    Nat.sqrt n = s := by
  have ha := Nat.le_sqrt.mpr h1
  have hb := Nat.sqrt_lt.mpr h2
  omega

lemma exchange_swap_interval {a m : Nat} (h1 : 4 * a ^ 2 + 1 ≤ m) (h2 : m ≤ 4 * a ^ 2 + 4 * a) :
    exchange m = if m % 2 = 1 then m + 1 else m - 1 := by
  apply exchange_of_sqrt_even (by omega)
  have hge : m ≤ m + m % 2 := Nat.le_add_right m (m % 2)
  have hle : m + m % 2 ≤ 4 * a ^ 2 + 4 * a := by omega
  have hsq : Nat.sqrt (m + m % 2) = 2 * a :=
    sqrt_eq_of_bounds (by nlinarith) (by nlinarith)
  rw [hsq]; omega

lemma exchange_id_interval {a m : Nat} (h1 : 4 * a ^ 2 + 4 * a + 1 ≤ m)
    (h2 : m ≤ 4 * a ^ 2 + 8 * a + 2) :
    exchange m = m := by
  apply exchange_of_sqrt_odd (by omega)
  have hge : m ≤ m + m % 2 := Nat.le_add_right m (m % 2)
  have hle : m + m % 2 ≤ 4 * a ^ 2 + 8 * a + 2 := by omega
  have hsq : Nat.sqrt (m + m % 2) = 2 * a + 1 :=
    sqrt_eq_of_bounds (by nlinarith) (by nlinarith)
  rw [hsq]; omega

lemma exchange_top_odd (a : Nat) : exchange (4 * a ^ 2 + 8 * a + 3) = 4 * a ^ 2 + 8 * a + 4 := by
  have hm : (4 * a ^ 2 + 8 * a + 3) % 2 = 1 := by omega
  rw [exchange_of_sqrt_even (by omega)]
  · simp [hm]
  · rw [hm]
    have hsq : Nat.sqrt (4 * a ^ 2 + 8 * a + 3 + 1) = 2 * a + 2 :=
      sqrt_eq_of_bounds (by nlinarith) (by nlinarith)
    rw [hsq]; omega

lemma exchange_top_even (a : Nat) : exchange (4 * a ^ 2 + 8 * a + 4) = 4 * a ^ 2 + 8 * a + 3 := by
  have hm : (4 * a ^ 2 + 8 * a + 4) % 2 = 0 := by omega
  rw [exchange_of_sqrt_even (by omega)]
  · simp [hm]
  · rw [hm]
    have hsq : Nat.sqrt (4 * a ^ 2 + 8 * a + 4 + 0) = 2 * a + 2 :=
      sqrt_eq_of_bounds (by nlinarith) (by nlinarith)
    rw [hsq]; omega

-- Comparison helpers for `tailP0` and `tailP1`
lemma rep10_add (a b : Nat) : rep10 (a + b) = rep10 a ++ rep10 b := by
  induction a with
  | zero => simp [rep10]
  | succ a ih => simp [Nat.succ_add, rep10, ih]

lemma bitsVal_P0_lt_P1_same (j z q u s : Nat) :
    bitsVal 1 (tailP0 j z q (u + (s + 1))) < bitsVal 1 (tailP1 j z q u (s + 1)) := by
  have h1 : tailP0 j z q (u + (s + 1)) =
      (false :: rep10 j ++ List.replicate z false ++ rep10 q ++ List.replicate u false) ++
        false :: List.replicate s false := by
    simp only [tailP0, List.replicate_add, List.replicate_succ, List.append_assoc]
  have h2 : tailP1 j z q u (s + 1) =
      (false :: rep10 j ++ List.replicate z false ++ rep10 q ++ List.replicate u false) ++
        true :: List.replicate s true := by
    simp only [tailP1, List.replicate_succ, List.append_assoc]
  rw [h1, h2]
  apply bitsVal_lt_of_prefix
  simp

lemma bitsVal_P1_lt_P0_4a3 (j q s : Nat) :
    bitsVal 1 (tailP1 j 1 q 1 (s + 1)) < bitsVal 1 (tailP0 j 1 (q + 1) s) := by
  have h1 : tailP1 j 1 q 1 (s + 1) =
      (false :: rep10 j ++ List.replicate 1 false ++ rep10 q) ++
        false :: List.replicate (s + 1) true := by
    simp [tailP1, List.append_assoc]
  have h2 : tailP0 j 1 (q + 1) s =
      (false :: rep10 j ++ List.replicate 1 false ++ rep10 q) ++
        true :: (false :: List.replicate s false) := by
    rw [tailP0, rep10_add q 1]; simp [rep10, List.append_assoc]
  rw [h1, h2]
  apply bitsVal_lt_of_prefix
  simp

lemma bitsVal_shift_j {j : Nat} {s₁ s₂ : List Bool} (hlen : s₁.length = s₂.length + 1) :
    bitsVal 1 (false :: (rep10 j ++ false :: s₁)) <
      bitsVal 1 (false :: (rep10 (j + 1) ++ s₂)) := by
  have h1 : false :: (rep10 j ++ false :: s₁) = (false :: rep10 j) ++ false :: s₁ := rfl
  have h2 : false :: (rep10 (j + 1) ++ s₂) = (false :: rep10 j) ++ true :: (false :: s₂) := by
    rw [rep10_add j 1]; simp [rep10, List.append_assoc]
  rw [h1, h2]
  apply bitsVal_lt_of_prefix
  simp; omega

lemma bitsVal_shift_j_to_P0_top {j : Nat} {s₁ s₂ : List Bool} (hlen : s₁.length = s₂.length) :
    bitsVal 1 (false :: (rep10 j ++ false :: s₁)) <
      bitsVal 1 (false :: (rep10 j ++ true :: s₂)) := by
  have h1 : false :: (rep10 j ++ false :: s₁) = (false :: rep10 j) ++ false :: s₁ := rfl
  have h2 : false :: (rep10 j ++ true :: s₂) = (false :: rep10 j) ++ true :: s₂ := rfl
  rw [h1, h2]
  apply bitsVal_lt_of_prefix hlen

lemma minCode_exchange_lt_succ (n : Nat) :
    minimumCode (exchange n) < minimumCode (exchange (n + 1)) := by
  have hex0 : exchange 0 = 0 := rfl
  have hex1 : exchange 1 = 1 := exchange_id_interval (a := 0) (by omega) (by omega)
  have hex2 : exchange 2 = 2 := exchange_id_interval (a := 0) (by omega) (by omega)
  have hex3 : exchange 3 = 4 := exchange_top_odd 0
  have hex4 : exchange 4 = 3 := exchange_top_even 0
  match n with
  | 0 =>
    rw [hex0, hex1, minimumCode_zero, minimumCode_one]
    decide
  | 1 =>
    rw [hex1, hex2, minimumCode_one, show (2 : Nat) = 4 * 0 ^ 2 + 6 * 0 + 2 from rfl,
        minCode_4a2_top 0]
    apply bitsVal_lt_of_length_lt; simp [tailP0_length]
  | 2 =>
    rw [hex2, hex3,
        show (2 : Nat) = 4 * 0 ^ 2 + 6 * 0 + 2 from rfl, minCode_4a2_top 0,
        show (4 : Nat) = 4 * 0 ^ 2 + 8 * 0 + 4 from rfl, minCode_4a3_top_even 0]
    apply bitsVal_lt_of_length_lt; simp [tailP0_length]
  | 3 =>
    rw [hex3, hex4,
        show (4 : Nat) = 4 * 0 ^ 2 + 8 * 0 + 4 from rfl, minCode_4a3_top_even 0,
        show (3 : Nat) = 4 * 0 ^ 2 + 8 * 0 + 3 from rfl, minCode_4a3_top_odd 0]
    exact bitsVal_P0_lt_P1_same 0 0 0 0 0
  | n + 4 =>
    -- Let m = n + 4 ≥ 4. Find a ≥ 1 such that 4a² ≤ m < 4(a+1)².
    -- Even cleaner: let a := (Nat.sqrt (n + 4)) / 2!
    set m := n + 4
    set a := Nat.sqrt m / 2
    have ha : 1 ≤ a := by
      have h2 : 2 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
      omega
    have hm_lo : 4 * a ^ 2 ≤ m := by
      have h1 : (2 * a) * (2 * a) ≤ m := by
        have : 2 * a ≤ Nat.sqrt m := by omega
        calc (2 * a) * (2 * a) ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul this this
          _ ≤ m := Nat.sqrt_le m
      nlinarith
    have hm_hi : m < 4 * (a + 1) ^ 2 := by
      have h1 : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
      have h2 : Nat.sqrt m + 1 ≤ 2 * (a + 1) := by omega
      have h3 : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ (2 * (a + 1)) * (2 * (a + 1)) :=
        Nat.mul_le_mul h2 h2
      nlinarith
    -- Now split m in [4a², 4a² + 8a + 3] into the exact sub-intervals!
    -- Case 0: m = 4a² (transition from 4(a-1)+3 to 4a)
    by_cases h0 : m = 4 * a ^ 2
    · rw [h0]
      have h_prev : 4 * a ^ 2 = 4 * (a - 1) ^ 2 + 8 * (a - 1) + 4 := by zify [ha]; ring
      rw [h_prev, exchange_top_even (a - 1), minCode_4a3_top_odd (a - 1)]
      have h_next : 4 * (a - 1) ^ 2 + 8 * (a - 1) + 4 + 1 = 4 * a ^ 2 + 1 := by omega
      rw [h_next, exchange_swap_interval (a := a) (by omega) (by omega)]
      have hmod : (4 * a ^ 2 + 1) % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte]
      have h2 : 4 * a ^ 2 + 1 + 1 = 4 * a ^ 2 + 2 * 0 + 2 := by ring
      rw [h2, minCode_4a_even a 0 (by omega)]
      apply bitsVal_lt_of_length_lt
      simp only [tailP1_length, tailP0_length]
      omega
    -- Case 1: 4a² + 1 ≤ m < 4a² + 2a (inside n = 4a)
    · by_cases h1 : m < 4 * a ^ 2 + 2 * a
      · set d := m - 4 * a ^ 2
        by_cases hpar : d % 2 = 1
        · -- m = 4a² + 2j + 1 → m+1 = 4a² + 2j + 2; swapped: 4a² + 2j + 2 < 4a² + 2j + 1
          set j := d / 2
          have hj : j < a := by omega
          have hm1 : m = 4 * a ^ 2 + 2 * j + 1 := by omega
          have hm2 : m + 1 = 4 * a ^ 2 + 2 * j + 2 := by omega
          rw [exchange_swap_interval (a := a) (by omega) (by omega),
              exchange_swap_interval (a := a) (by omega) (by omega)]
          have hp1 : m % 2 = 1 := by omega
          have hp2 : (m + 1) % 2 = 0 := by omega
          simp only [hp1, hp2, Nat.zero_ne_one, ↓reduceIte, Nat.add_sub_cancel]
          rw [show m + 1 = 4 * a ^ 2 + 2 * j + 2 from hm2,
              show m = 4 * a ^ 2 + 2 * j + 1 from hm1,
              minCode_4a_even a j hj, minCode_4a_odd a j hj]
          have hS : 2 * a - 1 = (2 * a - 2) + 1 := by omega
          rw [hS]
          simpa using bitsVal_P0_lt_P1_same j 1 (a - 1 - j) 0 (2 * a - 2)
        · -- m = 4a² + 2j + 2 → m+1 = 4a² + 2j + 3 (j+1 < a); swapped: 4a² + 2j + 1 < 4a² + 2(j+1) + 2
          set j := d / 2 - 1
          have hj : j + 1 < a := by omega
          have hm1 : m = 4 * a ^ 2 + 2 * j + 2 := by omega
          have hm2 : m + 1 = 4 * a ^ 2 + 2 * (j + 1) + 1 := by omega
          rw [exchange_swap_interval (a := a) (by omega) (by omega),
              exchange_swap_interval (a := a) (by omega) (by omega)]
          have hp1 : m % 2 = 0 := by omega
          have hp2 : (m + 1) % 2 = 1 := by omega
          simp only [hp1, hp2, Nat.zero_ne_one, ↓reduceIte]
          rw [show m - 1 = 4 * a ^ 2 + 2 * j + 1 by omega,
              show m + 1 + 1 = 4 * a ^ 2 + 2 * (j + 1) + 2 by omega,
              minCode_4a_odd a j (by omega), minCode_4a_even a (j + 1) hj]
          simp only [tailP1, tailP0, List.replicate_zero, List.replicate_one,
            List.append_nil, List.cons_append, List.append_assoc, List.nil_append]
          apply bitsVal_shift_j
          simp [rep10_length]; omega
      -- Case 2: m = 4a² + 2a (transition n = 4a → 4a+1)
      · by_cases h2 : m = 4 * a ^ 2 + 2 * a
        · rw [exchange_swap_interval (a := a) (by omega) (by omega),
              exchange_swap_interval (a := a) (by omega) (by omega)]
          have hp1 : m % 2 = 0 := by omega
          have hp2 : (m + 1) % 2 = 1 := by omega
          simp only [hp1, hp2, Nat.zero_ne_one, ↓reduceIte]
          rw [show m - 1 = 4 * a ^ 2 + 2 * (a - 1) + 1 by omega,
              show m + 1 + 1 = 4 * a ^ 2 + 2 * a + 2 * 0 + 2 by omega,
              minCode_4a_odd a (a - 1) (by omega), minCode_4a1_even a 0 (by omega)]
          apply bitsVal_lt_of_length_lt
          simp only [tailP1_length, tailP0_length]; omega
        -- Case 3: 4a² + 2a + 1 ≤ m < 4a² + 4a (inside n = 4a+1)
        · by_cases h3 : m < 4 * a ^ 2 + 4 * a
          · set d := m - (4 * a ^ 2 + 2 * a)
            by_cases hpar : d % 2 = 1
            · set j := d / 2
              have hj : j < a := by omega
              rw [exchange_swap_interval (a := a) (by omega) (by omega),
                  exchange_swap_interval (a := a) (by omega) (by omega)]
              have hp1 : m % 2 = 1 := by omega
              have hp2 : (m + 1) % 2 = 0 := by omega
              simp only [hp1, hp2, Nat.zero_ne_one, ↓reduceIte, Nat.add_sub_cancel]
              rw [show m + 1 = 4 * a ^ 2 + 2 * a + 2 * j + 2 by omega,
                  show m = 4 * a ^ 2 + 2 * a + 2 * j + 1 by omega,
                  minCode_4a1_even a j hj, minCode_4a1_odd a j hj]
              have hS2 : 2 * a - 1 = (2 * a - 2) + 1 := by omega
              have hS : 2 * a = 1 + ((2 * a - 2) + 1) := by omega
              conv_lhs => rw [hS]
              conv_rhs => rw [hS2]
              exact bitsVal_P0_lt_P1_same j 1 (a - 1 - j) 1 (2 * a - 2)
            · set j := d / 2 - 1
              have hj : j + 1 < a := by omega
              rw [exchange_swap_interval (a := a) (by omega) (by omega),
                  exchange_swap_interval (a := a) (by omega) (by omega)]
              have hp1 : m % 2 = 0 := by omega
              have hp2 : (m + 1) % 2 = 1 := by omega
              simp only [hp1, hp2, Nat.zero_ne_one, ↓reduceIte]
              rw [show m - 1 = 4 * a ^ 2 + 2 * a + 2 * j + 1 by omega,
                  show m + 1 + 1 = 4 * a ^ 2 + 2 * a + 2 * (j + 1) + 2 by omega,
                  minCode_4a1_odd a j (by omega), minCode_4a1_even a (j + 1) hj]
              simp only [tailP1, tailP0, List.replicate_one,
                List.cons_append, List.append_assoc, List.nil_append]
              apply bitsVal_shift_j
              simp [rep10_length]; omega
          -- Case 4: m = 4a² + 4a (transition 4a²+4a-1 → (2a+1)², same length 4a+1)
          · by_cases h4 : m = 4 * a ^ 2 + 4 * a
            · rw [exchange_swap_interval (a := a) (by omega) (by omega),
                  exchange_id_interval (a := a) (by omega) (by omega)]
              have hp1 : m % 2 = 0 := by omega
              simp only [hp1, Nat.zero_ne_one, ↓reduceIte]
              rw [show m - 1 = 4 * a ^ 2 + 2 * a + 2 * (a - 1) + 1 by omega,
                  show m + 1 = (2 * a + 1) ^ 2 by nlinarith,
                  minCode_4a1_odd a (a - 1) (by omega), minCode_4a1_top a ha]
              have hsub : a - 1 - (a - 1) = 0 := by omega
              rw [hsub]
              simp only [tailP1, rep10, List.replicate_zero, List.replicate_one,
                List.append_nil, List.cons_append, List.append_assoc, List.nil_append]
              have hR : List.replicate (2 * a + 1) true = true :: List.replicate (2 * a) true := by
                rw [List.replicate_succ]
              rw [hR]
              apply bitsVal_shift_j_to_P0_top
              simp; omega
            -- Case 5: m = (2a+1)² = 4a² + 4a + 1 (transition n = 4a+1 → 4a+2)
            · by_cases h5 : m = 4 * a ^ 2 + 4 * a + 1
              · rw [exchange_id_interval (a := a) (by omega) (by omega),
                    exchange_id_interval (a := a) (by omega) (by omega)]
                rw [show m + 1 = 4 * a ^ 2 + 4 * a + 2 * 0 + 2 by omega,
                    show m = (2 * a + 1) ^ 2 by nlinarith,
                    minCode_4a1_top a ha, minCode_4a2_even a 0 (by omega)]
                apply bitsVal_lt_of_length_lt
                simp only [tailP1_length, tailP0_length]; omega
              -- Case 6: 4a² + 4a + 2 ≤ m ≤ 4a² + 6a + 1 (inside n = 4a+2)
              · by_cases h6 : m < 4 * a ^ 2 + 6 * a + 1
                · set d := m - (4 * a ^ 2 + 4 * a + 2)
                  rw [exchange_id_interval (a := a) (by omega) (by omega),
                      exchange_id_interval (a := a) (by omega) (by omega)]
                  by_cases hpar : d % 2 = 0
                  · set j := d / 2
                    have hj : j < a := by omega
                    rw [show m + 1 = 4 * a ^ 2 + 4 * a + 2 * j + 3 by omega,
                        show m = 4 * a ^ 2 + 4 * a + 2 * j + 2 by omega,
                        minCode_4a2_even a j hj, minCode_4a2_odd a j hj]
                    simpa using bitsVal_P0_lt_P1_same j 1 (a - 1 - j) 0 (2 * a)
                  · set j := d / 2
                    have hj : j + 1 < a := by omega
                    rw [show m + 1 = 4 * a ^ 2 + 4 * a + 2 * (j + 1) + 2 by omega,
                        show m = 4 * a ^ 2 + 4 * a + 2 * j + 3 by omega,
                        minCode_4a2_odd a j (by omega), minCode_4a2_even a (j + 1) hj]
                    simp only [tailP1, tailP0, List.replicate_zero, List.replicate_one,
                      List.append_nil, List.cons_append, List.append_assoc, List.nil_append]
                    apply bitsVal_shift_j
                    simp [rep10_length]; omega
                -- Case 7: m = 4a² + 6a + 1 (→ 4a² + 6a + 2, same length 4a+2)
                · by_cases h7 : m = 4 * a ^ 2 + 6 * a + 1
                  · rw [exchange_id_interval (a := a) (by omega) (by omega),
                        exchange_id_interval (a := a) (by omega) (by omega)]
                    rw [show m + 1 = 4 * a ^ 2 + 6 * a + 2 by omega,
                        show m = 4 * a ^ 2 + 4 * a + 2 * (a - 1) + 3 by omega,
                        minCode_4a2_odd a (a - 1) (by omega), minCode_4a2_top a]
                    have hsub : a - 1 - (a - 1) = 0 := by omega
                    have ha1 : a = (a - 1) + 1 := by omega
                    have hR : tailP0 a 0 0 (2 * a) =
                        false :: (rep10 ((a - 1) + 1) ++ List.replicate (2 * a) false) := by
                      rw [← ha1]; simp [tailP0, rep10]
                    rw [hsub, hR]
                    simp only [tailP1, rep10, List.replicate_zero, List.replicate_one,
                      List.append_nil, List.cons_append, List.append_assoc, List.nil_append]
                    apply bitsVal_shift_j
                    simp
                  -- Case 8: m = 4a² + 6a + 2 (transition n = 4a+2 → 4a+3)
                  · by_cases h8 : m = 4 * a ^ 2 + 6 * a + 2
                    · rw [exchange_id_interval (a := a) (by omega) (by omega),
                          exchange_id_interval (a := a) (by omega) (by omega)]
                      rw [show m + 1 = 4 * a ^ 2 + 6 * a + 2 * 0 + 3 by omega,
                          show m = 4 * a ^ 2 + 6 * a + 2 from h8,
                          minCode_4a2_top a, minCode_4a3_odd a 0 (by omega)]
                      apply bitsVal_lt_of_length_lt
                      simp only [tailP0_length, tailP1_length]; omega
                    -- Case 9: 4a² + 6a + 3 ≤ m < 4a² + 8a + 2 (inside n = 4a+3)
                    · by_cases h9 : m < 4 * a ^ 2 + 8 * a + 2
                      · set d := m - (4 * a ^ 2 + 6 * a + 3)
                        rw [exchange_id_interval (a := a) (by omega) (by omega),
                            exchange_id_interval (a := a) (by omega) (by omega)]
                        by_cases hpar : d % 2 = 0
                        · set j := d / 2
                          have hj : j < a := by omega
                          rw [show m + 1 = 4 * a ^ 2 + 6 * a + 2 * j + 4 by omega,
                              show m = 4 * a ^ 2 + 6 * a + 2 * j + 3 by omega,
                              minCode_4a3_odd a j hj, minCode_4a3_even a j hj]
                          have hq : a - j = (a - 1 - j) + 1 := by omega
                          rw [hq]
                          exact bitsVal_P1_lt_P0_4a3 j (a - 1 - j) (2 * a)
                        · set j := d / 2
                          have hj : j + 1 < a := by omega
                          rw [show m + 1 = 4 * a ^ 2 + 6 * a + 2 * (j + 1) + 3 by omega,
                              show m = 4 * a ^ 2 + 6 * a + 2 * j + 4 by omega,
                              minCode_4a3_even a j (by omega), minCode_4a3_odd a (j + 1) hj]
                          simp only [tailP0, tailP1, List.replicate_one,
                            List.cons_append, List.append_assoc, List.nil_append]
                          apply bitsVal_shift_j
                          simp [rep10_length]; omega
                      -- Case 10: m = 4a² + 8a + 2 (→ 4a² + 8a + 4 via exchange(4a²+8a+3))
                      · by_cases h10 : m = 4 * a ^ 2 + 8 * a + 2
                        · rw [exchange_id_interval (a := a) (by omega) (by omega)]
                          rw [show m + 1 = 4 * a ^ 2 + 8 * a + 3 by omega,
                              exchange_top_odd a,
                              show m = 4 * a ^ 2 + 6 * a + 2 * (a - 1) + 4 by omega,
                              minCode_4a3_even a (a - 1) (by omega),
                              minCode_4a3_top_even a]
                          have hsub : a - (a - 1) = 1 := by omega
                          have ha1 : a = (a - 1) + 1 := by omega
                          have hR : tailP0 a 0 0 (2 * a + 1) =
                              false :: (rep10 ((a - 1) + 1) ++ List.replicate (2 * a + 1) false) := by
                            rw [← ha1]; simp [tailP0, rep10]
                          rw [hsub, hR]
                          simp only [tailP0, List.replicate_one,
                            List.cons_append, List.append_assoc, List.nil_append]
                          apply bitsVal_shift_j
                          simp [rep10_length]; omega
                        -- Case 11: m = 4a² + 8a + 3 (swapped: 4a²+8a+4 < 4a²+8a+3)
                        · have h11 : m = 4 * a ^ 2 + 8 * a + 3 := by
                            have hlt : m < 4 * a ^ 2 + 8 * a + 4 := by nlinarith
                            omega
                          rw [h11, exchange_top_odd a,
                              show 4 * a ^ 2 + 8 * a + 3 + 1 = 4 * a ^ 2 + 8 * a + 4 by ring,
                              exchange_top_even a,
                              minCode_4a3_top_even a, minCode_4a3_top_odd a]
                          simpa using bitsVal_P0_lt_P1_same a 0 0 0 (2 * a)

lemma strictMono_minCode_exchange : StrictMono (fun n => minimumCode (exchange n)) :=
  strictMono_nat_of_lt_succ minCode_exchange_lt_succ

/-! ## Section 8: Injectivity of `minimumCode`, `Nat.nth`, and `firstWeight = exchange` -/

lemma minimumCode_exists (m : Nat) (hm : 1 ≤ m) :
    ∃ xs : List Bool, (partitionData xs).2 = m := by
  refine ⟨List.replicate (m - 1) false, ?_⟩
  rw [partitionData_eq_pStats, pStats_replicate_false]
  dsimp only
  omega

lemma minimumCode_pos {m : Nat} (hm : 1 ≤ m) : 1 ≤ minimumCode m := by
  obtain ⟨xs, hxs⟩ := minimumCode_exists m hm
  have hmem : minimumCode m ∈ {v | ∃ xs : List Bool, (partitionData xs).2 = m ∧ code xs = v} :=
    Nat.sInf_mem ⟨code xs, xs, hxs, rfl⟩
  obtain ⟨xs', _, hcode⟩ := hmem
  rw [← hcode]
  exact code_pos xs'

lemma minimumCode_injective : Function.Injective minimumCode := by
  intro m₁ m₂ heq
  by_cases h1 : m₁ = 0
  · subst h1
    by_contra h2
    have hpos := minimumCode_pos (m := m₂) (by omega)
    rw [← heq, minimumCode_zero] at hpos
    omega
  · by_cases h2 : m₂ = 0
    · subst h2
      have hpos := minimumCode_pos (m := m₁) (by omega)
      rw [heq, minimumCode_zero] at hpos
      omega
    · obtain ⟨xs₁, hxs₁⟩ := minimumCode_exists m₁ (by omega)
      obtain ⟨xs₂, hxs₂⟩ := minimumCode_exists m₂ (by omega)
      have hm1 := Nat.sInf_mem (s := {v | ∃ xs : List Bool, (partitionData xs).2 = m₁ ∧ code xs = v})
        ⟨code xs₁, xs₁, hxs₁, rfl⟩
      have hm2 := Nat.sInf_mem (s := {v | ∃ xs : List Bool, (partitionData xs).2 = m₂ ∧ code xs = v})
        ⟨code xs₂, xs₂, hxs₂, rfl⟩
      obtain ⟨y₁, hy₁, hc₁⟩ := hm1
      obtain ⟨y₂, hy₂, hc₂⟩ := hm2
      have hcode : code y₁ = code y₂ := by
        calc code y₁ = minimumCode m₁ := hc₁
          _ = minimumCode m₂ := heq
          _ = code y₂ := hc₂.symm
      have hy : y₁ = y₂ := code_injective hcode
      rw [← hy₁, hy, hy₂]

lemma nth_range_of_strictMono {g : Nat → Nat} (hg : StrictMono g) (n : Nat) :
    Nat.nth (fun v => v ∈ Set.range g) n = g n := by
  classical
  have hcnt : Nat.count (fun v => v ∈ Set.range g) (g n) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hbij : (Finset.range (g n)).filter (fun v => v ∈ Set.range g) =
        (Finset.range n).image g := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Set.mem_range]
      constructor
      · rintro ⟨hv, m, rfl⟩
        exact ⟨m, hg.lt_iff_lt.mp hv, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨hg hm, m, rfl⟩
    rw [hbij, Finset.card_image_of_injective _ hg.injective, Finset.card_range]
  have hnth := Nat.nth_count (p := fun v => v ∈ Set.range g) ⟨n, rfl⟩
  rw [hcnt] at hnth
  exact hnth

lemma firstWeight_eq_exchange (n : Nat) : firstWeight n = exchange n := by
  unfold firstWeight
  have hrange : Set.range minimumCode = Set.range (fun k => minimumCode (exchange k)) := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨exchange m, by rw [exchange_involutive m]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨exchange k, rfl⟩
  rw [hrange, nth_range_of_strictMono strictMono_minCode_exchange n]
  have hset : {m | minimumCode m = minimumCode (exchange n)} = {exchange n} := by
    ext m
    simp only [Set.mem_singleton_iff]
    exact ⟨fun h => minimumCode_injective h, fun h => by rw [h]; rfl⟩
  rw [hset]
  exact csInf_singleton (exchange n)

end A227370Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a227370.main := by
  refine ⟨A227370Proof.firstWeight_eq_exchange, ?_, A227370Proof.sqrt_two_mul_even_iff⟩
  intro n
  rw [A227370Proof.firstWeight_eq_exchange, A227370Proof.firstWeight_eq_exchange]
  exact A227370Proof.exchange_involutive n
