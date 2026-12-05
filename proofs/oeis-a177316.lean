import OMAStatements.S_oeis_a177316

namespace A177316Sol
open Finset

def rr (a b : Fin 4) : Prop := Nat.dist a.val b.val ≤ 1

def okc : Fin 4 → List (Fin 4) → Prop
  | _, [] => True
  | p, x :: l => rr p x ∧ okc x l

def lastS : Fin 4 → List (Fin 4) → ℕ
  | p, [] => if p.val ≤ 1 then 1 else 2
  | _, x :: l => lastS x l

def c21 : Fin 4 → List (Fin 4) → ℕ
  | _, [] => 0
  | p, x :: l => (if p.val = 2 ∧ x.val = 1 then 1 else 0) + c21 x l

def dl (p x : Fin 4) : ℕ := if p.val = 2 ∧ x.val = 1 then 1 else 0

def dec (cnt : Fin 4 → ℕ) (x : Fin 4) : Fin 4 → ℕ := fun v => if v = x then cnt v - 1 else cnt v

def TY (p : Fin 4) (cnt : Fin 4 → ℕ) (e j : ℕ) :=
  {l : List (Fin 4) // (∀ v, l.count v = cnt v) ∧ okc p l ∧ lastS p l = e ∧ c21 p l = j}

def baseB (p : Fin 4) (cnt : Fin 4 → ℕ) (e j : ℕ) : Prop :=
  (∀ v, cnt v = 0) ∧ (if p.val ≤ 1 then 1 else 2) = e ∧ j = 0

def bval (p : Fin 4) (cnt : Fin 4 → ℕ) (e j : ℕ) : ℕ :=
  if (∀ v, cnt v = 0) ∧ (if p.val ≤ 1 then 1 else 2) = e ∧ j = 0 then 1 else 0

def SS (p : Fin 4) (cnt : Fin 4 → ℕ) (j : ℕ) : Finset (Fin 4) :=
  univ.filter fun x => Nat.dist p.val x.val ≤ 1 ∧ 1 ≤ cnt x ∧ (p.val = 2 ∧ x.val = 1 → 1 ≤ j)

theorem count_cons' (x v : Fin 4) (l : List (Fin 4)) :
    (x :: l).count v = l.count v + if x = v then 1 else 0 := by
  rw [List.count_cons]; simp [beq_iff_eq]

theorem card_rec (p : Fin 4) (cnt : Fin 4 → ℕ) (e j : ℕ)
    (hfin : ∀ x ∈ SS p cnt j, Finite (TY x (dec cnt x) e (j - dl p x))) :
    Finite (TY p cnt e j) ∧ Nat.card (TY p cnt e j) =
      bval p cnt e j +
        ∑ x ∈ SS p cnt j, Nat.card (TY x (dec cnt x) e (j - dl p x)) := by
  classical
  haveI : ∀ x : SS p cnt j, Finite (TY x.1 (dec cnt x.1) e (j - dl p x.1)) :=
    fun x => hfin x.1 x.2
  letI : ∀ x : SS p cnt j, Fintype (TY x.1 (dec cnt x.1) e (j - dl p x.1)) :=
    fun x => Fintype.ofFinite _
  let φ : {_u : Unit // baseB p cnt e j} ⊕ (Σ x : SS p cnt j, TY x.1 (dec cnt x.1) e (j - dl p x.1))
      → TY p cnt e j := fun s => match s with
    | Sum.inl u => ⟨[], by
        obtain ⟨_, h1, h2, h3⟩ := u
        exact ⟨fun v => by simp [h1 v], trivial, h2, by simp [c21, h3]⟩⟩
    | Sum.inr ⟨x, l⟩ => ⟨x.1 :: l.1, by
        obtain ⟨x, hx⟩ := x
        obtain ⟨l, hc, ho, he, hj⟩ := l
        simp only [SS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨fun v => ?_, ⟨hx.1, ho⟩, he, ?_⟩
        · rw [count_cons', hc v]; unfold dec
          by_cases h : v = x
          · rw [if_pos h, if_pos h.symm, h]; omega
          · rw [if_neg h, if_neg (Ne.symm h)]; simp
        · simp only [c21, hj]
          simp only [dl]
          split_ifs with h1 <;> omega⟩
  have hinj : Function.Injective φ := by
    rintro (⟨⟨⟩, _⟩ | ⟨x, l⟩) (⟨⟨⟩, _⟩ | ⟨x', l'⟩) h
    · rfl
    · exact absurd (congrArg Subtype.val h) (by simp [φ])
    · exact absurd (congrArg Subtype.val h) (by simp [φ])
    · have h2 := congrArg Subtype.val h
      simp only [φ, List.cons.injEq] at h2
      obtain ⟨h3, h4⟩ := h2
      have hx : x = x' := Subtype.ext h3
      subst hx
      have hl : l = l' := Subtype.ext h4
      subst hl; rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨l, hc, ho, he, hj⟩
    cases l with
    | nil =>
      refine ⟨Sum.inl ⟨(), fun v => by rw [← hc v]; simp, he, by rw [← hj]; rfl⟩, rfl⟩
    | cons x l =>
      obtain ⟨hr, ho'⟩ := ho
      have hcx : 1 ≤ cnt x := by rw [← hc x, count_cons']; simp
      have hjx : p.val = 2 ∧ x.val = 1 → 1 ≤ j := by
        intro h; rw [← hj]; simp only [c21, if_pos h]; omega
      have hxS : x ∈ SS p cnt j := by
        simp only [SS, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hr, hcx, hjx⟩
      refine ⟨Sum.inr ⟨⟨x, hxS⟩, ⟨l, fun v => ?_, ho', he, ?_⟩⟩, rfl⟩
      · have := hc v; rw [count_cons'] at this; unfold dec
        by_cases h : v = x
        · rw [if_pos h.symm] at this; rw [if_pos h]; omega
        · rw [if_neg (Ne.symm h)] at this; rw [if_neg h]; omega
      · show c21 x l = j - dl p x
        have h2 := hj; simp only [c21] at h2; unfold dl; split_ifs at h2 ⊢ <;> omega
  haveI : Finite (Σ x : SS p cnt j, TY x.1 (dec cnt x.1) e (j - dl p x.1)) := Finite.of_fintype _
  refine ⟨Finite.of_surjective φ hsurj, ?_⟩
  rw [← Nat.card_eq_of_bijective φ ⟨hinj, hsurj⟩, Nat.card_sum, Nat.card_sigma]
  congr 1
  · by_cases hb : (∀ v, cnt v = 0) ∧ (if p.val ≤ 1 then 1 else 2) = e ∧ j = 0
    · rw [bval, if_pos hb]; haveI : Nonempty {_u : Unit // baseB p cnt e j} := ⟨⟨(), hb⟩⟩
      exact Nat.card_unique
    · rw [bval, if_neg hb]; haveI : IsEmpty {_u : Unit // baseB p cnt e j} := ⟨fun u => hb u.2⟩
      exact Nat.card_of_isEmpty
  · exact Finset.sum_coe_sort (SS p cnt j) (fun x => Nat.card (TY x (dec cnt x) e (j - dl p x)))

def W (a p : ℕ) : ℕ := (a + p - 1).choose a

def comp : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | b + 1, k + 1 => b.choose k

theorem W_zero_left (p : ℕ) : W 0 p = 1 := by simp [W]
theorem W_succ_zero (a : ℕ) : W (a + 1) 0 = 0 := by
  simp only [W]; rw [show a + 1 + 0 - 1 = a by omega]; exact Nat.choose_succ_self a
theorem W_pascal (a p : ℕ) : W (a + 1) (p + 1) = W a (p + 1) + W (a + 1) p := by
  simp only [W]
  rw [show a + 1 + (p + 1) - 1 = (a + p) + 1 by omega, show a + (p + 1) - 1 = a + p by omega,
    show a + 1 + p - 1 = a + p by omega, Nat.choose_succ_succ']

theorem comp_zero_zero : comp 0 0 = 1 := rfl
theorem comp_zero_succ (k : ℕ) : comp 0 (k + 1) = 0 := rfl
theorem comp_succ_zero (b : ℕ) : comp (b + 1) 0 = 0 := rfl
theorem comp_succ_succ (b k : ℕ) : comp (b + 1) (k + 1) = b.choose k := rfl

def F1 (e j a b c d : ℕ) : ℕ :=
  if e = 1 then b.choose j * comp c j * W a (b + 1 - j) * W d (c - j)
  else if e = 2 then b.choose j * comp c (j + 1) * W a (b - j) * W d (c - j) else 0

def F0 (e j a b c d : ℕ) : ℕ :=
  if e = 1 then (comp b (j + 1) + if b = 0 ∧ c = 0 ∧ j = 0 then 1 else 0) * comp c j *
      W a (b + 1 - j) * W d (c - j)
  else if e = 2 then comp b (j + 1) * comp c (j + 1) * W a (b - j) * W d (c - j) else 0

def F2 (e j a b c d : ℕ) : ℕ :=
  if e = 1 then (if j = 0 then 0 else comp b j * c.choose (j - 1) * W a (b + 1 - j) * W d (c + 1 - j))
  else if e = 2 then comp b j * c.choose j * W a (b - j) * W d (c + 1 - j) else 0

def F3 (e j a b c d : ℕ) : ℕ :=
  if e = 1 then (if j = 0 then 0 else comp b j * comp c j * W a (b + 1 - j) * W d (c + 1 - j))
  else if e = 2 then comp b j * comp c (j + 1) * W a (b - j) * W d (c + 1 - j) +
      (if b = 0 ∧ c = 0 ∧ j = 0 then 1 else 0) * W a 0 * W d 1 else 0

-- test identity: prev = 1, e = 2
theorem key1 (a b j : ℕ) : b.choose j * W a (b + 1 - j) =
    (if 1 ≤ a then b.choose j * W (a - 1) (b + 1 - j) else 0) + b.choose j * W a (b - j) := by
  by_cases hjb : j ≤ b
  · rw [show b + 1 - j = (b - j) + 1 by omega]
    rcases a with _ | a
    · simp [W_zero_left]
    · rw [if_pos (by omega), show a + 1 - 1 = a by omega, W_pascal]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem comp_one_add (b : ℕ) : comp b 1 + (if b = 0 then 1 else 0) = 1 := by
  rcases b with _ | b <;> simp [comp_zero_succ, comp_succ_succ]

theorem key0 (a b : ℕ) : W a (b + 1) = (if a = 0 ∧ b = 0 then 1 else 0) +
    (if 1 ≤ a then W (a - 1) (b + 1) else 0) + (if 1 ≤ b then W a b else 0) := by
  rcases a with _ | a
  · rcases b with _ | b <;> simp [W_zero_left]
  · rcases b with _ | b
    · simp [W_pascal, W_succ_zero]
    · simp [W_pascal]

theorem id12 (j a b c d : ℕ) :
    F1 2 j a b c d = (if 1 ≤ a then F0 2 j (a - 1) b c d else 0) +
      (if 1 ≤ b then F1 2 j a (b - 1) c d else 0) + (if 1 ≤ c then F2 2 j a b (c - 1) d else 0) := by
  simp only [F0, F1, F2, if_neg (show (2:ℕ) ≠ 1 by omega), if_true]
  rcases c with _ | c
  · simp [comp_zero_succ]
  rw [if_pos (show 1 ≤ c + 1 by omega), show c + 1 - 1 = c by omega]
  simp only [comp_succ_succ]
  rcases b with _ | b
  · rcases j with _ | j <;> simp [comp_zero_zero, comp_zero_succ, comp_succ_zero]
  rw [if_pos (show 1 ≤ b + 1 by omega), show b + 1 - 1 = b by omega]
  rcases j with _ | j
  · rcases a with _ | a
    · simp [W_zero_left, comp_succ_succ, comp_succ_zero]
    · simp only [comp_succ_succ, comp_succ_zero, Nat.choose_zero_right, Nat.sub_zero,
        if_pos (show 1 ≤ a + 1 by omega), show a + 1 - 1 = a by omega, W_pascal]
      ring
  · simp only [comp_succ_succ, Nat.choose_succ_succ', show b + 1 - (j + 1) = b - j by omega]
    by_cases hjb : j + 1 ≤ b
    · obtain ⟨m, hm⟩ : ∃ m, b - j = m + 1 := ⟨b - j - 1, by omega⟩
      rw [show b - (j + 1) = m by omega, hm]
      rcases a with _ | a
      · simp only [W_zero_left]; simp; ring
      · simp only [if_pos (show 1 ≤ a + 1 by omega), show a + 1 - 1 = a by omega, W_pascal]
        ring
    · rw [Nat.choose_eq_zero_of_lt (show b < j + 1 by omega)]
      rcases a with _ | a <;> simp

theorem id01 (j a b c d : ℕ) :
    F0 1 j a b c d =
      (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ j = 0 then 1 else 0) +
      (if 1 ≤ a then F0 1 j (a - 1) b c d else 0) +
      (if 1 ≤ b then F1 1 j a (b - 1) c d else 0) := by
  simp only [F0, F1, if_true]
  rcases b with _ | b
  · rcases c with _ | c
    · rcases j with _ | j
      · have hW1 : ∀ x : ℕ, W x 1 = 1 := fun x => by simp [W]
        rcases a with _ | a <;> rcases d with _ | d <;>
          simp [hW1, W_zero_left, W_succ_zero, comp_zero_zero, comp_zero_succ]
      · simp [comp_zero_succ]
    · simp [comp_zero_succ]
  rw [if_neg (show ¬(a = 0 ∧ b + 1 = 0 ∧ c = 0 ∧ d = 0 ∧ j = 0) by omega),
    if_neg (show ¬(b + 1 = 0 ∧ c = 0 ∧ j = 0) by omega),
    if_pos (show 1 ≤ b + 1 by omega), show b + 1 - 1 = b by omega]
  simp only [comp_succ_succ, add_zero, zero_add]
  by_cases hjb : j ≤ b
  · rw [show b + 1 + 1 - j = (b + 1 - j) + 1 by omega]
    generalize b + 1 - j = m
    rcases a with _ | a
    · simp only [W_zero_left]; simp
    · simp only [if_pos (show 1 ≤ a + 1 by omega), show a + 1 - 1 = a by omega, W_pascal]
      ring
  · rw [Nat.choose_eq_zero_of_lt (show b < j by omega)]
    simp

theorem id02 (j a b c d : ℕ) :
    F0 2 j a b c d =
      0 +
      (if 1 ≤ a then F0 2 j (a - 1) b c d else 0) +
      (if 1 ≤ b then F1 2 j a (b - 1) c d else 0) := by
  simp only [F0, F1, if_neg (show (2:ℕ) ≠ 1 by omega), if_true]
  rcases b with _ | b
  · simp [comp_zero_succ]
  rw [if_pos (show 1 ≤ b + 1 by omega), show b + 1 - 1 = b by omega]
  simp only [comp_succ_succ]
  by_cases hjb : j ≤ b
  · rw [show b + 1 - j = (b - j) + 1 by omega]
    generalize b - j = m
    rcases a with _ | a
    · simp only [W_zero_left]; simp
    · simp only [if_pos (show 1 ≤ a + 1 by omega), show a + 1 - 1 = a by omega, W_pascal]
      ring
  · rw [Nat.choose_eq_zero_of_lt (show b < j by omega)]
    simp

theorem id11 (j a b c d : ℕ) :
    F1 1 j a b c d =
      (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ j = 0 then 1 else 0) +
      (if 1 ≤ a then F0 1 j (a - 1) b c d else 0) +
      (if 1 ≤ b then F1 1 j a (b - 1) c d else 0) +
      (if 1 ≤ c then F2 1 j a b (c - 1) d else 0) := by
  simp only [F0, F1, F2, if_true]
  rcases c with _ | c
  · rcases j with _ | j
    · rcases b with _ | b
      · have hW1 : ∀ x : ℕ, W x 1 = 1 := fun x => by simp [W]
        rcases a with _ | a <;> rcases d with _ | d <;>
          simp [hW1, W_zero_left, W_succ_zero, comp_zero_zero, comp_zero_succ]
      · rw [if_neg (show ¬(a = 0 ∧ b + 1 = 0 ∧ 0 = 0 ∧ d = 0 ∧ 0 = 0) by omega),
          if_neg (show ¬(b + 1 = 0 ∧ 0 = 0 ∧ 0 = 0) by omega),
          if_pos (show 1 ≤ b + 1 by omega), if_neg (show ¬(1 ≤ 0) by omega),
          show b + 1 - 1 = b by omega]
        simp only [comp_zero_zero, comp_succ_succ, Nat.choose_zero_right, Nat.sub_zero,
          add_zero, zero_add, mul_one]
        rcases a with _ | a
        · simp only [W_zero_left, if_neg (show ¬(1 ≤ 0) by omega)]; ring
        · simp only [if_pos (show 1 ≤ a + 1 by omega), show a + 1 - 1 = a by omega, W_pascal]
          ring
    · simp [comp_zero_succ]
  rcases j with _ | j
  · simp [comp_succ_zero]
  rw [if_neg (show ¬(a = 0 ∧ b = 0 ∧ c + 1 = 0 ∧ d = 0 ∧ j + 1 = 0) by omega),
    if_neg (show ¬(b = 0 ∧ c + 1 = 0 ∧ j + 1 = 0) by omega),
    if_neg (show ¬(j + 1 = 0) by omega), if_pos (show 1 ≤ c + 1 by omega)]
  simp only [comp_succ_succ, Nat.add_sub_cancel, Nat.add_sub_add_right, add_zero, zero_add]
  rcases b with _ | b
  · simp [comp_zero_succ]
  rw [if_pos (show 1 ≤ b + 1 by omega)]
  simp only [comp_succ_succ, Nat.choose_succ_succ', Nat.add_sub_cancel]
  by_cases hjb : j + 1 ≤ b
  · rw [show b + 1 - j = (b - j) + 1 by omega]
    generalize b - j = m
    rcases a with _ | a
    · simp only [W_zero_left, if_neg (show ¬(1 ≤ 0) by omega)]; ring
    · simp only [if_pos (show 1 ≤ a + 1 by omega), show a + 1 - 1 = a by omega, W_pascal]
      ring
  · rw [Nat.choose_eq_zero_of_lt (show b < j + 1 by omega)]
    simp

theorem id21 (j a b c d : ℕ) :
    F2 1 j a b c d =
      0 +
      (if 1 ≤ b ∧ 1 ≤ j then F1 1 (j - 1) a (b - 1) c d else 0) +
      (if 1 ≤ c then F2 1 j a b (c - 1) d else 0) +
      (if 1 ≤ d then F3 1 j a b c (d - 1) else 0) := by
  simp only [F1, F2, F3, if_true, Nat.zero_add]
  rcases j with _ | j
  · simp
  rcases b with _ | b
  · simp [comp_zero_succ]
  simp only [Nat.add_one_ne_zero, if_false, comp_succ_succ, Nat.add_sub_cancel,
    Nat.add_sub_add_right, if_pos (show 1 ≤ b + 1 ∧ 1 ≤ j + 1 by omega)]
  rcases c with _ | c
  · rcases j with _ | j <;> simp [comp_zero_zero, comp_zero_succ]
  simp only [if_pos (show 1 ≤ c + 1 by omega), Nat.add_sub_cancel]
  rcases j with _ | j
  · simp only [Nat.choose_zero_right, comp_succ_zero, comp_succ_succ, Nat.sub_zero]
    rcases d with _ | d
    · simp [W_zero_left]
    · simp only [if_pos (show 1 ≤ d + 1 by omega), Nat.add_sub_cancel, W_pascal]
      ring
  · simp only [Nat.choose_succ_succ', comp_succ_succ, Nat.add_sub_add_right]
    by_cases hjc : j + 1 ≤ c
    · obtain ⟨m, hm⟩ : ∃ m, c - j = m + 1 := ⟨c - j - 1, by omega⟩
      rw [show c - (j + 1) = m by omega, hm]
      rcases d with _ | d
      · simp [W_zero_left]; ring
      · simp only [if_pos (show 1 ≤ d + 1 by omega), Nat.add_sub_cancel, W_pascal]
        ring
    · rw [Nat.choose_eq_zero_of_lt (show c < j + 1 by omega)]
      simp

theorem id22 (j a b c d : ℕ) :
    F2 2 j a b c d =
      (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ j = 0 then 1 else 0) +
      (if 1 ≤ b ∧ 1 ≤ j then F1 2 (j - 1) a (b - 1) c d else 0) +
      (if 1 ≤ c then F2 2 j a b (c - 1) d else 0) +
      (if 1 ≤ d then F3 2 j a b c (d - 1) else 0) := by
  have hB_W_one : ∀ n : ℕ, W n 1 = 1 := fun n => by simp [W]
  simp only [F1, F2, F3, if_neg (show (2:ℕ) ≠ 1 by omega), if_true]
  rcases j with _ | j
  · rw [if_neg (show ¬(1 ≤ b ∧ 1 ≤ 0) by omega)]
    rcases b with _ | b
    · rcases a with _ | a
      · rcases c with _ | c
        · rcases d with _ | d <;> simp [hB_W_one, comp_zero_zero, comp_zero_succ, W_zero_left]
        · simp only [Nat.choose_zero_right, comp_zero_zero, comp_succ_succ, W_zero_left,
            Nat.sub_zero, Nat.add_sub_cancel, if_pos (show 1 ≤ c + 1 by omega),
            Nat.add_one_ne_zero, false_and, and_false, if_false]
          rcases d with _ | d
          · simp [W_zero_left]
          · simp only [if_pos (show 1 ≤ d + 1 by omega), Nat.add_sub_cancel, W_pascal]
            ring
      · simp [W_succ_zero]
    · simp [comp_succ_zero]
  rcases b with _ | b
  · simp [comp_zero_succ]
  simp only [comp_succ_succ, Nat.add_sub_cancel, Nat.add_sub_add_right,
    if_pos (show 1 ≤ b + 1 ∧ 1 ≤ j + 1 by omega), Nat.add_one_ne_zero, and_false,
    if_false, zero_mul, add_zero, zero_add]
  rcases c with _ | c
  · simp [comp_zero_succ]
  simp only [comp_succ_succ, Nat.choose_succ_succ', if_pos (show 1 ≤ c + 1 by omega),
    Nat.add_sub_cancel]
  by_cases hjc : j ≤ c
  · rw [show c + 1 - j = c - j + 1 by omega]
    rcases d with _ | d
    · simp [W_zero_left]; ring
    · simp only [if_pos (show 1 ≤ d + 1 by omega), Nat.add_sub_cancel, W_pascal]
      ring
  · rw [Nat.choose_eq_zero_of_lt (show c < j + 1 by omega)]
    simp

theorem id31 (j a b c d : ℕ) :
    F3 1 j a b c d =
      0 +
      (if 1 ≤ c then F2 1 j a b (c - 1) d else 0) +
      (if 1 ≤ d then F3 1 j a b c (d - 1) else 0) := by
  simp only [F2, F3, if_true, Nat.zero_add]
  rcases j with _ | j
  · simp
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Nat.add_sub_add_right]
  rcases c with _ | c
  · simp [comp_zero_succ]
  simp only [if_pos (show 1 ≤ c + 1 by omega), Nat.add_sub_cancel,
    comp_succ_succ]
  by_cases hjc : j ≤ c
  · obtain ⟨m, hm⟩ : ∃ m, c - j = m := ⟨c - j, rfl⟩
    rw [show c + 1 - j = m + 1 by omega, hm]
    rcases d with _ | d
    · simp [W_zero_left]
    · simp only [if_pos (show 1 ≤ d + 1 by omega), Nat.add_sub_cancel, W_pascal]
      ring
  · rw [Nat.choose_eq_zero_of_lt (show c < j by omega)]
    simp

theorem id32 (j a b c d : ℕ) :
    F3 2 j a b c d =
      (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ j = 0 then 1 else 0) +
      (if 1 ≤ c then F2 2 j a b (c - 1) d else 0) +
      (if 1 ≤ d then F3 2 j a b c (d - 1) else 0) := by
  have hB_W_one : ∀ n : ℕ, W n 1 = 1 := fun n => by simp [W]
  simp only [F2, F3, if_neg (show (2:ℕ) ≠ 1 by omega), if_true]
  rcases c with _ | c
  · rcases a with _ | a <;> rcases b with _ | b <;> rcases d with _ | d <;>
      rcases j with _ | j <;> simp [comp_zero_succ, comp_zero_zero, W_zero_left, W_succ_zero, hB_W_one]
  simp only [comp_succ_succ, if_pos (show 1 ≤ c + 1 by omega), Nat.add_sub_cancel,
    Nat.add_one_ne_zero, false_and, and_false, if_false, zero_mul, add_zero, zero_add]
  by_cases hjc : j ≤ c
  · rw [show c + 1 + 1 - j = (c - j + 1) + 1 by omega, show c + 1 - j = c - j + 1 by omega]
    rcases d with _ | d
    · simp [W_zero_left]
    · simp only [if_pos (show 1 ≤ d + 1 by omega), Nat.add_sub_cancel, W_pascal]
      ring
  · rw [Nat.choose_eq_zero_of_lt (show c < j by omega)]
    simp


def Fp (p : Fin 4) (e j : ℕ) (cnt : Fin 4 → ℕ) : ℕ :=
  if p.val = 0 then F0 e j (cnt 0) (cnt 1) (cnt 2) (cnt 3)
  else if p.val = 1 then F1 e j (cnt 0) (cnt 1) (cnt 2) (cnt 3)
  else if p.val = 2 then F2 e j (cnt 0) (cnt 1) (cnt 2) (cnt 3)
  else F3 e j (cnt 0) (cnt 1) (cnt 2) (cnt 3)

theorem sum_SS (p : Fin 4) (cnt : Fin 4 → ℕ) (j : ℕ) (g : Fin 4 → ℕ) :
    ∑ x ∈ SS p cnt j, g x = ∑ x : Fin 4,
      if Nat.dist p.val x.val ≤ 1 ∧ 1 ≤ cnt x ∧ (p.val = 2 ∧ x.val = 1 → 1 ≤ j) then g x else 0 := by
  rw [SS, Finset.sum_filter]

theorem rec_id (p : Fin 4) (e j : ℕ) (cnt : Fin 4 → ℕ) (he : e = 1 ∨ e = 2) :
    Fp p e j cnt = bval p cnt e j +
      ∑ x ∈ SS p cnt j, Fp x e (j - dl p x) (dec cnt x) := by
  rw [sum_SS, Fin.sum_univ_four]
  simp only [Fp, dec, dl, bval, Fin.forall_fin_succ, Fin.isValue]
  fin_cases p <;> rcases he with rfl | rfl <;> simp [Nat.dist]
  · rw [id01 j (cnt 0) (cnt 1) (cnt 2) (cnt 3)]; simp only [and_assoc]; try ring
  · rw [id02 j (cnt 0) (cnt 1) (cnt 2) (cnt 3)]; try ring
  · rw [id11 j (cnt 0) (cnt 1) (cnt 2) (cnt 3)]; simp only [and_assoc]; try ring
  · rw [id12 j (cnt 0) (cnt 1) (cnt 2) (cnt 3)]; try ring
  · rw [id21 j (cnt 0) (cnt 1) (cnt 2) (cnt 3)]; try ring
  · rw [id22 j (cnt 0) (cnt 1) (cnt 2) (cnt 3)]; simp only [and_assoc]; try ring
  · rw [id31 j (cnt 0) (cnt 1) (cnt 2) (cnt 3)]; try ring
  · rw [id32 j (cnt 0) (cnt 1) (cnt 2) (cnt 3)]; simp only [and_assoc]; try ring

theorem lastS_mem (p : Fin 4) (l : List (Fin 4)) : lastS p l = 1 ∨ lastS p l = 2 := by
  induction l generalizing p with
  | nil => simp only [lastS]; split_ifs <;> simp
  | cons x l ih => simp only [lastS]; exact ih x

theorem Fp_other (p : Fin 4) (e j : ℕ) (cnt : Fin 4 → ℕ) (h1 : e ≠ 1) (h2 : e ≠ 2) :
    Fp p e j cnt = 0 := by
  simp only [Fp, F0, F1, F2, F3, if_neg h1, if_neg h2]; split_ifs <;> rfl

theorem sum_dec (cnt : Fin 4 → ℕ) (x : Fin 4) (hx : 1 ≤ cnt x) :
    ∑ v, dec cnt x v + 1 = ∑ v, cnt v := by
  simp only [Fin.sum_univ_four, dec]
  fin_cases x <;> simp at hx ⊢ <;> omega

theorem main_ind (N : ℕ) : ∀ (p : Fin 4) (cnt : Fin 4 → ℕ) (e j : ℕ), ∑ v, cnt v = N →
    Finite (TY p cnt e j) ∧ Nat.card (TY p cnt e j) = Fp p e j cnt := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p cnt e j hN
  by_cases he : e = 1 ∨ e = 2
  · have hfin : ∀ x ∈ SS p cnt j, Finite (TY x (dec cnt x) e (j - dl p x)) ∧
        Nat.card (TY x (dec cnt x) e (j - dl p x)) = Fp x e (j - dl p x) (dec cnt x) := by
      intro x hx
      have hx' := hx
      simp only [SS, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      have := sum_dec cnt x hx'.2.1
      exact ih (∑ v, dec cnt x v) (by omega) x (dec cnt x) e (j - dl p x) rfl
    obtain ⟨hf, hc⟩ := card_rec p cnt e j (fun x hx => (hfin x hx).1)
    refine ⟨hf, ?_⟩
    rw [hc, rec_id p e j cnt he]
    congr 1
    exact Finset.sum_congr rfl (fun x hx => (hfin x hx).2)
  · simp only [not_or] at he
    haveI : IsEmpty (TY p cnt e j) := ⟨fun l => by
      rcases lastS_mem p l.1 with h | h
      · exact he.1 (l.2.2.2.1 ▸ h)
      · exact he.2 (l.2.2.2.1 ▸ h)⟩
    exact ⟨inferInstance, by rw [Nat.card_of_isEmpty, Fp_other p e j cnt he.1 he.2]⟩


theorem target_reflect (n : ℕ) :
    ∑ k ∈ range (n + 1), (Nat.choose n k) ^ 2 * (Nat.choose (n + k - 1) k) ^ 2 =
    ∑ j ∈ range (n + 1), (Nat.choose n j * Nat.choose (2 * n - j - 1) (n - 1)) ^ 2 := by
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have e1 : n + 1 - 1 - j = n - j := by omega
  rw [e1, Nat.choose_symm (show j ≤ n by omega), mul_pow]
  congr 2
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact Nat.choose_symm_of_eq_add (show n + (n - j) - 1 = (n - j) + (n - 1) by omega) |>.trans
      (by congr 1; omega)

theorem pair_id0 (n : ℕ) (hn : 1 ≤ n) :
    Nat.choose (n - 1) 0 * Nat.choose (2 * n - 0 - 1) n =
      Nat.choose n 0 * Nat.choose (2 * n - 0 - 1) (n - 1) := by
  simp only [Nat.choose_zero_right, one_mul]
  exact Nat.choose_symm_of_eq_add (by omega)

theorem pair_id (n i : ℕ) (hi : i + 1 ≤ n) :
    Nat.choose (n - 1) (i + 1) * Nat.choose (2 * n - (i + 1) - 1) n +
      Nat.choose (n - 1) i * Nat.choose (2 * n - (i + 1)) n =
      Nat.choose n (i + 1) * Nat.choose (2 * n - (i + 1) - 1) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * m - i := ⟨_, rfl⟩
  have e1 : 2 * (m + 1) - (i + 1) - 1 = M := by omega
  have e2 : 2 * (m + 1) - (i + 1) = M + 1 := by omega
  have e3 : m + 1 - 1 = m := by omega
  rw [e1, e2, e3]
  have hA : Nat.choose M (m + 1) * (m + 1) = Nat.choose M m * (m - i) := by
    rw [Nat.choose_succ_right_eq]; congr 1; omega
  have hB : Nat.choose m (i + 1) * (m + 1) = Nat.choose (m + 1) (i + 1) * (m - i) := by
    rw [Nat.choose_mul_succ_eq]; congr 1; omega
  have key : Nat.choose (m + 1) (i + 1) * Nat.choose M (m + 1) =
      Nat.choose m (i + 1) * Nat.choose M m := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < m + 1 by omega)
    calc Nat.choose (m + 1) (i + 1) * Nat.choose M (m + 1) * (m + 1)
        = Nat.choose (m + 1) (i + 1) * (Nat.choose M (m + 1) * (m + 1)) := by ring
      _ = Nat.choose (m + 1) (i + 1) * (m - i) * Nat.choose M m := by rw [hA]; ring
      _ = Nat.choose m (i + 1) * (m + 1) * Nat.choose M m := by rw [hB]
      _ = Nat.choose m (i + 1) * Nat.choose M m * (m + 1) := by ring
  rw [Nat.choose_succ_succ' M m, Nat.choose_succ_succ' m i] at *
  nlinarith [key]

theorem perj_test (m j : ℕ) : (∑ x : Fin 4, (Fp x 1 j (dec (fun _ => m + 1) x) +
    Fp x 2 j (dec (fun _ => m + 1) x))) =
    ((m + 1).choose j * (2 * (m + 1) - j - 1).choose (m + 1 - 1)) ^ 2 := by
  have h0 : ∀ e, Fp 0 e j (dec (fun _ => m + 1) 0) = F0 e j m (m + 1) (m + 1) (m + 1) := by
    intro e; simp [Fp, dec]
  have h1 : ∀ e, Fp 1 e j (dec (fun _ => m + 1) 1) = F1 e j (m + 1) m (m + 1) (m + 1) := by
    intro e; simp [Fp, dec]
  have h2 : ∀ e, Fp 2 e j (dec (fun _ => m + 1) 2) = F2 e j (m + 1) (m + 1) m (m + 1) := by
    intro e; simp [Fp, dec]
  have h3 : ∀ e, Fp 3 e j (dec (fun _ => m + 1) 3) = F3 e j (m + 1) (m + 1) (m + 1) m := by
    intro e; simp [Fp, dec]
  rw [Fin.sum_univ_four, h0, h0, h1, h1, h2, h2, h3, h3]
  simp only [F0, F1, F2, F3, if_true, if_neg (show (2:ℕ) ≠ 1 by omega)]
  rcases j with _ | i
  · simp only [comp_succ_zero, comp_succ_succ, Nat.choose_zero_right, Nat.sub_zero, if_true,
      Nat.add_one_ne_zero, false_and, if_false]
    have hs : (2 * (m + 1) - 1).choose (m + 1 - 1) = W (m + 1) (m + 1) := by
      simp only [W]
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega,
        show m + 1 + (m + 1) - 1 = 2 * m + 1 by omega, Nat.choose_symm_half]
    rw [hs, W_pascal m m]
    ring
  · simp only [comp_succ_succ, Nat.add_one_ne_zero, false_and, and_false, if_false,
      Nat.add_sub_cancel, Nat.add_sub_add_right, add_zero, zero_mul, mul_zero]
    rcases lt_trichotomy i m with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, m = i + 1 + k := ⟨m - i - 1, by omega⟩
      have hpair := pair_id (i + 1 + k + 1) i (by omega)
      rw [show i + 1 + k + 1 - 1 = i + 1 + k by omega,
        show 2 * (i + 1 + k + 1) - (i + 1) - 1 = i + 1 + k + 1 + (k + 1) - 1 by omega,
        show 2 * (i + 1 + k + 1) - (i + 1) = i + 1 + k + 1 + (k + 2) - 1 by omega] at hpair
      rw [show 2 * (i + 1 + k + 1) - (i + 1) - 1 = i + 1 + k + 1 + (k + 1) - 1 by omega,
        ← hpair]
      rw [show i + 1 + k + 1 - i = k + 2 by omega, show i + 1 + k - i = k + 1 by omega,
        show i + 1 + k - (i + 1) = k by omega]
      change _ = ((i + 1 + k).choose (i + 1) * W (i + 1 + k + 1) (k + 1) +
        (i + 1 + k).choose i * W (i + 1 + k + 1) (k + 2)) ^ 2
      rw [W_pascal (i + 1 + k) (k + 1), W_pascal (i + 1 + k) k]
      ring
    · subst h
      rw [Nat.choose_succ_self, Nat.sub_self, Nat.choose_self, Nat.choose_self,
        show 2 * (i + 1) - (i + 1) - 1 = i by omega, Nat.choose_self,
        show i + 1 - i = 1 by omega]
      simp [W]
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show m < i + 1 by omega),
        Nat.choose_eq_zero_of_lt (show m + 1 < i + 1 by omega)]
      simp


theorem okc_iff (x : Fin 4) (l : List (Fin 4)) : (x :: l).IsChain rr ↔ okc x l := by
  induction l generalizing x with
  | nil => simp [okc]
  | cons y l ih => rw [List.isChain_cons_cons, ih]; rfl

theorem length_eq_sum_count (l : List (Fin 4)) : l.length = ∑ v, l.count v := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons, count_cons', Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.sum_ite_eq]; simp

theorem c21_le (p : Fin 4) (l : List (Fin 4)) : c21 p l ≤ l.length := by
  induction l generalizing p with
  | nil => simp [c21]
  | cons x l ih =>
    simp only [c21, List.length_cons]
    have := ih x
    split_ifs <;> omega

def TopT (n : ℕ) := {l : List (Fin 4) // l.length = 4 * n ∧ (∀ v, l.count v = n) ∧ l.IsChain rr}

theorem top_card (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (TopT n) = ∑ x : Fin 4, ∑ ej ∈ (({1, 2} : Finset ℕ) ×ˢ range (4 * n)),
      Nat.card (TY x (dec (fun _ => n) x) ej.1 ej.2) := by
  classical
  have hfin : ∀ (x : Fin 4) (e j : ℕ), Finite (TY x (dec (fun _ => n) x) e j) :=
    fun x e j => (main_ind _ x _ e j rfl).1
  letI : ∀ (x : Fin 4) (ej : (({1, 2} : Finset ℕ) ×ˢ range (4 * n))),
      Fintype (TY x (dec (fun _ => n) x) ej.1.1 ej.1.2) := fun x ej => by
    haveI := hfin x ej.1.1 ej.1.2; exact Fintype.ofFinite _
  let ψ : (Σ x : Fin 4, Σ ej : (({1, 2} : Finset ℕ) ×ˢ range (4 * n)),
      TY x (dec (fun _ => n) x) ej.1.1 ej.1.2) → TopT n := fun t =>
    ⟨t.1 :: t.2.2.1, by
      obtain ⟨x, ej, l, hc, ho, he, hj⟩ := t
      have hsum := sum_dec (fun _ => n) x hn
      have hl := length_eq_sum_count l
      simp only [hc] at hl
      refine ⟨?_, fun v => ?_, (okc_iff x l).2 ho⟩
      · simp only [List.length_cons, hl]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        omega
      · rw [count_cons', hc v]; unfold dec
        by_cases h : v = x
        · rw [if_pos h, if_pos h.symm]; beta_reduce; omega
        · rw [if_neg h, if_neg (Ne.symm h)]; simp⟩
  have hinj : Function.Injective ψ := by
    rintro ⟨x, ⟨⟨e, j⟩, hej⟩, l, hl⟩ ⟨x', ⟨⟨e', j'⟩, hej'⟩, l', hl'⟩ h
    have h2 := congrArg Subtype.val h
    simp only [ψ, List.cons.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have he : e = e' := hl.2.2.1.symm.trans hl'.2.2.1
    have hj : j = j' := hl.2.2.2.symm.trans hl'.2.2.2
    subst he; subst hj; rfl
  have hsurj : Function.Surjective ψ := by
    rintro ⟨l, hlen, hc, hch⟩
    cases l with
    | nil => simp at hlen; omega
    | cons x l =>
      have hmem : (lastS x l, c21 x l) ∈ (({1, 2} : Finset ℕ) ×ˢ range (4 * n)) := by
        rw [Finset.mem_product, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · rcases lastS_mem x l with h | h <;> simp [h]
        · have := c21_le x l; simp only [List.length_cons] at hlen; omega
      refine ⟨⟨x, ⟨(lastS x l, c21 x l), hmem⟩, ⟨l, fun v => ?_, (okc_iff x l).1 hch, rfl, rfl⟩⟩, rfl⟩
      have := hc v; rw [count_cons'] at this; unfold dec
      by_cases h : v = x
      · rw [if_pos h.symm] at this; rw [if_pos h]; beta_reduce at this ⊢; omega
      · rw [if_neg (Ne.symm h)] at this; rw [if_neg h]; beta_reduce at this ⊢; omega
  rw [← Nat.card_eq_of_bijective ψ ⟨hinj, hsurj⟩, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [Nat.card_sigma]
  exact Finset.sum_coe_sort _ (fun ej : ℕ × ℕ => Nat.card (TY x (dec (fun _ => n) x) ej.1 ej.2))

theorem adjOk_iff (l : List (Fin 4)) : OMA.S_oeis_a177316.adjOk l ↔ l.IsChain rr := by
  induction l with
  | nil => simp [OMA.S_oeis_a177316.adjOk]
  | cons a l ih =>
    cases l with
    | nil => simp [OMA.S_oeis_a177316.adjOk]
    | cons b l =>
      rw [List.isChain_cons_cons, ← ih]
      simp only [OMA.S_oeis_a177316.adjOk, rr]

theorem count_ofFn' {m : ℕ} (s : Fin m → Fin 4) (v : Fin 4) :
    (List.ofFn s).count v = (univ.filter fun i => s i = v).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => s i.succ), Finset.card_filter,
      Finset.card_filter, Fin.sum_univ_succ]
    simp only [beq_iff_eq]
    omega

theorem getD_ofFn' {m : ℕ} (s : Fin m → Fin 4) (i : Fin m) :
    (List.ofFn s).getD i.val 0 = s i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

open scoped Classical in
theorem bindRange (m : ℕ) :
    ((do let a ← (Finset.univ : Finset (Fin m)); pure (a : ℕ)) : Finset ℕ) = Finset.range m := by
  ext i
  simp [Finset.mem_range]

open scoped Classical in
theorem countsOk_card (n : ℕ) (s : Fin (4 * n) → Fin 4) (v : Fin 4) :
    ((do let a ← (Finset.univ : Finset (Fin (4 * n))); pure (a : ℕ)) |>.filter
      (fun i => (List.ofFn s).getD i 0 = v)).card = (Finset.univ.filter fun i => s i = v).card := by
  rw [bindRange, Finset.card_filter, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range (fun i => if (List.ofFn s).getD i 0 = v then 1 else 0)]
  simp only [getD_ofFn']

open scoped Classical in
theorem P_iff (n : ℕ) (s : Fin (4 * n) → Fin 4) :
    (OMA.S_oeis_a177316.countsOk n ((List.finRange (4 * n)).map s) ∧
      OMA.S_oeis_a177316.adjOk ((List.finRange (4 * n)).map s)) ↔
    ((∀ v, (List.ofFn s).count v = n) ∧ (List.ofFn s).IsChain rr) := by
  rw [← List.ofFn_eq_map, adjOk_iff]
  unfold OMA.S_oeis_a177316.countsOk
  simp only [List.length_ofFn, true_and, countsOk_card, count_ofFn']

open scoped Classical in
theorem bridge (n : ℕ) : OMA.S_oeis_a177316.a177316 n =
    Nat.card {l : List (Fin 4) // l.length = 4 * n ∧ (∀ v, l.count v = n) ∧ l.IsChain rr} := by
  unfold OMA.S_oeis_a177316.a177316
  rw [← Nat.card_eq_finsetCard]
  have hP : ∀ x : (Finset.univ.filter fun s : Fin (4 * n) → Fin 4 =>
      OMA.S_oeis_a177316.countsOk n ((List.finRange (4 * n)).map s) ∧
        OMA.S_oeis_a177316.adjOk ((List.finRange (4 * n)).map s)),
      (∀ v, (List.ofFn x.1).count v = n) ∧ (List.ofFn x.1).IsChain rr := by
    intro x
    have hx := x.2
    rw [Finset.mem_filter] at hx
    exact (P_iff n x.1).1 hx.2
  refine Nat.card_eq_of_bijective
    (fun x => ⟨List.ofFn x.1, List.length_ofFn, (hP x).1, (hP x).2⟩) ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have h2 := congrArg Subtype.val h
    simp only [List.ofFn_inj] at h2
    subst h2; rfl
  · rintro ⟨l, hl, hc, hch⟩
    have key : List.ofFn (fun i => l.get (Fin.cast hl.symm i)) = l :=
      (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
    refine ⟨⟨fun i => l.get (Fin.cast hl.symm i), ?_⟩, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (P_iff n _).2 ?_⟩
      rw [key]; exact ⟨hc, hch⟩
    · apply Subtype.ext; exact key


theorem core (n : ℕ) : Nat.card (TopT n) =
    ∑ j ∈ range (n + 1), (Nat.choose n j * Nat.choose (2 * n - j - 1) (n - 1)) ^ 2 := by
  rcases n with _ | m
  · haveI : Unique (TopT 0) := {
      default := ⟨[], rfl, fun v => by simp, List.isChain_nil⟩
      uniq := fun l => by
        apply Subtype.ext
        exact List.eq_nil_of_length_eq_zero (by simpa using l.2.1) }
    rw [Nat.card_unique]; simp
  rw [top_card (m + 1) (by omega)]
  have hT : ∀ (x : Fin 4) (e j : ℕ), Nat.card (TY x (dec (fun _ => m + 1) x) e j) =
      Fp x e j (dec (fun _ => m + 1) x) := fun x e j => (main_ind _ x _ e j rfl).2
  simp only [hT]
  rw [Finset.sum_comm, Finset.sum_product, Finset.sum_pair (show (1:ℕ) ≠ 2 by omega),
    ← Finset.sum_add_distrib]
  have hG : ∀ j ∈ range (4 * (m + 1)),
      (∑ x : Fin 4, Fp x 1 j (dec (fun _ => m + 1) x)) +
        ∑ x : Fin 4, Fp x 2 j (dec (fun _ => m + 1) x) =
      ((m + 1).choose j * (2 * (m + 1) - j - 1).choose (m + 1 - 1)) ^ 2 := by
    intro j _
    rw [← Finset.sum_add_distrib]; exact perj_test m j
  rw [Finset.sum_congr rfl hG]
  symm
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

end A177316Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a177316.main := by
  intro n
  rw [A177316Sol.bridge, A177316Sol.target_reflect]
  exact A177316Sol.core n
