import OMAStatements.S_oeis_a253507
import Mathlib

/-!
# Proof of the formulas of OEIS A253507

Reading the array row by row, it is a word of row codes (Fin 2^7, bit j = column j) in which every
window of 2, 3 and 4 consecutive rows satisfies a local condition (`C2`, `C3`, `C4`, all decidable on
codes). The continuation counts `G m a b c` (valid words of length m + 3 that begin with a, b, c)
satisfy a three-row transfer recursion. The certificate lists the 884 valid triples of rows with
a class each (21 classes, a lumping of the transfer recursion); the kernel checks that the triples are
exactly the valid ones and that the sorted classes of the valid successors of every triple are the
successor list of its class. Then a(m + 1) is a fixed linear combination of the class vectors, which
are annihilated by (E - 1)^5 from m = 11 on; with the first 16 values computed by the kernel this
gives the polynomial for n > 8, and the recurrence and the generating function follow.
-/

namespace OMA.P_oeis_a253507
open Finset Classical

/-! ## Words of row codes with conditions on windows of 2, 3 and 4 consecutive rows -/

/-- The code at position `i` of a word, or 0 outside it. -/
def gv {k N : ℕ} (y : Fin k → Fin N) (i : ℕ) : ℕ := if h : i < k then (y ⟨i, h⟩ : ℕ) else 0

theorem gv_cons_zero {k N : ℕ} (a : Fin N) (z : Fin k → Fin N) :
    gv (Fin.cons a z : Fin (k + 1) → Fin N) 0 = a := by simp [gv]

theorem gv_cons_succ {k N : ℕ} (a : Fin N) (z : Fin k → Fin N) (i : ℕ) :
    gv (Fin.cons a z : Fin (k + 1) → Fin N) (i + 1) = gv z i := by
  unfold gv
  by_cases h : i < k
  · rw [dif_pos (by omega), dif_pos h]
    have : (⟨i + 1, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨i, h⟩ := rfl
    rw [this, Fin.cons_succ]
  · rw [dif_neg (by omega), dif_neg h]

theorem gv_c1 {k N : ℕ} (a : Fin N) (z : Fin k → Fin N) :
    gv (Fin.cons a z : Fin (k + 1) → Fin N) 1 = gv z 0 := gv_cons_succ a z 0

theorem gv_c2 {k N : ℕ} (a : Fin N) (z : Fin k → Fin N) :
    gv (Fin.cons a z : Fin (k + 1) → Fin N) 2 = gv z 1 := gv_cons_succ a z 1

theorem gv_c3 {k N : ℕ} (a : Fin N) (z : Fin k → Fin N) :
    gv (Fin.cons a z : Fin (k + 1) → Fin N) 3 = gv z 2 := gv_cons_succ a z 2

section Words

variable (N : ℕ) (A2 : ℕ → ℕ → Bool) (A3 : ℕ → ℕ → ℕ → Bool) (A4 : ℕ → ℕ → ℕ → ℕ → Bool)

/-- Every window of 2, 3 and 4 consecutive codes satisfies `A2`, `A3` and `A4`. -/
def Valid {L : ℕ} (y : Fin L → Fin N) : Prop :=
  ∀ i, i < L → (i + 2 ≤ L → A2 (gv y i) (gv y (i + 1)) = true) ∧
    (i + 3 ≤ L → A3 (gv y i) (gv y (i + 1)) (gv y (i + 2)) = true) ∧
    (i + 4 ≤ L → A4 (gv y i) (gv y (i + 1)) (gv y (i + 2)) (gv y (i + 3)) = true)

theorem valid_cons {k : ℕ} (a : Fin N) (z : Fin (k + 3) → Fin N) :
    Valid N A2 A3 A4 (Fin.cons a z : Fin (k + 3 + 1) → Fin N) ↔
      (A2 a (gv z 0) = true ∧ A3 a (gv z 0) (gv z 1) = true ∧
        A4 a (gv z 0) (gv z 1) (gv z 2) = true) ∧ Valid N A2 A3 A4 z := by
  unfold Valid
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, fun i hi => ?_⟩
    · have := (h 0 (by omega)).1 (by omega)
      rwa [gv_cons_zero, gv_cons_succ] at this
    · have := (h 0 (by omega)).2.1 (by omega)
      rwa [gv_cons_zero, gv_cons_succ, gv_cons_succ] at this
    · have := (h 0 (by omega)).2.2 (by omega)
      rwa [gv_cons_zero, gv_cons_succ, gv_cons_succ, gv_cons_succ] at this
    · have h' := h (i + 1) (by omega)
      rw [gv_cons_succ, gv_cons_succ, gv_cons_succ, gv_cons_succ] at h'
      exact ⟨fun hh => h'.1 (by omega), fun hh => h'.2.1 (by omega), fun hh => h'.2.2 (by omega)⟩
  · rintro ⟨⟨h2, h3, h4⟩, h⟩ i hi
    rcases i with _ | i
    · rw [gv_cons_zero, gv_cons_succ, gv_cons_succ, gv_cons_succ]
      exact ⟨fun _ => h2, fun _ => h3, fun _ => h4⟩
    · rw [gv_cons_succ, gv_cons_succ, gv_cons_succ, gv_cons_succ]
      by_cases hk : i < k + 3
      · have h' := h i hk
        exact ⟨fun hh => h'.1 (by omega), fun hh => h'.2.1 (by omega), fun hh => h'.2.2 (by omega)⟩
      · exact ⟨fun hh => absurd hh (by omega), fun hh => absurd hh (by omega),
          fun hh => absurd hh (by omega)⟩

theorem valid_three (a b c : Fin N) (z : Fin 0 → Fin N) :
    Valid N A2 A3 A4 (Fin.cons a (Fin.cons b (Fin.cons c z)) : Fin (0 + 1 + 1 + 1) → Fin N) ↔
      (A2 a b = true ∧ A2 b c = true) ∧ A3 a b c = true := by
  unfold Valid
  constructor
  · intro h
    have e1 := (h 0 (by omega)).1 (by omega)
    have e2 := (h 1 (by omega)).1 (by omega)
    have e3 := (h 0 (by omega)).2.1 (by omega)
    simp only [Nat.zero_add, Nat.reduceAdd, gv_cons_zero, gv_c1, gv_c2, gv_c3] at e1 e2 e3
    exact ⟨⟨e1, e2⟩, e3⟩
  · rintro ⟨⟨h2, h2'⟩, h3⟩ i hi
    rcases i with _ | _ | i
    · refine ⟨fun _ => ?_, fun _ => ?_, fun hh => absurd hh (by omega)⟩
      · simp only [Nat.zero_add, Nat.reduceAdd, gv_cons_zero, gv_c1, gv_c2, gv_c3]; exact h2
      · simp only [Nat.zero_add, Nat.reduceAdd, gv_cons_zero, gv_c1, gv_c2, gv_c3]; exact h3
    · refine ⟨fun _ => ?_, fun hh => absurd hh (by omega), fun hh => absurd hh (by omega)⟩
      simp only [Nat.zero_add, Nat.reduceAdd, gv_cons_zero, gv_c1, gv_c2, gv_c3]; exact h2'
    · exact ⟨fun hh => absurd hh (by omega), fun hh => absurd hh (by omega),
        fun hh => absurd hh (by omega)⟩

/-- Continuations: the number of valid words of length `m + 3` beginning with the codes `a b c`. -/
def G : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, b, c => if (A2 a b && A2 b c && A3 a b c) = true then 1 else 0
  | m + 1, a, b, c => if (A2 a b && A3 a b c) = true then
      ∑ d : Fin N, (if A4 a b c d = true then G m b c d else 0) else 0

theorem sum_cons {k : ℕ} (f : (Fin (k + 1) → Fin N) → ℕ) :
    ∑ y, f y = ∑ c : Fin N, ∑ z : Fin k → Fin N, f (Fin.cons c z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin N)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem E_eq (m : ℕ) : ∀ a b c : Fin N,
    (∑ z : Fin m → Fin N, if Valid N A2 A3 A4 (Fin.cons a (Fin.cons b (Fin.cons c z))) then 1 else 0) =
      G N A2 A3 A4 m a b c := by
  induction m with
  | zero =>
    intro a b c
    rw [Fintype.sum_unique, G]
    by_cases hh : (A2 a b && A2 b c && A3 a b c) = true
    · rw [if_pos hh, if_pos ((valid_three N A2 A3 A4 a b c _).2 (by simpa using hh))]
    · rw [if_neg hh, if_neg (fun hv => hh (by simpa using (valid_three N A2 A3 A4 a b c _).1 hv))]
  | succ m ih =>
    intro a b c
    rw [sum_cons]
    have step : ∀ (d : Fin N) (z : Fin m → Fin N),
        (if Valid N A2 A3 A4 (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d z)))) then 1 else 0) =
          if (A2 a b && A3 a b c && A4 a b c d) = true then
            (if Valid N A2 A3 A4 (Fin.cons b (Fin.cons c (Fin.cons d z))) then 1 else 0) else 0 := by
      intro d z
      rw [valid_cons]
      simp only [gv_cons_zero, gv_c1, gv_c2, Bool.and_eq_true]
      by_cases hp : (A2 a b = true ∧ A3 a b c = true) ∧ A4 a b c d = true
      · rw [if_pos hp]
        have hp' : A2 (↑a) (↑b) = true ∧ A3 ↑a ↑b ↑c = true ∧ A4 ↑a ↑b ↑c ↑d = true :=
          ⟨hp.1.1, hp.1.2, hp.2⟩
        simp only [hp', true_and]
      · rw [if_neg hp]
        have hp' : ¬ (A2 (↑a) (↑b) = true ∧ A3 ↑a ↑b ↑c = true ∧ A4 ↑a ↑b ↑c ↑d = true) :=
          fun h => hp ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        simp only [hp', false_and, if_false]
    simp only [step]
    rw [G]
    by_cases h23 : (A2 a b && A3 a b c) = true
    · rw [if_pos h23]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h4 : A4 a b c d = true
      · have : (A2 a b && A3 a b c && A4 a b c d) = true := by rw [h23, h4]; rfl
        simp only [if_pos this, if_pos h4]
        exact ih b c d
      · have : ¬ (A2 a b && A3 a b c && A4 a b c d) = true := by
          intro h; exact h4 (by simp only [Bool.and_eq_true] at h; exact h.2)
        simp only [if_neg this, if_neg h4, Finset.sum_const_zero]
    · rw [if_neg h23]
      apply Finset.sum_eq_zero
      intro d _
      have : ¬ (A2 a b && A3 a b c && A4 a b c d) = true := by
        intro h; exact h23 (by simp only [Bool.and_eq_true] at h ⊢; exact h.1)
      simp only [if_neg this, Finset.sum_const_zero]

theorem tot_eq (m : ℕ) : (∑ y : Fin (m + 3) → Fin N, if Valid N A2 A3 A4 y then 1 else 0) =
    ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, G N A2 A3 A4 m a b c := by
  rw [sum_cons]; refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sum_cons]; refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [sum_cons]; refine Finset.sum_congr rfl (fun c _ => ?_)
  exact E_eq N A2 A3 A4 m a b c

theorem G_invalid (m : ℕ) : ∀ a b c : ℕ, (A2 a b && A2 b c && A3 a b c) = false →
    G N A2 A3 A4 m a b c = 0 := by
  induction m with
  | zero => intro a b c h; simp [G, h]
  | succ m ih =>
    intro a b c h
    rw [G]
    split_ifs with h1
    · apply Finset.sum_eq_zero
      intro d _
      have hbc : A2 b c = false := by
        revert h h1
        generalize A2 a b = p; generalize A2 b c = q; generalize A3 a b c = r
        cases p <;> cases q <;> cases r <;> simp
      split_ifs
      · exact ih b c d (by simp [hbc])
      · rfl
    · rfl

/-! ## The certificate: valid triples with lumped classes -/

variable (VTC : List (ℕ × ℕ × ℕ × ℕ)) (RR : List (List ℕ))

/-- The valid triples of codes, in lexicographic order. -/
def enumVT : List (ℕ × ℕ × ℕ) :=
  (List.range N).flatMap fun a => ((List.range N).filter (fun b => A2 a b)).flatMap fun b =>
    ((List.range N).filter (fun c => A2 b c && A3 a b c)).map fun c => (a, b, c)

theorem mem_enumVT (a b c : ℕ) : (a, b, c) ∈ enumVT N A2 A3 ↔
    a < N ∧ b < N ∧ c < N ∧ (A2 a b && A2 b c && A3 a b c) = true := by
  unfold enumVT
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map, Prod.mk.injEq,
    Bool.and_eq_true]
  constructor
  · rintro ⟨a', ha, b', ⟨hb, h2⟩, c', ⟨hc, h2', h3⟩, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc, ⟨h2, h2'⟩, h3⟩
  · rintro ⟨ha, hb, hc, ⟨h2, h2'⟩, h3⟩
    exact ⟨a, ha, b, ⟨hb, h2⟩, c, ⟨hc, h2', h3⟩, rfl, rfl, rfl⟩

/-- The class of a triple, read from the certificate. -/
def clOf (b c d : ℕ) : ℕ :=
  match VTC.find? (fun t => t.1 == b && t.2.1 == c && t.2.2.1 == d) with
  | some t => t.2.2.2
  | none => 0

/-- The sorted classes of the valid successors of a triple. -/
def succCls (a b c : ℕ) : List ℕ :=
  (((List.range N).filter (fun d => A4 a b c d && A2 c d && A3 b c d)).map (clOf VTC b c)).insertionSort
    (· ≤ ·)

def step (v : List ℕ) : List ℕ := RR.map (fun r => (r.map (fun e => v.getD e 0)).sum)

def gvec : ℕ → List ℕ
  | 0 => RR.map (fun _ => 1)
  | m + 1 => step RR (gvec m)

def g (m k : ℕ) : ℕ := (gvec RR m).getD k 0

theorem g_succ (m k : ℕ) : g RR (m + 1) k = ((RR.getD k []).map (g RR m)).sum := by
  simp only [g, gvec, step]
  by_cases hk : k < RR.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getD_eq_getElem _ _ hk]
    rfl
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    rfl

theorem g_zero (k : ℕ) (hk : k < RR.length) : g RR 0 k = 1 := by
  simp only [g, gvec]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

theorem sum_fin_list (n : ℕ) (f : ℕ → ℕ) : (∑ c : Fin n, f c) = ((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem sum_filter_map (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    ((l.filter p).map f).sum = (l.map (fun c => if p c = true then f c else 0)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : p x = true
    · simp [h, ih]
    · simp [h, ih]

theorem sum_flatMap {α β : Type} (l : List α) (f : α → List β) (h : β → ℕ) :
    ((l.flatMap f).map h).sum = (l.map (fun a => ((f a).map h).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem G_eq_g
    (hK1 : enumVT N A2 A3 = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)))
    (hK2 : VTC.all (fun t => succCls N A2 A3 A4 VTC t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) = true)
    (hK3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true) (m : ℕ) :
    ∀ t ∈ VTC, G N A2 A3 A4 m t.1 t.2.1 t.2.2.1 = g RR m t.2.2.2 := by
  have hval : ∀ t ∈ VTC, t.1 < N ∧ t.2.1 < N ∧ t.2.2.1 < N ∧
      (A2 t.1 t.2.1 && A2 t.2.1 t.2.2.1 && A3 t.1 t.2.1 t.2.2.1) = true := by
    intro t ht
    have : (t.1, t.2.1, t.2.2.1) ∈ enumVT N A2 A3 := by
      rw [hK1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    exact (mem_enumVT N A2 A3 _ _ _).1 this
  have hcl : ∀ b c d : ℕ, (b, c, d) ∈ enumVT N A2 A3 →
      ∃ t ∈ VTC, t.1 = b ∧ t.2.1 = c ∧ t.2.2.1 = d ∧ clOf VTC b c d = t.2.2.2 := by
    intro b c d h
    rw [hK1] at h
    obtain ⟨t0, ht0, he⟩ := List.mem_map.1 h
    have hs : (VTC.find? (fun t => t.1 == b && t.2.1 == c && t.2.2.1 == d)).isSome := by
      rw [List.find?_isSome]
      refine ⟨t0, ht0, ?_⟩
      simp only [Prod.mk.injEq] at he
      simp [he.1, he.2.1, he.2.2]
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    have hmem := List.mem_of_find?_eq_some ht
    have hp := List.find?_some ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨t, hmem, hp.1.1, hp.1.2, hp.2, ?_⟩
    unfold clOf
    rw [ht]
  induction m with
  | zero =>
    intro t ht
    obtain ⟨_, _, _, hv⟩ := hval t ht
    rw [G, if_pos hv, g_zero RR _ (by
      have := List.all_eq_true.1 hK3 t ht
      simpa using this)]
  | succ m ih =>
    intro t ht
    obtain ⟨a, b, c, k⟩ := t
    obtain ⟨ha, hb, hc, hv⟩ := hval _ ht
    simp only at ha hb hc hv ⊢
    have hab : (A2 a b && A3 a b c) = true := by
      revert hv
      generalize A2 a b = p; generalize A2 b c = q; generalize A3 a b c = r
      cases p <;> cases q <;> cases r <;> simp
    have hbc : A2 b c = true := by
      revert hv
      generalize A2 a b = p; generalize A2 b c = q; generalize A3 a b c = r
      cases p <;> cases q <;> cases r <;> simp
    have h2 := List.all_eq_true.1 hK2 _ ht
    simp only [beq_iff_eq] at h2
    rw [G, if_pos hab, g_succ, ← h2]
    unfold succCls
    rw [((List.perm_insertionSort _ _).map _).sum_eq, List.map_map, sum_filter_map]
    have hterm : ∀ d : Fin N, (if A4 a b c d = true then G N A2 A3 A4 m b c d else 0) =
        (fun d : ℕ => if (A4 a b c d && A2 c d && A3 b c d) = true then
          (g RR m ∘ clOf VTC b c) d else 0) d := by
      intro d
      by_cases h4 : A4 a b c d = true
      · by_cases hd : (A2 c d && A3 b c d) = true
        · have hm : (b, c, (d : ℕ)) ∈ enumVT N A2 A3 := by
            rw [mem_enumVT]
            refine ⟨hb, hc, d.isLt, ?_⟩
            rw [hbc, Bool.true_and]; exact hd
          obtain ⟨t', ht', e1, e2, e3, e4⟩ := hcl b c d hm
          have hi := ih t' ht'
          rw [e1, e2, e3] at hi
          have : (A4 a b c d && A2 c d && A3 b c d) = true := by
            rw [h4, Bool.true_and]; exact hd
          simp only [if_pos h4, if_pos this, Function.comp_apply, e4, hi]
        · have hz : G N A2 A3 A4 m b c d = 0 := G_invalid N A2 A3 A4 m b c d (by
            rw [hbc, Bool.true_and]; simpa using hd)
          have : ¬ (A4 a b c d && A2 c d && A3 b c d) = true := by
            rw [h4, Bool.true_and]; exact hd
          simp only [if_pos h4, hz, if_neg this]
      · have : ¬ (A4 a b c d && A2 c d && A3 b c d) = true := by
          intro h; exact h4 (by simp only [Bool.and_eq_true] at h; exact h.1.1)
        simp only [if_neg h4, if_neg this]
    rw [Finset.sum_congr rfl (fun d _ => hterm d)]
    exact sum_fin_list N (fun d => if (A4 a b c d && A2 c d && A3 b c d) = true then
      (g RR m ∘ clOf VTC b c) d else 0)

theorem tot_cert
    (hK1 : enumVT N A2 A3 = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)))
    (hK2 : VTC.all (fun t => succCls N A2 A3 A4 VTC t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) = true)
    (hK3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true) (m : ℕ) :
    (∑ y : Fin (m + 3) → Fin N, if Valid N A2 A3 A4 y then 1 else 0) =
      ((VTC.map (fun t => t.2.2.2)).map (g RR m)).sum := by
  rw [tot_eq]
  have hG := G_eq_g N A2 A3 A4 VTC RR hK1 hK2 hK3 m
  -- every term outside the valid triples vanishes
  have hinner : ∀ a b : ℕ, (∑ c : Fin N, G N A2 A3 A4 m a b c) =
      (((List.range N).filter (fun c => A2 a b && A2 b c && A3 a b c)).map
        (fun c => G N A2 A3 A4 m a b c)).sum := by
    intro a b
    rw [sum_fin_list N (fun c => G N A2 A3 A4 m a b c), sum_filter_map]
    congr 1
    apply List.map_congr_left
    intro c _
    try dsimp only
    split_ifs with h
    · rfl
    · exact G_invalid N A2 A3 A4 m a b c (by simpa using h)
  have hsum : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, G N A2 A3 A4 m a b c) =
      ((enumVT N A2 A3).map (fun t => G N A2 A3 A4 m t.1 t.2.1 t.2.2)).sum := by
    unfold enumVT
    rw [sum_flatMap, sum_fin_list N (fun a => ∑ b : Fin N, ∑ c : Fin N, G N A2 A3 A4 m a b c)]
    congr 1
    apply List.map_congr_left
    intro a _
    try dsimp only
    rw [sum_flatMap, sum_fin_list N (fun b => ∑ c : Fin N, G N A2 A3 A4 m a b c), sum_filter_map]
    congr 1
    apply List.map_congr_left
    intro b _
    try dsimp only
    rw [hinner a b, List.map_map]
    by_cases h2 : A2 a b = true
    · rw [if_pos h2]
      simp only [h2, Bool.true_and]
      rfl
    · rw [if_neg h2]
      have : ∀ c, (A2 a b && A2 b c && A3 a b c) = false := by
        intro c; simp [h2]
      simp [this]
  rw [hsum, hK1, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact hG t ht

end Words

/-! ## The arrays as words of row codes -/

def bt (r j : ℕ) : ℕ := r / 2 ^ j % 2

def M2 (r0 r1 j : ℕ) : ℕ := max (bt r0 j) (bt r1 (j + 1))
def m2 (r0 r1 j : ℕ) : ℕ := min (bt r0 (j + 1)) (bt r1 j)
def M3 (r0 r1 r2 j : ℕ) : ℕ := max (max (bt r0 j) (bt r1 (j + 1))) (bt r2 (j + 2))
def m3 (r0 r1 r2 j : ℕ) : ℕ := min (min (bt r0 (j + 2)) (bt r1 (j + 1))) (bt r2 j)

def C2 (W : ℕ) (a b : ℕ) : Bool := (List.range (W - 2)).all fun j =>
  Nat.ble (M2 a b j + m2 a b (j + 1)) (M2 a b (j + 1) + m2 a b j)

def C3 (W : ℕ) (a b c : ℕ) : Bool := (List.range (W - 1)).all (fun j =>
  Nat.ble (M2 a b j + m2 b c j) (M2 b c j + m2 a b j)) && (List.range (W - 3)).all (fun j =>
  Nat.ble (M3 a b c j + m3 a b c (j + 1)) (M3 a b c (j + 1) + m3 a b c j))

def C4 (W : ℕ) (a b c d : ℕ) : Bool := (List.range (W - 2)).all fun j =>
  Nat.ble (M3 a b c j + m3 b c d j) (M3 b c d j + m3 a b c j)

def getG (W R : ℕ) (x : Fin R → Fin W → Fin 2) (r c : ℕ) : ℤ :=
  if h : r < R ∧ c < W then ((x ⟨r, h.1⟩ ⟨c, h.2⟩).val : ℤ) else 0

def f2G (W R : ℕ) (x : Fin R → Fin W → Fin 2) (i j : ℕ) : ℤ :=
  max (getG W R x i j) (getG W R x (i + 1) (j + 1)) - min (getG W R x i (j + 1)) (getG W R x (i + 1) j)

def f3G (W R : ℕ) (x : Fin R → Fin W → Fin 2) (i j : ℕ) : ℤ :=
  max (max (getG W R x i j) (getG W R x (i + 1) (j + 1))) (getG W R x (i + 2) (j + 2)) -
    min (min (getG W R x i (j + 2)) (getG W R x (i + 1) (j + 1))) (getG W R x (i + 2) j)

def goodG (W R : ℕ) (x : Fin R → Fin W → Fin 2) : Prop :=
  (∀ i j : ℕ, i + 2 ≤ R → j + 2 ≤ W →
      (j + 3 ≤ W → f2G W R x i j ≤ f2G W R x i (j + 1)) ∧ (i + 3 ≤ R → f2G W R x i j ≤ f2G W R x (i + 1) j)) ∧
    (∀ i j : ℕ, i + 3 ≤ R → j + 3 ≤ W →
      (j + 4 ≤ W → f3G W R x i j ≤ f3G W R x i (j + 1)) ∧ (i + 4 ≤ R → f3G W R x i j ≤ f3G W R x (i + 1) j))

def enc (W R : ℕ) (x : Fin R → Fin W → Fin 2) : Fin R → Fin (2 ^ W) := fun i => finFunctionFinEquiv (x i)

theorem get_eq (W R : ℕ) (x : Fin R → Fin W → Fin 2) (r c : ℕ) (hr : r < R) (hc : c < W) :
    getG W R x r c = (bt (gv (enc W R x) r) c : ℤ) := by
  unfold getG gv bt enc
  rw [dif_pos ⟨hr, hc⟩, dif_pos hr]
  have h : ((x ⟨r, hr⟩ ⟨c, hc⟩ : ℕ)) = (finFunctionFinEquiv (x ⟨r, hr⟩) : ℕ) / 2 ^ c % 2 := by
    have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv (x ⟨r, hr⟩)) ⟨c, hc⟩
    rw [Equiv.symm_apply_apply] at this
    exact this
  exact_mod_cast h

theorem f2_eq (W R : ℕ) (x : Fin R → Fin W → Fin 2) (i j : ℕ) (hi : i + 2 ≤ R) (hj : j + 2 ≤ W) :
    f2G W R x i j = (M2 (gv (enc W R x) i) (gv (enc W R x) (i + 1)) j : ℤ) -
      (m2 (gv (enc W R x) i) (gv (enc W R x) (i + 1)) j : ℤ) := by
  unfold f2G M2 m2
  rw [get_eq W R x i j (by omega) (by omega), get_eq W R x (i + 1) (j + 1) (by omega) (by omega),
    get_eq W R x i (j + 1) (by omega) (by omega), get_eq W R x (i + 1) j (by omega) (by omega)]
  simp only [Nat.cast_max, Nat.cast_min]

theorem f3_eq (W R : ℕ) (x : Fin R → Fin W → Fin 2) (i j : ℕ) (hi : i + 3 ≤ R) (hj : j + 3 ≤ W) :
    f3G W R x i j = (M3 (gv (enc W R x) i) (gv (enc W R x) (i + 1)) (gv (enc W R x) (i + 2)) j : ℤ) -
      (m3 (gv (enc W R x) i) (gv (enc W R x) (i + 1)) (gv (enc W R x) (i + 2)) j : ℤ) := by
  unfold f3G M3 m3
  rw [get_eq W R x i j (by omega) (by omega), get_eq W R x (i + 1) (j + 1) (by omega) (by omega),
    get_eq W R x (i + 2) (j + 2) (by omega) (by omega), get_eq W R x i (j + 2) (by omega) (by omega),
    get_eq W R x (i + 2) j (by omega) (by omega)]
  simp only [Nat.cast_max, Nat.cast_min]

theorem good_iff (W R : ℕ) (x : Fin R → Fin W → Fin 2) :
    goodG W R x ↔ Valid (2 ^ W) (C2 W) (C3 W) (C4 W) (enc W R x) := by
  unfold goodG Valid C2 C3 C4
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq]
  constructor
  · rintro ⟨h2, h3⟩ i _
    refine ⟨fun hR j hj => ?_, fun hR => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun hR j hj => ?_⟩
    · have := (h2 i j hR (by omega)).1 (by omega)
      rw [f2_eq W R x i j (by omega) (by omega), f2_eq W R x i (j + 1) (by omega) (by omega)] at this
      omega
    · have := (h2 i j (by omega) (by omega)).2 hR
      rw [f2_eq W R x i j (by omega) (by omega), f2_eq W R x (i + 1) j (by omega) (by omega)] at this
      simp only [Nat.add_assoc, Nat.reduceAdd] at this
      omega
    · have := (h3 i j hR (by omega)).1 (by omega)
      rw [f3_eq W R x i j (by omega) (by omega), f3_eq W R x i (j + 1) (by omega) (by omega)] at this
      omega
    · have := (h3 i j (by omega) (by omega)).2 hR
      rw [f3_eq W R x i j (by omega) (by omega), f3_eq W R x (i + 1) j (by omega) (by omega)] at this
      simp only [Nat.add_assoc, Nat.reduceAdd] at this
      omega
  · intro h
    refine ⟨fun i j hR hW => ⟨fun hW' => ?_, fun hR' => ?_⟩, fun i j hR hW => ⟨fun hW' => ?_, fun hR' => ?_⟩⟩
    · have := (h i (by omega)).1 hR j (by omega)
      rw [f2_eq W R x i j (by omega) (by omega), f2_eq W R x i (j + 1) (by omega) (by omega)]
      omega
    · have := ((h i (by omega)).2.1 hR').1 j (by omega)
      rw [f2_eq W R x i j (by omega) (by omega), f2_eq W R x (i + 1) j (by omega) (by omega)]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega
    · have := ((h i (by omega)).2.1 hR).2 j (by omega)
      rw [f3_eq W R x i j (by omega) (by omega), f3_eq W R x i (j + 1) (by omega) (by omega)]
      omega
    · have := (h i (by omega)).2.2 hR' j (by omega)
      rw [f3_eq W R x i j (by omega) (by omega), f3_eq W R x (i + 1) j (by omega) (by omega)]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega

theorem count_eq (W R : ℕ) : Set.ncard {x : Fin R → Fin W → Fin 2 | goodG W R x} =
    ∑ y : Fin R → Fin (2 ^ W), if Valid (2 ^ W) (C2 W) (C3 W) (C4 W) y then 1 else 0 := by
  have hs : {x : Fin R → Fin W → Fin 2 | goodG W R x} =
      ↑(Finset.univ.filter (fun x : Fin R → Fin W → Fin 2 => goodG W R x)) := by
    ext x; simp
  rw [hs, Set.ncard_coe_finset, Finset.card_filter]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv) _ _ (fun x => ?_)
  have : (Equiv.arrowCongr (Equiv.refl (Fin R)) finFunctionFinEquiv) x = enc W R x := rfl
  rw [this]
  simp only [good_iff]

/-! ## The certificate -/
def V0 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (0, 0, 1, 1), (0, 0, 64, 2), (0, 0, 65, 3), (0, 0, 96, 3), (0, 0, 97, 3), (0, 0, 112, 3), (0, 0, 113, 3), (0, 0, 120, 3), (0, 0, 121, 3), (0, 0, 124, 3), (0, 0, 125, 3), (0, 0, 126, 3), (0, 0, 127, 2), (0, 1, 124, 3), (0, 1, 125, 3), (0, 1, 126, 3), (0, 1, 127, 2), (0, 64, 64, 2), (0, 64, 65, 3), (0, 127, 0, 2), (0, 127, 64, 3), (1, 127, 0, 2), (1, 127, 64, 3), (2, 127, 0, 2), (2, 127, 1, 1), (2, 127, 64, 3), (2, 127, 65, 3), (3, 127, 0, 2), (3, 127, 1, 1), (3, 127, 64, 3), (3, 127, 65, 3), (6, 127, 0, 2), (6, 127, 1, 1), (6, 127, 3, 4), (6, 127, 64, 3), (6, 127, 65, 3), (6, 127, 67, 3), (7, 127, 0, 2), (7, 127, 1, 1), (7, 127, 3, 4), (7, 127, 64, 3), (7, 127, 65, 3), (7, 127, 67, 3), (14, 127, 0, 2), (14, 127, 1, 1), (14, 127, 3, 4), (14, 127, 7, 5), (14, 127, 64, 3), (14, 127, 65, 3), (14, 127, 67, 3), (14, 127, 71, 3), (15, 127, 0, 2), (15, 127, 1, 1), (15, 127, 3, 4), (15, 127, 7, 5), (15, 127, 64, 3), (15, 127, 65, 3), (15, 127, 67, 3), (15, 127, 71, 3), (16, 80, 80, 2), (16, 80, 81, 3), (20, 84, 84, 6), (20, 84, 85, 2), (20, 85, 84, 3), (20, 85, 85, 2), (21, 85, 84, 3), (21, 85, 85, 2), (22, 84, 84, 6), (22, 84, 85, 2), (22, 85, 84, 3), (22, 85, 85, 2), (22, 87, 80, 3), (22, 87, 81, 3), (22, 87, 83, 3), (22, 87, 84, 3), (22, 87, 85, 2), (22, 87, 87, 7), (23, 85, 84, 3), (23, 85, 85, 2), (23, 87, 80, 3), (23, 87, 81, 3), (23, 87, 83, 3), (23, 87, 84, 3), (23, 87, 85, 2), (23, 87, 87, 7), (24, 80, 80, 2), (24, 80, 81, 3), (30, 87, 80, 3), (30, 87, 81, 3), (30, 87, 83, 3), (30, 87, 84, 3), (30, 87, 85, 2), (30, 87, 87, 7), (30, 95, 64, 3), (30, 95, 65, 3), (30, 95, 67, 3), (30, 95, 71, 3), (30, 95, 79, 3), (30, 95, 80, 3), (30, 95, 81, 3), (30, 95, 83, 3), (30, 95, 87, 7), (30, 95, 95, 8), (30, 127, 0, 2), (30, 127, 1, 1), (30, 127, 3, 4), (30, 127, 7, 5), (30, 127, 15, 9), (30, 127, 64, 3), (30, 127, 65, 3), (30, 127, 67, 3), (30, 127, 71, 3), (30, 127, 79, 3), (31, 87, 80, 3), (31, 87, 81, 3), (31, 87, 83, 3), (31, 87, 84, 3), (31, 87, 85, 2), (31, 87, 87, 7)]
def V1 : List (ℕ × ℕ × ℕ × ℕ) := [(31, 95, 64, 3), (31, 95, 65, 3), (31, 95, 67, 3), (31, 95, 71, 3), (31, 95, 79, 3), (31, 95, 80, 3), (31, 95, 81, 3), (31, 95, 83, 3), (31, 95, 87, 7), (31, 95, 95, 8), (31, 127, 0, 2), (31, 127, 1, 1), (31, 127, 3, 4), (31, 127, 7, 5), (31, 127, 15, 9), (31, 127, 64, 3), (31, 127, 65, 3), (31, 127, 67, 3), (31, 127, 71, 3), (31, 127, 79, 3), (32, 0, 64, 2), (32, 0, 65, 3), (32, 0, 96, 3), (32, 0, 97, 3), (32, 0, 112, 3), (32, 0, 113, 3), (32, 0, 120, 3), (32, 0, 121, 3), (32, 0, 124, 3), (32, 0, 125, 3), (32, 0, 126, 3), (32, 0, 127, 2), (32, 1, 124, 3), (32, 1, 125, 3), (32, 1, 126, 3), (32, 1, 127, 2), (32, 32, 32, 10), (32, 32, 33, 3), (32, 32, 96, 3), (32, 32, 97, 3), (32, 64, 64, 2), (32, 64, 65, 3), (40, 40, 40, 10), (40, 40, 41, 3), (40, 40, 104, 3), (40, 40, 105, 3), (42, 42, 42, 2), (42, 42, 106, 3), (42, 43, 40, 3), (42, 43, 41, 3), (42, 43, 42, 2), (42, 43, 43, 11), (42, 43, 104, 3), (42, 43, 105, 3), (42, 43, 106, 3), (42, 43, 107, 3), (43, 42, 42, 2), (43, 42, 106, 3), (43, 43, 40, 3), (43, 43, 41, 3), (43, 43, 42, 2), (43, 43, 43, 11), (43, 43, 104, 3), (43, 43, 105, 3), (43, 43, 106, 3), (43, 43, 107, 3), (44, 40, 40, 10), (44, 40, 41, 3), (44, 40, 104, 3), (44, 40, 105, 3), (46, 43, 40, 3), (46, 43, 41, 3), (46, 43, 42, 2), (46, 43, 43, 11), (46, 43, 104, 3), (46, 43, 105, 3), (46, 43, 106, 3), (46, 43, 107, 3), (46, 47, 32, 3), (46, 47, 33, 3), (46, 47, 35, 3), (46, 47, 39, 3), (46, 47, 40, 3), (46, 47, 41, 3), (46, 47, 43, 11), (46, 47, 47, 12), (46, 47, 96, 3), (46, 47, 97, 3), (46, 47, 99, 3), (46, 47, 103, 3), (46, 47, 104, 3), (46, 47, 105, 3), (46, 47, 107, 3), (46, 47, 111, 3), (47, 43, 40, 3), (47, 43, 41, 3), (47, 43, 42, 2), (47, 43, 43, 11), (47, 43, 104, 3), (47, 43, 105, 3), (47, 43, 106, 3), (47, 43, 107, 3), (47, 47, 32, 3), (47, 47, 33, 3), (47, 47, 35, 3), (47, 47, 39, 3), (47, 47, 40, 3), (47, 47, 41, 3), (47, 47, 43, 11), (47, 47, 47, 12), (47, 47, 96, 3), (47, 47, 97, 3), (47, 47, 99, 3), (47, 47, 103, 3), (47, 47, 104, 3), (47, 47, 105, 3), (47, 47, 107, 3), (47, 47, 111, 3), (48, 0, 96, 3), (48, 0, 97, 3)]
def V2 : List (ℕ × ℕ × ℕ × ℕ) := [(48, 0, 112, 3), (48, 0, 113, 3), (48, 0, 120, 3), (48, 0, 121, 3), (48, 0, 124, 3), (48, 0, 125, 3), (48, 0, 126, 3), (48, 0, 127, 2), (48, 1, 124, 3), (48, 1, 125, 3), (48, 1, 126, 3), (48, 1, 127, 2), (48, 32, 32, 10), (48, 32, 33, 3), (48, 32, 96, 3), (48, 32, 97, 3), (56, 0, 112, 3), (56, 0, 113, 3), (56, 0, 120, 3), (56, 0, 121, 3), (56, 0, 124, 3), (56, 0, 125, 3), (56, 0, 126, 3), (56, 0, 127, 2), (56, 1, 124, 3), (56, 1, 125, 3), (56, 1, 126, 3), (56, 1, 127, 2), (60, 0, 120, 3), (60, 0, 121, 3), (60, 0, 124, 3), (60, 0, 125, 3), (60, 0, 126, 3), (60, 0, 127, 2), (60, 1, 124, 3), (60, 1, 125, 3), (60, 1, 126, 3), (60, 1, 127, 2), (62, 0, 124, 3), (62, 0, 125, 3), (62, 0, 126, 3), (62, 0, 127, 2), (62, 1, 124, 3), (62, 1, 125, 3), (62, 1, 126, 3), (62, 1, 127, 2), (62, 3, 120, 3), (62, 3, 121, 3), (62, 3, 122, 3), (62, 3, 123, 3), (62, 3, 124, 3), (62, 3, 125, 3), (62, 3, 126, 3), (62, 3, 127, 13), (62, 7, 112, 3), (62, 7, 113, 3), (62, 7, 115, 3), (62, 7, 116, 3), (62, 7, 117, 3), (62, 7, 119, 3), (62, 7, 120, 3), (62, 7, 121, 3), (62, 7, 123, 3), (62, 7, 124, 3), (62, 7, 125, 3), (62, 7, 127, 14), (62, 15, 96, 3), (62, 15, 97, 3), (62, 15, 99, 3), (62, 15, 103, 3), (62, 15, 104, 3), (62, 15, 105, 3), (62, 15, 107, 3), (62, 15, 111, 3), (62, 15, 112, 3), (62, 15, 113, 3), (62, 15, 115, 3), (62, 15, 119, 3), (62, 15, 120, 3), (62, 15, 121, 3), (62, 15, 123, 3), (62, 15, 127, 15), (62, 31, 64, 3), (62, 31, 65, 3), (62, 31, 67, 3), (62, 31, 71, 3), (62, 31, 79, 3), (62, 31, 80, 3), (62, 31, 81, 3), (62, 31, 83, 3), (62, 31, 87, 7), (62, 31, 95, 8), (62, 31, 96, 3), (62, 31, 97, 3), (62, 31, 99, 3), (62, 31, 103, 3), (62, 31, 111, 3), (62, 31, 112, 3), (62, 31, 113, 3), (62, 31, 115, 3), (62, 31, 119, 3), (62, 31, 127, 16), (62, 47, 32, 3), (62, 47, 33, 3), (62, 47, 35, 3), (62, 47, 39, 3), (62, 47, 40, 3), (62, 47, 41, 3), (62, 47, 43, 11), (62, 47, 47, 12), (62, 47, 96, 3), (62, 47, 97, 3), (62, 47, 99, 3), (62, 47, 103, 3), (62, 47, 104, 3), (62, 47, 105, 3), (62, 47, 107, 3), (62, 47, 111, 3), (62, 63, 0, 2), (62, 63, 1, 1)]
def V3 : List (ℕ × ℕ × ℕ × ℕ) := [(62, 63, 3, 4), (62, 63, 7, 5), (62, 63, 15, 9), (62, 63, 31, 17), (62, 63, 32, 3), (62, 63, 33, 3), (62, 63, 35, 3), (62, 63, 39, 3), (62, 63, 47, 12), (62, 63, 63, 18), (62, 63, 64, 3), (62, 63, 65, 3), (62, 63, 67, 3), (62, 63, 71, 3), (62, 63, 79, 3), (62, 63, 95, 8), (62, 63, 96, 3), (62, 63, 97, 3), (62, 63, 99, 3), (62, 63, 103, 3), (62, 63, 111, 3), (62, 63, 127, 19), (62, 95, 64, 3), (62, 95, 65, 3), (62, 95, 67, 3), (62, 95, 71, 3), (62, 95, 79, 3), (62, 95, 80, 3), (62, 95, 81, 3), (62, 95, 83, 3), (62, 95, 87, 7), (62, 95, 95, 8), (62, 127, 0, 2), (62, 127, 1, 1), (62, 127, 3, 4), (62, 127, 7, 5), (62, 127, 15, 9), (62, 127, 31, 17), (62, 127, 64, 3), (62, 127, 65, 3), (62, 127, 67, 3), (62, 127, 71, 3), (62, 127, 79, 3), (62, 127, 95, 8), (63, 0, 126, 3), (63, 0, 127, 2), (63, 1, 124, 3), (63, 1, 125, 3), (63, 1, 126, 3), (63, 1, 127, 2), (63, 3, 120, 3), (63, 3, 121, 3), (63, 3, 122, 3), (63, 3, 123, 3), (63, 3, 124, 3), (63, 3, 125, 3), (63, 3, 126, 3), (63, 3, 127, 13), (63, 7, 112, 3), (63, 7, 113, 3), (63, 7, 115, 3), (63, 7, 116, 3), (63, 7, 117, 3), (63, 7, 119, 3), (63, 7, 120, 3), (63, 7, 121, 3), (63, 7, 123, 3), (63, 7, 124, 3), (63, 7, 125, 3), (63, 7, 127, 14), (63, 15, 96, 3), (63, 15, 97, 3), (63, 15, 99, 3), (63, 15, 103, 3), (63, 15, 104, 3), (63, 15, 105, 3), (63, 15, 107, 3), (63, 15, 111, 3), (63, 15, 112, 3), (63, 15, 113, 3), (63, 15, 115, 3), (63, 15, 119, 3), (63, 15, 120, 3), (63, 15, 121, 3), (63, 15, 123, 3), (63, 15, 127, 15), (63, 31, 64, 3), (63, 31, 65, 3), (63, 31, 67, 3), (63, 31, 71, 3), (63, 31, 79, 3), (63, 31, 80, 3), (63, 31, 81, 3), (63, 31, 83, 3), (63, 31, 87, 7), (63, 31, 95, 8), (63, 31, 96, 3), (63, 31, 97, 3), (63, 31, 99, 3), (63, 31, 103, 3), (63, 31, 111, 3), (63, 31, 112, 3), (63, 31, 113, 3), (63, 31, 115, 3), (63, 31, 119, 3), (63, 31, 127, 16), (63, 47, 32, 3), (63, 47, 33, 3), (63, 47, 35, 3), (63, 47, 39, 3), (63, 47, 40, 3), (63, 47, 41, 3), (63, 47, 43, 11), (63, 47, 47, 12), (63, 47, 96, 3), (63, 47, 97, 3), (63, 47, 99, 3), (63, 47, 103, 3), (63, 47, 104, 3), (63, 47, 105, 3)]
def V4 : List (ℕ × ℕ × ℕ × ℕ) := [(63, 47, 107, 3), (63, 47, 111, 3), (63, 63, 0, 2), (63, 63, 1, 1), (63, 63, 3, 4), (63, 63, 7, 5), (63, 63, 15, 9), (63, 63, 31, 17), (63, 63, 32, 3), (63, 63, 33, 3), (63, 63, 35, 3), (63, 63, 39, 3), (63, 63, 47, 12), (63, 63, 63, 18), (63, 63, 64, 3), (63, 63, 65, 3), (63, 63, 67, 3), (63, 63, 71, 3), (63, 63, 79, 3), (63, 63, 95, 8), (63, 63, 96, 3), (63, 63, 97, 3), (63, 63, 99, 3), (63, 63, 103, 3), (63, 63, 111, 3), (63, 63, 127, 19), (63, 95, 64, 3), (63, 95, 65, 3), (63, 95, 67, 3), (63, 95, 71, 3), (63, 95, 79, 3), (63, 95, 80, 3), (63, 95, 81, 3), (63, 95, 83, 3), (63, 95, 87, 7), (63, 95, 95, 8), (63, 127, 0, 2), (63, 127, 1, 1), (63, 127, 3, 4), (63, 127, 7, 5), (63, 127, 15, 9), (63, 127, 31, 17), (63, 127, 64, 3), (63, 127, 65, 3), (63, 127, 67, 3), (63, 127, 71, 3), (63, 127, 79, 3), (63, 127, 95, 8), (64, 0, 0, 0), (64, 0, 1, 1), (64, 0, 64, 2), (64, 0, 65, 3), (64, 0, 96, 3), (64, 0, 97, 3), (64, 0, 112, 3), (64, 0, 113, 3), (64, 0, 120, 3), (64, 0, 121, 3), (64, 0, 124, 3), (64, 0, 125, 3), (64, 0, 126, 3), (64, 0, 127, 2), (64, 1, 124, 3), (64, 1, 125, 3), (64, 1, 126, 3), (64, 1, 127, 2), (64, 64, 64, 2), (64, 64, 65, 3), (80, 80, 80, 2), (80, 80, 81, 3), (84, 84, 84, 6), (84, 84, 85, 2), (84, 85, 84, 3), (84, 85, 85, 2), (85, 85, 84, 3), (85, 85, 85, 2), (86, 84, 84, 6), (86, 84, 85, 2), (86, 85, 84, 3), (86, 85, 85, 2), (86, 87, 80, 3), (86, 87, 81, 3), (86, 87, 83, 3), (86, 87, 84, 3), (86, 87, 85, 2), (86, 87, 87, 7), (87, 85, 84, 3), (87, 85, 85, 2), (87, 87, 80, 3), (87, 87, 81, 3), (87, 87, 83, 3), (87, 87, 84, 3), (87, 87, 85, 2), (87, 87, 87, 7), (88, 80, 80, 2), (88, 80, 81, 3), (94, 87, 80, 3), (94, 87, 81, 3), (94, 87, 83, 3), (94, 87, 84, 3), (94, 87, 85, 2), (94, 87, 87, 7), (94, 95, 64, 3), (94, 95, 65, 3), (94, 95, 67, 3), (94, 95, 71, 3), (94, 95, 79, 3), (94, 95, 80, 3), (94, 95, 81, 3), (94, 95, 83, 3), (94, 95, 87, 7), (94, 95, 95, 8), (95, 87, 80, 3), (95, 87, 81, 3), (95, 87, 83, 3), (95, 87, 84, 3), (95, 87, 85, 2), (95, 87, 87, 7), (95, 95, 64, 3), (95, 95, 65, 3)]
def V5 : List (ℕ × ℕ × ℕ × ℕ) := [(95, 95, 67, 3), (95, 95, 71, 3), (95, 95, 79, 3), (95, 95, 80, 3), (95, 95, 81, 3), (95, 95, 83, 3), (95, 95, 87, 7), (95, 95, 95, 8), (96, 0, 64, 2), (96, 0, 65, 3), (96, 0, 96, 3), (96, 0, 97, 3), (96, 0, 112, 3), (96, 0, 113, 3), (96, 0, 120, 3), (96, 0, 121, 3), (96, 0, 124, 3), (96, 0, 125, 3), (96, 0, 126, 3), (96, 0, 127, 2), (96, 1, 124, 3), (96, 1, 125, 3), (96, 1, 126, 3), (96, 1, 127, 2), (96, 64, 64, 2), (96, 64, 65, 3), (112, 0, 96, 3), (112, 0, 97, 3), (112, 0, 112, 3), (112, 0, 113, 3), (112, 0, 120, 3), (112, 0, 121, 3), (112, 0, 124, 3), (112, 0, 125, 3), (112, 0, 126, 3), (112, 0, 127, 2), (112, 1, 124, 3), (112, 1, 125, 3), (112, 1, 126, 3), (112, 1, 127, 2), (120, 0, 112, 3), (120, 0, 113, 3), (120, 0, 120, 3), (120, 0, 121, 3), (120, 0, 124, 3), (120, 0, 125, 3), (120, 0, 126, 3), (120, 0, 127, 2), (120, 1, 124, 3), (120, 1, 125, 3), (120, 1, 126, 3), (120, 1, 127, 2), (124, 0, 120, 3), (124, 0, 121, 3), (124, 0, 124, 3), (124, 0, 125, 3), (124, 0, 126, 3), (124, 0, 127, 2), (124, 1, 124, 3), (124, 1, 125, 3), (124, 1, 126, 3), (124, 1, 127, 2), (126, 0, 124, 3), (126, 0, 125, 3), (126, 0, 126, 3), (126, 0, 127, 2), (126, 1, 124, 3), (126, 1, 125, 3), (126, 1, 126, 3), (126, 1, 127, 2), (126, 3, 120, 3), (126, 3, 121, 3), (126, 3, 122, 3), (126, 3, 123, 3), (126, 3, 124, 3), (126, 3, 125, 3), (126, 3, 126, 3), (126, 3, 127, 13), (126, 7, 112, 3), (126, 7, 113, 3), (126, 7, 115, 3), (126, 7, 116, 3), (126, 7, 117, 3), (126, 7, 119, 3), (126, 7, 120, 3), (126, 7, 121, 3), (126, 7, 123, 3), (126, 7, 124, 3), (126, 7, 125, 3), (126, 7, 127, 14), (126, 15, 96, 3), (126, 15, 97, 3), (126, 15, 99, 3), (126, 15, 103, 3), (126, 15, 104, 3), (126, 15, 105, 3), (126, 15, 107, 3), (126, 15, 111, 3), (126, 15, 112, 3), (126, 15, 113, 3), (126, 15, 115, 3), (126, 15, 119, 3), (126, 15, 120, 3), (126, 15, 121, 3), (126, 15, 123, 3), (126, 15, 127, 15), (126, 31, 64, 3), (126, 31, 65, 3), (126, 31, 67, 3), (126, 31, 71, 3), (126, 31, 79, 3), (126, 31, 80, 3), (126, 31, 81, 3), (126, 31, 83, 3), (126, 31, 87, 7), (126, 31, 95, 8), (126, 31, 96, 3), (126, 31, 97, 3), (126, 31, 99, 3), (126, 31, 103, 3)]
def V6 : List (ℕ × ℕ × ℕ × ℕ) := [(126, 31, 111, 3), (126, 31, 112, 3), (126, 31, 113, 3), (126, 31, 115, 3), (126, 31, 119, 3), (126, 31, 127, 16), (126, 63, 0, 2), (126, 63, 1, 1), (126, 63, 3, 4), (126, 63, 7, 5), (126, 63, 15, 9), (126, 63, 31, 17), (126, 63, 32, 3), (126, 63, 33, 3), (126, 63, 35, 3), (126, 63, 39, 3), (126, 63, 47, 12), (126, 63, 63, 18), (126, 63, 64, 3), (126, 63, 65, 3), (126, 63, 67, 3), (126, 63, 71, 3), (126, 63, 79, 3), (126, 63, 95, 8), (126, 63, 96, 3), (126, 63, 97, 3), (126, 63, 99, 3), (126, 63, 103, 3), (126, 63, 111, 3), (126, 63, 127, 19), (126, 95, 64, 3), (126, 95, 65, 3), (126, 95, 67, 3), (126, 95, 71, 3), (126, 95, 79, 3), (126, 95, 80, 3), (126, 95, 81, 3), (126, 95, 83, 3), (126, 95, 87, 7), (126, 95, 95, 8), (126, 127, 0, 2), (126, 127, 1, 1), (126, 127, 3, 4), (126, 127, 7, 5), (126, 127, 15, 9), (126, 127, 31, 17), (126, 127, 63, 18), (126, 127, 64, 3), (126, 127, 65, 3), (126, 127, 67, 3), (126, 127, 71, 3), (126, 127, 79, 3), (126, 127, 95, 8), (126, 127, 127, 20), (127, 0, 126, 3), (127, 0, 127, 2), (127, 1, 124, 3), (127, 1, 125, 3), (127, 1, 126, 3), (127, 1, 127, 2), (127, 3, 120, 3), (127, 3, 121, 3), (127, 3, 122, 3), (127, 3, 123, 3), (127, 3, 124, 3), (127, 3, 125, 3), (127, 3, 126, 3), (127, 3, 127, 13), (127, 7, 112, 3), (127, 7, 113, 3), (127, 7, 115, 3), (127, 7, 116, 3), (127, 7, 117, 3), (127, 7, 119, 3), (127, 7, 120, 3), (127, 7, 121, 3), (127, 7, 123, 3), (127, 7, 124, 3), (127, 7, 125, 3), (127, 7, 127, 14), (127, 15, 96, 3), (127, 15, 97, 3), (127, 15, 99, 3), (127, 15, 103, 3), (127, 15, 104, 3), (127, 15, 105, 3), (127, 15, 107, 3), (127, 15, 111, 3), (127, 15, 112, 3), (127, 15, 113, 3), (127, 15, 115, 3), (127, 15, 119, 3), (127, 15, 120, 3), (127, 15, 121, 3), (127, 15, 123, 3), (127, 15, 127, 15), (127, 31, 64, 3), (127, 31, 65, 3), (127, 31, 67, 3), (127, 31, 71, 3), (127, 31, 79, 3), (127, 31, 80, 3), (127, 31, 81, 3), (127, 31, 83, 3), (127, 31, 87, 7), (127, 31, 95, 8), (127, 31, 96, 3), (127, 31, 97, 3), (127, 31, 99, 3), (127, 31, 103, 3), (127, 31, 111, 3), (127, 31, 112, 3), (127, 31, 113, 3), (127, 31, 115, 3), (127, 31, 119, 3), (127, 31, 127, 16), (127, 63, 0, 2), (127, 63, 1, 1), (127, 63, 3, 4), (127, 63, 7, 5)]
def V7 : List (ℕ × ℕ × ℕ × ℕ) := [(127, 63, 15, 9), (127, 63, 31, 17), (127, 63, 32, 3), (127, 63, 33, 3), (127, 63, 35, 3), (127, 63, 39, 3), (127, 63, 47, 12), (127, 63, 63, 18), (127, 63, 64, 3), (127, 63, 65, 3), (127, 63, 67, 3), (127, 63, 71, 3), (127, 63, 79, 3), (127, 63, 95, 8), (127, 63, 96, 3), (127, 63, 97, 3), (127, 63, 99, 3), (127, 63, 103, 3), (127, 63, 111, 3), (127, 63, 127, 19), (127, 95, 64, 3), (127, 95, 65, 3), (127, 95, 67, 3), (127, 95, 71, 3), (127, 95, 79, 3), (127, 95, 80, 3), (127, 95, 81, 3), (127, 95, 83, 3), (127, 95, 87, 7), (127, 95, 95, 8), (127, 127, 0, 2), (127, 127, 1, 1), (127, 127, 3, 4), (127, 127, 7, 5), (127, 127, 15, 9), (127, 127, 31, 17), (127, 127, 63, 18), (127, 127, 64, 3), (127, 127, 65, 3), (127, 127, 67, 3), (127, 127, 71, 3), (127, 127, 79, 3), (127, 127, 95, 8), (127, 127, 127, 20)]
def VTC : List (ℕ × ℕ × ℕ × ℕ) := V0 ++ V1 ++ V2 ++ V3 ++ V4 ++ V5 ++ V6 ++ V7
def RR : List (List ℕ) := [[0, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3], [2, 3], [], [3, 3, 3, 3, 3, 3, 3, 13], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14], [2, 6], [2, 3, 3, 3, 3, 7], [3, 3, 3, 3, 3, 3, 3, 3, 7, 8], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15], [3, 3, 3, 10], [2, 3, 3, 3, 3, 3, 3, 11], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 12], [1, 2, 3, 3], [1, 2, 3, 3, 3, 4], [1, 2, 3, 3, 3, 3, 4, 5], [1, 2, 3, 3, 3, 3, 3, 4, 5, 9], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 8, 16], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 8, 9, 12, 17, 18, 19], [1, 2, 3, 3, 3, 3, 3, 4, 5, 8, 9, 17], [1, 2, 3, 3, 3, 3, 3, 4, 5, 8, 9, 17, 18, 20]]

set_option maxRecDepth 100000 in
theorem K1 : enumVT (2 ^ 7) (C2 7) (C3 7) = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem K3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V0 : V0.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V1 : V1.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V2 : V2.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V3 : V3.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V4 : V4.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V5 : V5.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V6 : V6.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V7 : V7.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

theorem K2 : VTC.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by
  rw [show VTC.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = (V0 ++ V1 ++ V2 ++ V3 ++ V4 ++ V5 ++ V6 ++ V7).all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC
      t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) from rfl]
  simp only [List.all_append, K2_V0, K2_V1, K2_V2, K2_V3, K2_V4, K2_V5, K2_V6, K2_V7, Bool.and_self]

def CL : List ℕ := VTC.map (fun t => t.2.2.2)

def s (m : ℕ) : ℕ := (CL.map (g RR m)).sum

theorem a_succ (m : ℕ) : OMA.S_oeis_a253507.a (m + 1) = s m := by
  show Set.ncard {x : Fin (m + 3) → Fin 7 → Fin 2 | goodG 7 (m + 3) x} = _
  rw [count_eq, tot_cert (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC RR K1 K2 K3 m]
  rfl

/-! ## The class vectors -/
def L0 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def L1 : List ℕ := [14, 4, 2, 0, 8, 12, 2, 6, 10, 16, 4, 8, 16, 4, 6, 8, 10, 20, 24, 12, 14]
def L2 : List ℕ := [22, 2, 2, 0, 4, 6, 4, 8, 16, 8, 4, 10, 24, 6, 14, 26, 42, 26, 124, 72, 110]
def L3 : List ℕ := [28, 2, 2, 0, 6, 14, 6, 10, 24, 26, 4, 12, 34, 4, 8, 14, 22, 66, 284, 64, 298]
def L4 : List ℕ := [34, 2, 2, 0, 4, 8, 8, 12, 34, 14, 4, 14, 46, 4, 10, 24, 50, 56, 522, 140, 722]
def L5 : List ℕ := [40, 2, 2, 0, 4, 10, 10, 14, 46, 24, 4, 16, 60, 4, 8, 16, 30, 96, 828, 120, 1364]
def L6 : List ℕ := [46, 2, 2, 0, 4, 8, 12, 16, 60, 16, 4, 18, 76, 4, 8, 18, 42, 90, 1192, 184, 2376]
def L7 : List ℕ := [52, 2, 2, 0, 4, 8, 14, 18, 76, 18, 4, 20, 94, 4, 8, 16, 32, 118, 1634, 182, 3750]
def L8 : List ℕ := [58, 2, 2, 0, 4, 8, 16, 20, 94, 16, 4, 22, 114, 4, 8, 16, 34, 126, 2138, 228, 5612]
def L9 : List ℕ := [64, 2, 2, 0, 4, 8, 18, 22, 114, 16, 4, 24, 136, 4, 8, 16, 32, 148, 2732, 252, 8002]
def L10 : List ℕ := [70, 2, 2, 0, 4, 8, 20, 24, 136, 16, 4, 26, 160, 4, 8, 16, 32, 168, 3414, 294, 11028]
def L11 : List ℕ := [76, 2, 2, 0, 4, 8, 22, 26, 160, 16, 4, 28, 186, 4, 8, 16, 32, 192, 4204, 336, 14778]
def L12 : List ℕ := [82, 2, 2, 0, 4, 8, 24, 28, 186, 16, 4, 30, 214, 4, 8, 16, 32, 218, 5110, 384, 19366]
def L13 : List ℕ := [88, 2, 2, 0, 4, 8, 26, 30, 214, 16, 4, 32, 244, 4, 8, 16, 32, 246, 6144, 436, 24912]
def L14 : List ℕ := [94, 2, 2, 0, 4, 8, 28, 32, 244, 16, 4, 34, 276, 4, 8, 16, 32, 276, 7316, 492, 31548]
def L15 : List ℕ := [100, 2, 2, 0, 4, 8, 30, 34, 276, 16, 4, 36, 310, 4, 8, 16, 32, 308, 8636, 552, 39416]
def L16 : List ℕ := [106, 2, 2, 0, 4, 8, 32, 36, 310, 16, 4, 38, 346, 4, 8, 16, 32, 342, 10114, 616, 48668]

theorem gv0 : gvec RR 0 = L0 := by decide +kernel

theorem gv1 : gvec RR 1 = L1 := by
  rw [show gvec RR 1 = step RR (gvec RR 0) from rfl, gv0]
  decide +kernel

theorem gv2 : gvec RR 2 = L2 := by
  rw [show gvec RR 2 = step RR (gvec RR 1) from rfl, gv1]
  decide +kernel

theorem gv3 : gvec RR 3 = L3 := by
  rw [show gvec RR 3 = step RR (gvec RR 2) from rfl, gv2]
  decide +kernel

theorem gv4 : gvec RR 4 = L4 := by
  rw [show gvec RR 4 = step RR (gvec RR 3) from rfl, gv3]
  decide +kernel

theorem gv5 : gvec RR 5 = L5 := by
  rw [show gvec RR 5 = step RR (gvec RR 4) from rfl, gv4]
  decide +kernel

theorem gv6 : gvec RR 6 = L6 := by
  rw [show gvec RR 6 = step RR (gvec RR 5) from rfl, gv5]
  decide +kernel

theorem gv7 : gvec RR 7 = L7 := by
  rw [show gvec RR 7 = step RR (gvec RR 6) from rfl, gv6]
  decide +kernel

theorem gv8 : gvec RR 8 = L8 := by
  rw [show gvec RR 8 = step RR (gvec RR 7) from rfl, gv7]
  decide +kernel

theorem gv9 : gvec RR 9 = L9 := by
  rw [show gvec RR 9 = step RR (gvec RR 8) from rfl, gv8]
  decide +kernel

theorem gv10 : gvec RR 10 = L10 := by
  rw [show gvec RR 10 = step RR (gvec RR 9) from rfl, gv9]
  decide +kernel

theorem gv11 : gvec RR 11 = L11 := by
  rw [show gvec RR 11 = step RR (gvec RR 10) from rfl, gv10]
  decide +kernel

theorem gv12 : gvec RR 12 = L12 := by
  rw [show gvec RR 12 = step RR (gvec RR 11) from rfl, gv11]
  decide +kernel

theorem gv13 : gvec RR 13 = L13 := by
  rw [show gvec RR 13 = step RR (gvec RR 12) from rfl, gv12]
  decide +kernel

theorem gv14 : gvec RR 14 = L14 := by
  rw [show gvec RR 14 = step RR (gvec RR 13) from rfl, gv13]
  decide +kernel

theorem gv15 : gvec RR 15 = L15 := by
  rw [show gvec RR 15 = step RR (gvec RR 14) from rfl, gv14]
  decide +kernel

theorem gv16 : gvec RR 16 = L16 := by
  rw [show gvec RR 16 = step RR (gvec RR 15) from rfl, gv15]
  decide +kernel

theorem s0 : s 0 = 884 := by
  rw [s, show g RR 0 = fun k => L0.getD k 0 from funext fun k => by rw [g, gv0]]
  decide +kernel

theorem s1 : s 1 = 1712 := by
  rw [s, show g RR 1 = fun k => L1.getD k 0 from funext fun k => by rw [g, gv1]]
  decide +kernel

theorem s2 : s 2 = 3052 := by
  rw [s, show g RR 2 = fun k => L2.getD k 0 from funext fun k => by rw [g, gv2]]
  decide +kernel

theorem s3 : s 3 = 5136 := by
  rw [s, show g RR 3 = fun k => L3.getD k 0 from funext fun k => by rw [g, gv3]]
  decide +kernel

theorem s4 : s 4 = 7948 := by
  rw [s, show g RR 4 = fun k => L4.getD k 0 from funext fun k => by rw [g, gv4]]
  decide +kernel

theorem s5 : s 5 = 11740 := by
  rw [s, show g RR 5 = fun k => L5.getD k 0 from funext fun k => by rw [g, gv5]]
  decide +kernel

theorem s6 : s 6 = 16592 := by
  rw [s, show g RR 6 = fun k => L6.getD k 0 from funext fun k => by rw [g, gv6]]
  decide +kernel

theorem s7 : s 7 = 22720 := by
  rw [s, show g RR 7 = fun k => L7.getD k 0 from funext fun k => by rw [g, gv7]]
  decide +kernel

theorem s8 : s 8 = 30300 := by
  rw [s, show g RR 8 = fun k => L8.getD k 0 from funext fun k => by rw [g, gv8]]
  decide +kernel

theorem s9 : s 9 = 39560 := by
  rw [s, show g RR 9 = fun k => L9.getD k 0 from funext fun k => by rw [g, gv9]]
  decide +kernel

theorem s10 : s 10 = 50740 := by
  rw [s, show g RR 10 = fun k => L10.getD k 0 from funext fun k => by rw [g, gv10]]
  decide +kernel

theorem s11 : s 11 = 64104 := by
  rw [s, show g RR 11 = fun k => L11.getD k 0 from funext fun k => by rw [g, gv11]]
  decide +kernel

theorem s12 : s 12 = 79936 := by
  rw [s, show g RR 12 = fun k => L12.getD k 0 from funext fun k => by rw [g, gv12]]
  decide +kernel

theorem s13 : s 13 = 98540 := by
  rw [s, show g RR 13 = fun k => L13.getD k 0 from funext fun k => by rw [g, gv13]]
  decide +kernel

theorem s14 : s 14 = 120240 := by
  rw [s, show g RR 14 = fun k => L14.getD k 0 from funext fun k => by rw [g, gv14]]
  decide +kernel

theorem s15 : s 15 = 145380 := by
  rw [s, show g RR 15 = fun k => L15.getD k 0 from funext fun k => by rw [g, gv15]]
  decide +kernel

theorem rows_lt (k e : ℕ) (he : e ∈ RR.getD k []) : e < RR.length := by
  have h : RR.all (fun r => r.all (fun e => decide (e < RR.length))) = true := by decide +kernel
  by_cases hk : k < RR.length
  · rw [List.getD_eq_getElem _ _ hk] at he
    have := List.all_eq_true.1 h _ (List.getElem_mem hk)
    simpa using List.all_eq_true.1 this e he
  · rw [List.getD_eq_default _ _ (by omega)] at he
    simp at he

theorem RR_len : RR.length = 21 := rfl

theorem vec_base : (List.range 21).all (fun k => 5 * L12.getD k 0 + 10 * L14.getD k 0 + L16.getD k 0 == L11.getD k 0 + 10 * L13.getD k 0 + 5 * L15.getD k 0) = true := by decide +kernel

theorem vec_id (m : ℕ) (hm : 11 ≤ m) : ∀ k, k < RR.length →
    5 * g RR (m + 1) k + 10 * g RR (m + 3) k + g RR (m + 5) k = g RR m k + 10 * g RR (m + 2) k + 5 * g RR (m + 4) k := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro k hk
    have h := List.all_eq_true.1 vec_base k (List.mem_range.2 (by rw [RR_len] at hk; exact hk))
    simp only [beq_iff_eq] at h
    simp only [g, Nat.reduceAdd, gv11, gv12, gv13, gv14, gv15, gv16]
    exact h
  | succ m hm ih =>
    intro k _
    rw [show m + 1 + 1 = (m + 1) + 1 by ring, show m + 1 + 2 = (m + 2) + 1 by ring, show m + 1 + 3 = (m + 3) + 1 by ring, show m + 1 + 4 = (m + 4) + 1 by ring, show m + 1 + 5 = (m + 5) + 1 by ring, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ]
    simp only [← List.sum_map_mul_left, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro e he
    exact ih e (rows_lt k e he)

theorem CL_lt : ∀ k ∈ CL, k < RR.length := by
  intro k hk
  unfold CL at hk
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk
  simpa using List.all_eq_true.1 K3 t ht

theorem s_rec (m : ℕ) (hm : 11 ≤ m) :
    5 * s (m + 1) + 10 * s (m + 3) + s (m + 5) = s m + 10 * s (m + 2) + 5 * s (m + 4) := by
  simp only [s, ← List.sum_map_mul_left, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left (fun k hk => vec_id m hm k (CL_lt k hk)))

def F (m : ℕ) : ℚ := (-300 : ℚ) + (361 : ℚ) * ((m : ℚ) + 1) + (1135 / 6 : ℚ) * ((m : ℚ) + 1) ^ 2 + (9 : ℚ) * ((m : ℚ) + 1) ^ 3 + (5 / 6 : ℚ) * ((m : ℚ) + 1) ^ 4

def cf : ℕ → ℚ
  | 0 => -1 | 1 => 5 | 2 => -10 | 3 => 10 | 4 => -5 | 5 => 1 | _ => 0

theorem s_rec_q (m : ℕ) (hm : 11 ≤ m) : ∑ j ∈ Finset.range 6, cf j * (s (m + j) : ℚ) = 0 := by
  have h := s_rec m hm
  have h' : ((5 * s (m + 1) + 10 * s (m + 3) + s (m + 5) : ℕ) : ℚ) = ((s m + 10 * s (m + 2) + 5 * s (m + 4) : ℕ) : ℚ) := by
    rw [h]
  push_cast at h'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cf]
  simp only [Nat.add_zero] at h' ⊢
  linarith

theorem F_rec (m : ℕ) : ∑ j ∈ Finset.range 6, cf j * F (m + j) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cf, F]
  push_cast
  ring

theorem closed_s (m : ℕ) (hm : 8 ≤ m) : (s m : ℚ) = F m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hM : m < 16
    · interval_cases m
      · rw [s8]; norm_num [F]
      · rw [s9]; norm_num [F]
      · rw [s10]; norm_num [F]
      · rw [s11]; norm_num [F]
      · rw [s12]; norm_num [F]
      · rw [s13]; norm_num [F]
      · rw [s14]; norm_num [F]
      · rw [s15]; norm_num [F]
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 5 := ⟨m - 5, by omega⟩
      have e1 := s_rec_q p (by omega)
      have e2 := F_rec p
      rw [Finset.sum_range_succ] at e1 e2
      have hc : cf 5 = 1 := rfl
      rw [hc, one_mul] at e1 e2
      have : ∑ j ∈ Finset.range 5, cf j * (s (p + j) : ℚ) = ∑ j ∈ Finset.range 5, cf j * F (p + j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ih (p + j) (by omega) (by omega)]
      linarith

theorem closed (n : ℕ) (hn : 9 ≤ n) : (OMA.S_oeis_a253507.a n : ℚ) = (5 / 6 : ℚ) * (n : ℚ) ^ 4 + (9 : ℚ) * (n : ℚ) ^ 3 + (1135 / 6 : ℚ) * (n : ℚ) ^ 2 + (361 : ℚ) * (n : ℚ) + (-300 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_succ, closed_s m (by omega), F]
  push_cast
  ring

theorem v1 : OMA.S_oeis_a253507.a 1 = 884 := by rw [a_succ, s0]
theorem v2 : OMA.S_oeis_a253507.a 2 = 1712 := by rw [a_succ, s1]
theorem v3 : OMA.S_oeis_a253507.a 3 = 3052 := by rw [a_succ, s2]
theorem v4 : OMA.S_oeis_a253507.a 4 = 5136 := by rw [a_succ, s3]
theorem v5 : OMA.S_oeis_a253507.a 5 = 7948 := by rw [a_succ, s4]
theorem v6 : OMA.S_oeis_a253507.a 6 = 11740 := by rw [a_succ, s5]
theorem v7 : OMA.S_oeis_a253507.a 7 = 16592 := by rw [a_succ, s6]
theorem v8 : OMA.S_oeis_a253507.a 8 = 22720 := by rw [a_succ, s7]
theorem v9 : OMA.S_oeis_a253507.a 9 = 30300 := by rw [a_succ, s8]
theorem v10 : OMA.S_oeis_a253507.a 10 = 39560 := by rw [a_succ, s9]
theorem v11 : OMA.S_oeis_a253507.a 11 = 50740 := by rw [a_succ, s10]
theorem v12 : OMA.S_oeis_a253507.a 12 = 64104 := by rw [a_succ, s11]
theorem v13 : OMA.S_oeis_a253507.a 13 = 79936 := by rw [a_succ, s12]
theorem v14 : OMA.S_oeis_a253507.a 14 = 98540 := by rw [a_succ, s13]
theorem v15 : OMA.S_oeis_a253507.a 15 = 120240 := by rw [a_succ, s14]
theorem v16 : OMA.S_oeis_a253507.a 16 = 145380 := by rw [a_succ, s15]

theorem part_rec : ∀ n : ℕ, 13 < n → (OMA.S_oeis_a253507.a n : ℤ) = 5 * (OMA.S_oeis_a253507.a (n - 1) : ℤ) - 10 * (OMA.S_oeis_a253507.a (n - 2) : ℤ) + 10 * (OMA.S_oeis_a253507.a (n - 3) : ℤ) - 5 * (OMA.S_oeis_a253507.a (n - 4) : ℤ) + (OMA.S_oeis_a253507.a (n - 5) : ℤ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
  rw [show m + 14 - 1 = m + 13 by omega]
  rw [show m + 14 - 2 = m + 12 by omega]
  rw [show m + 14 - 3 = m + 11 by omega]
  rw [show m + 14 - 4 = m + 10 by omega]
  rw [show m + 14 - 5 = m + 9 by omega]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [closed (m + 14) (by omega)]
  rw [closed (m + 13) (by omega)]
  rw [closed (m + 12) (by omega)]
  rw [closed (m + 11) (by omega)]
  rw [closed (m + 10) (by omega)]
  rw [closed (m + 9) (by omega)]
  push_cast
  ring

open PowerSeries in
theorem part_gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a253507.a n : ℤ)) * (1 - X) ^ 5 =
    4 * X * (221 - 677 * X + 833 * X ^ 2 - 461 * X ^ 3 + 22 * X ^ 4 + 129 * X ^ 5 - 110 * X ^ 6 + 77 * X ^ 7 - 44 * X ^ 8 + 23 * X ^ 9 - 10 * X ^ 10 + 3 * X ^ 11 - X ^ 12) := by
  have hQ : ((1 - X) ^ 5 : PowerSeries ℤ) = 1 - C 5 * X ^ 1 + C 10 * X ^ 2 - C 10 * X ^ 3 + C 5 * X ^ 4 - C 1 * X ^ 5 := by
    simp only [map_ofNat, map_one]
    ring
  have hP : (4 * X * (221 - 677 * X + 833 * X ^ 2 - 461 * X ^ 3 + 22 * X ^ 4 + 129 * X ^ 5 - 110 * X ^ 6 + 77 * X ^ 7 - 44 * X ^ 8 + 23 * X ^ 9 - 10 * X ^ 10 + 3 * X ^ 11 - X ^ 12) : PowerSeries ℤ) = C 884 * X ^ 1 - C 2708 * X ^ 2 + C 3332 * X ^ 3 - C 1844 * X ^ 4 + C 88 * X ^ 5 + C 516 * X ^ 6 - C 440 * X ^ 7 + C 308 * X ^ 8 - C 176 * X ^ 9 + C 92 * X ^ 10 - C 40 * X ^ 11 + C 12 * X ^ 12 - C 4 * X ^ 13 := by
    simp only [map_ofNat]
    ring
  rw [hQ, hP, mul_comm]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 15
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
    simp only [if_pos (show 1 ≤ m + 15 by omega), if_pos (show 2 ≤ m + 15 by omega), if_pos (show 3 ≤ m + 15 by omega), if_pos (show 4 ≤ m + 15 by omega), if_pos (show 5 ≤ m + 15 by omega), if_neg (show m + 15 - 1 ≠ 0 by omega), if_neg (show m + 15 - 2 ≠ 0 by omega), if_neg (show m + 15 - 3 ≠ 0 by omega), if_neg (show m + 15 - 4 ≠ 0 by omega), if_neg (show m + 15 - 5 ≠ 0 by omega), if_neg (show m + 15 ≠ 1 by omega), if_neg (show m + 15 ≠ 2 by omega), if_neg (show m + 15 ≠ 3 by omega), if_neg (show m + 15 ≠ 4 by omega), if_neg (show m + 15 ≠ 5 by omega), if_neg (show m + 15 ≠ 6 by omega), if_neg (show m + 15 ≠ 7 by omega), if_neg (show m + 15 ≠ 8 by omega), if_neg (show m + 15 ≠ 9 by omega), if_neg (show m + 15 ≠ 10 by omega), if_neg (show m + 15 ≠ 11 by omega), if_neg (show m + 15 ≠ 12 by omega), if_neg (show m + 15 ≠ 13 by omega), if_neg (show m + 15 ≠ 0 by omega)]
    rw [show m + 15 - 1 = m + 14 by omega]
    rw [show m + 15 - 2 = m + 13 by omega]
    rw [show m + 15 - 3 = m + 12 by omega]
    rw [show m + 15 - 4 = m + 11 by omega]
    rw [show m + 15 - 5 = m + 10 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [closed (m + 15) (by omega)]
    rw [closed (m + 14) (by omega)]
    rw [closed (m + 13) (by omega)]
    rw [closed (m + 12) (by omega)]
    rw [closed (m + 11) (by omega)]
    rw [closed (m + 10) (by omega)]
    push_cast
    ring

theorem main_proof :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a253507.a n) * (1 - PowerSeries.X) ^ 5 =
      4 * PowerSeries.X * (221 - 677 * PowerSeries.X + 833 * PowerSeries.X ^ 2 - 461 * PowerSeries.X ^ 3 + 22 * PowerSeries.X ^ 4 + 129 * PowerSeries.X ^ 5 - 110 * PowerSeries.X ^ 6 + 77 * PowerSeries.X ^ 7 - 44 * PowerSeries.X ^ 8 + 23 * PowerSeries.X ^ 9 - 10 * PowerSeries.X ^ 10 + 3 * PowerSeries.X ^ 11 - PowerSeries.X ^ 12) ∧
    (∀ n : ℕ, 13 < n → (OMA.S_oeis_a253507.a n : ℤ) = 5 * (OMA.S_oeis_a253507.a (n - 1) : ℤ) - 10 * (OMA.S_oeis_a253507.a (n - 2) : ℤ) + 10 * (OMA.S_oeis_a253507.a (n - 3) : ℤ) - 5 * (OMA.S_oeis_a253507.a (n - 4) : ℤ) + (OMA.S_oeis_a253507.a (n - 5) : ℤ)) ∧
    (∀ n : ℕ, 8 < n → (OMA.S_oeis_a253507.a n : ℚ) = (5 / 6 : ℚ) * (n : ℚ) ^ 4 + (9 : ℚ) * (n : ℚ) ^ 3 + (1135 / 6 : ℚ) * (n : ℚ) ^ 2 + (361 : ℚ) * (n : ℚ) + (-300 : ℚ)) :=
  ⟨part_gf, part_rec, fun n hn => closed n (by omega)⟩

end OMA.P_oeis_a253507

theorem OMA.solution : type_of% @OMA.S_oeis_a253507.main := OMA.P_oeis_a253507.main_proof
