import OMAStatements.S_oeis_a008927
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Intervals
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic enumeration of star addition chains

Source: https://oeis.org/A008927 (Martin Fuller, April 2025).

Count first the valid chains contained in {1,...,n}, with arbitrary final term.
For a uniformly chosen subset with 1 selected, validity means that every gap
between consecutive selected points is itself selected. After conditioning a
short prefix, the forbidden-gap mass is a uniform dyadic grid on [0,1/2).
Independent capped geometric gaps encode every finite binary word with exactly
its uniform weight. A fourth-moment bound controls the number of selected bits;
the surviving-gap average is an elementary telescoping power sum. Cylinder
bounds show that prefix and crossing gaps contribute a negligible error.
This gives n times the conditional chain probability tending to 4. Taking the
exact difference between successive cumulative counts gives a(n) ~ 2^n/n.
-/

section

open Finset

namespace OEISA008927Proof

/-- Twice the number of selected bits, minus the length of the word. -/
def coinScore {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i, if w i then 1 else -1

def coinCount {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ∑ i, if w i then 1 else 0

noncomputable def coinAverage (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ w, f w) / (2 : ℝ) ^ n

lemma coin_sum_succ (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    (∑ w, f w) = ∑ w : Fin n → Bool, (f (Fin.cons true w) + f (Fin.cons false w)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  rfl

lemma coinScore_cons {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    coinScore (Fin.cons b w) = (if b then 1 else -1) + coinScore w := by
  simp [coinScore, Fin.sum_univ_succ]

lemma coinScore_eq_count {n : ℕ} (w : Fin n → Bool) :
    coinScore w = 2 * (coinCount w : ℝ) - n := by
  simp only [coinScore, coinCount, Nat.cast_sum]
  have h (i : Fin n) : (if w i then (1 : ℝ) else -1) =
      2 * ((if w i then (1 : ℕ) else 0) : ℝ) - 1 := by cases w i <;> norm_num
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

lemma coin_even_moments (n : ℕ) :
    (∑ w : Fin n → Bool, coinScore w ^ 2) = (2 : ℝ) ^ n * n ∧
      (∑ w : Fin n → Bool, coinScore w ^ 4) =
        (2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2 - 2 * n) := by
  induction n with
  | zero => simp [coinScore]
  | succ n ih =>
    have hcard : (∑ _w : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
      simp
    constructor
    · rw [coin_sum_succ]
      simp only [coinScore_cons, ↓reduceIte, Bool.false_eq_true]
      have h (w : Fin n → Bool) :
          (1 + coinScore w) ^ 2 + (-1 + coinScore w) ^ 2 = 2 * coinScore w ^ 2 + 2 := by ring
      simp_rw [h]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih.1]
      have hc : (∑ _w : Fin n → Bool, (2 : ℝ)) = 2 * (2 : ℝ) ^ n := by simp; ring
      rw [hc, pow_succ]
      push_cast
      ring
    · rw [coin_sum_succ]
      simp only [coinScore_cons, ↓reduceIte, Bool.false_eq_true]
      have h (w : Fin n → Bool) :
          (1 + coinScore w) ^ 4 + (-1 + coinScore w) ^ 4 =
            2 * coinScore w ^ 4 + 12 * coinScore w ^ 2 + 2 := by ring
      simp_rw [h]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ih.1, ih.2]
      have hc : (∑ _w : Fin n → Bool, (2 : ℝ)) = 2 * (2 : ℝ) ^ n := by simp; ring
      rw [hc, pow_succ]
      push_cast
      ring

lemma coin_fourth_average (n : ℕ) :
    coinAverage n (fun w => coinScore w ^ 4) = 3 * (n : ℝ) ^ 2 - 2 * n := by
  rw [coinAverage, (coin_even_moments n).2]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma coin_fourth_average_le (n : ℕ) :
    coinAverage n (fun w => coinScore w ^ 4) ≤ 3 * (n : ℝ) ^ 2 := by
  rw [coin_fourth_average]
  have hn : (0 : ℝ) ≤ n := by positivity
  linarith

lemma coin_tail_bound (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ((Finset.univ.filter (fun w : Fin n → Bool => r ≤ |coinScore w|)).card : ℝ) /
        (2 : ℝ) ^ n ≤ 3 * (n : ℝ) ^ 2 / r ^ 4 := by
  classical
  let s := Finset.univ.filter (fun w : Fin n → Bool => r ≤ |coinScore w|)
  have hpoint (w : Fin n → Bool) (hw : w ∈ s) : r ^ 4 ≤ coinScore w ^ 4 := by
    have h := (Finset.mem_filter.mp hw).2
    have hp := pow_le_pow_left₀ hr.le h 4
    simpa only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs] using hp
  have hsum : (s.card : ℝ) * r ^ 4 ≤ ∑ w : Fin n → Bool, coinScore w ^ 4 := by
    calc
      (s.card : ℝ) * r ^ 4 = ∑ _w ∈ s, r ^ 4 := by simp
      _ ≤ ∑ w ∈ s, coinScore w ^ 4 := Finset.sum_le_sum hpoint
      _ ≤ ∑ w : Fin n → Bool, coinScore w ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
          intros; positivity)
  rw [(coin_even_moments n).2] at hsum
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)
    (by positivity : 0 < r ^ 4)).mpr
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

lemma coin_count_tail_bound {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ((Finset.univ.filter (fun w : Fin n → Bool =>
        ε * n ≤ |(coinCount w : ℝ) - n / 2|)).card : ℝ) / (2 : ℝ) ^ n ≤
      3 / (16 * ε ^ 4 * (n : ℝ) ^ 2) := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hfilter :
      Finset.univ.filter (fun w : Fin n → Bool =>
        ε * n ≤ |(coinCount w : ℝ) - n / 2|) =
      Finset.univ.filter (fun w : Fin n → Bool => 2 * ε * n ≤ |coinScore w|) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [coinScore_eq_count]
    have h : 2 * (coinCount w : ℝ) - n = 2 * ((coinCount w : ℝ) - n / 2) := by ring
    rw [h, abs_mul]
    norm_num
    constructor <;> intro h <;> linarith
  rw [hfilter]
  have ht := coin_tail_bound n (r := 2 * ε * n) (by positivity)
  convert ht using 1
  field_simp
  ring

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

abbrev Word (n : ℕ) := Fin n → Bool

noncomputable def selected {n : ℕ} (w : Word n) : Finset ℕ :=
  (Finset.univ.filter fun i => w i = true).image (fun i => i.val + 1)

def Gap (s : Finset ℕ) (x y : ℕ) : Prop :=
  x ∈ s ∧ y ∈ s ∧ x < y ∧ ∀ z ∈ s, x < z → y ≤ z

def StarSet (s : Finset ℕ) : Prop :=
  1 ∈ s ∧ ∀ x y, Gap s x y → y - x ∈ s

def TailAvoid (F : Finset ℕ) {n : ℕ} (w : Word n) : Prop :=
  ∀ x y, Gap (selected w) x y → y - x ∉ F

noncomputable def forbidden {L : ℕ} (w : Word L) : Finset ℕ :=
  Finset.Icc 1 L \ selected w

noncomputable def badMass (F : Finset ℕ) : ℝ :=
  ∑ d ∈ F, (1 / 2 : ℝ) ^ d

noncomputable def prob (n : ℕ) (P : Word n → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n

noncomputable def chainProbability (n : ℕ) : ℝ :=
  2 * prob n (fun w => StarSet (selected w))

lemma mem_selected_iff {n : ℕ} {w : Word n} {d : ℕ} :
    d ∈ selected w ↔ ∃ i : Fin n, w i = true ∧ i.val + 1 = d := by
  classical
  simp [selected]

lemma selected_mem {n : ℕ} (w : Word n) (i : Fin n) :
    i.val + 1 ∈ selected w ↔ w i = true := by
  rw [mem_selected_iff]
  constructor
  · rintro ⟨j, hj, he⟩
    have hji : j = i := Fin.ext (by omega)
    simpa [hji] using hj
  · intro hi
    exact ⟨i, hi, rfl⟩

lemma selected_subset {n : ℕ} (w : Word n) : selected w ⊆ Icc 1 n := by
  intro d hd
  rcases mem_selected_iff.mp hd with ⟨i, hi, rfl⟩
  simp only [mem_Icc]
  constructor <;> omega

lemma prob_eq_average (n : ℕ) (P : Word n → Prop) [DecidablePred P] :
    prob n P = coinAverage n (fun w => if P w then 1 else 0) := by
  classical
  simp [prob, coinAverage]
  congr 1
  ext w
  simp

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

lemma gap_insert_max {s : Finset ℕ} {a b x y : ℕ}
    (ha : ∀ z ∈ s, z < a) (hb : b ∈ s) (hmax : ∀ z ∈ s, z ≤ b) :
    Gap (insert a s) x y ↔ Gap s x y ∨ (x = b ∧ y = a) := by
  classical
  constructor
  · rintro ⟨hx, hy, hxy, hnext⟩
    have hxs : x ∈ s := by
      rcases mem_insert.mp hx with rfl | hx
      · rcases mem_insert.mp hy with rfl | hy
        · omega
        · have := ha y hy; omega
      · exact hx
    rcases mem_insert.mp hy with rfl | hy
    · right
      have hxb := hmax x hxs
      have hba := ha b hb
      have he : x = b := by
        by_contra he
        have hh := hnext b (mem_insert_of_mem hb) (by omega)
        omega
      exact ⟨he, rfl⟩
    · left
      exact ⟨hxs, hy, hxy, fun z hz hz' => hnext z (mem_insert_of_mem hz) hz'⟩
  · rintro (⟨hx, hy, hxy, hnext⟩ | ⟨hxb, hya⟩)
    · refine ⟨mem_insert_of_mem hx, mem_insert_of_mem hy, hxy, ?_⟩
      intro z hz hxz
      rcases mem_insert.mp hz with rfl | hz
      · exact (ha y hy).le
      · exact hnext z hz hxz
    · subst x
      subst y
      refine ⟨mem_insert_of_mem hb, mem_insert_self _ _, ha b hb, ?_⟩
      intro z hz hbz
      rcases mem_insert.mp hz with rfl | hz
      · exact le_refl _
      · have := hmax z hz; omega

lemma starSet_insert_max {s : Finset ℕ} {a b : ℕ}
    (ha : ∀ z ∈ s, z < a) (hb : b ∈ s) (hmax : ∀ z ∈ s, z ≤ b)
    (hbpos : 0 < b) :
    StarSet (insert a s) ↔ StarSet s ∧ a - b ∈ s := by
  have hba := ha b hb
  have haone : a ≠ 1 := by omega
  constructor
  · rintro ⟨h1, hg⟩
    have h1s : 1 ∈ s := by simpa [haone.symm] using h1
    constructor
    · refine ⟨h1s, ?_⟩
      intro x y hxy
      have hdiff := hg x y ((gap_insert_max ha hb hmax).mpr (Or.inl hxy))
      rcases mem_insert.mp hdiff with he | he
      · have := ha y hxy.2.1
        omega
      · exact he
    · have hdiff := hg b a ((gap_insert_max ha hb hmax).mpr (Or.inr ⟨rfl, rfl⟩))
      rcases mem_insert.mp hdiff with he | he
      · omega
      · exact he
  · rintro ⟨⟨h1, hg⟩, hd⟩
    refine ⟨mem_insert_of_mem h1, ?_⟩
    intro x y hxy
    rcases (gap_insert_max ha hb hmax).mp hxy with hxy | ⟨rfl, rfl⟩
    · exact mem_insert_of_mem (hg x y hxy)
    · exact mem_insert_of_mem hd

lemma starSet_singleton (x : ℕ) : StarSet {x} ↔ x = 1 := by
  constructor
  · rintro ⟨h, _⟩
    simpa [eq_comm] using h
  · rintro rfl
    refine ⟨by simp, ?_⟩
    intro a b h
    have ha : a = 1 := by simpa using h.1
    have hb : b = 1 := by simpa using h.2.1
    have := h.2.2.1
    omega

lemma isStarChain_iff {l : List ℕ} (hs : l.Pairwise (· > ·))
    (hp : ∀ x ∈ l, 0 < x) :
    OMA.S_oeis_a008927.isStarChain l = true ↔ StarSet l.toFinset := by
  induction l with
  | nil => simp [OMA.S_oeis_a008927.isStarChain, StarSet]
  | cons x xs ih =>
    cases xs with
    | nil => simp [OMA.S_oeis_a008927.isStarChain, starSet_singleton]
    | cons y ys =>
      have hpair := List.pairwise_cons.mp hs
      have htail := ih hpair.2 (by intro z hz; exact hp z (List.mem_cons_of_mem _ hz))
      have hy : y ∈ (y :: ys).toFinset := by simp
      have hmax : ∀ z ∈ (y :: ys).toFinset, z ≤ y := by
        intro z hz
        rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | hz
        · exact le_refl _
        · exact (List.pairwise_cons.mp hpair.2).1 z hz |>.le
      have ha : ∀ z ∈ (y :: ys).toFinset, z < x := by
        intro z hz
        exact hpair.1 z (List.mem_toFinset.mp hz)
      have hpos : 0 < y := hp y (by simp)
      have hxy : y < x := hpair.1 y (by simp)
      rw [List.toFinset_cons, starSet_insert_max ha hy hmax hpos]
      simp only [OMA.S_oeis_a008927.isStarChain, Bool.and_eq_true, List.any_eq_true,
        beq_iff_eq, htail, List.mem_toFinset]
      constructor
      · rintro ⟨⟨z, hz, he⟩, ht⟩
        refine ⟨ht, ?_⟩
        have : x - y = z := by omega
        simpa [this] using hz
      · rintro ⟨ht, hd⟩
        exact ⟨⟨x-y, hd, by omega⟩, ht⟩


def descending (n : ℕ) : List ℕ := (List.range' 1 n).reverse

lemma mem_descending {n x : ℕ} : x ∈ descending n ↔ 1 ≤ x ∧ x ≤ n := by
  simp [descending, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, hn⟩
    exact ⟨x-1, by omega, by omega⟩

lemma descending_sorted (n : ℕ) : (descending n).SortedGT :=
  (List.sortedLT_range' 1 n (by decide)).reverse

noncomputable def wordList {n : ℕ} (w : Word n) : List ℕ :=
  (selected w).sort (· ≥ ·)

lemma wordList_sorted {n : ℕ} (w : Word n) : (wordList w).SortedGT :=
  (Finset.pairwise_sort (selected w) (· ≥ ·)).sortedGE.sortedGT_of_nodup
    (Finset.sort_nodup _ _)

lemma wordList_toFinset {n : ℕ} (w : Word n) : (wordList w).toFinset = selected w := by
  exact Finset.sort_toFinset _ _

lemma mem_wordList {n : ℕ} {w : Word n} {x : ℕ} :
    x ∈ wordList w ↔ x ∈ selected w := by
  simp [wordList]

lemma wordList_sublist {n : ℕ} (w : Word n) : (wordList w).Sublist (descending n) := by
  apply List.sublist_of_subperm_of_sortedGE
    (List.subperm_of_subset (wordList_sorted w).nodup ?_)
    (wordList_sorted w).sortedGE (descending_sorted n).sortedGE
  intro x hx
  exact mem_descending.mpr (Finset.mem_Icc.mp (selected_subset w (mem_wordList.mp hx)))

lemma wordList_positive {n : ℕ} (w : Word n) : ∀ x ∈ wordList w, 0 < x := by
  intro x hx
  have := (selected_subset w (mem_wordList.mp hx))
  exact (Finset.mem_Icc.mp this).1

lemma selected_injective_lists {n : ℕ} : Function.Injective (selected (n := n)) := by
  intro u v huv
  funext i
  have h : u i = true ↔ v i = true := by
    rw [← selected_mem u i, ← selected_mem v i, huv]
  cases hu : u i <;> cases hv : v i <;> simp_all

noncomputable def wordOfList (n : ℕ) (l : List ℕ) : Word n :=
  fun i => decide (i.val + 1 ∈ l)

lemma selected_wordOfList {n : ℕ} {l : List ℕ} (hl : l.Sublist (descending n)) :
    selected (wordOfList n l) = l.toFinset := by
  ext d
  constructor
  · intro hd
    rcases mem_selected_iff.mp hd with ⟨i, hi, rfl⟩
    simpa [wordOfList] using hi
  · intro hd
    have hdl : d ∈ l := List.mem_toFinset.mp hd
    have hd' := mem_descending.mp (hl.subset hdl)
    let i : Fin n := ⟨d-1, by omega⟩
    apply mem_selected_iff.mpr
    refine ⟨i, ?_, ?_⟩
    · simp only [wordOfList, decide_eq_true_eq]
      have : i.val+1=d := by dsimp [i]; omega
      simpa [this] using hdl
    · dsimp [i]; omega

lemma wordList_wordOfList {n : ℕ} {l : List ℕ} (hl : l.Sublist (descending n)) :
    wordList (wordOfList n l) = l := by
  have hs := (descending_sorted n).pairwise.sublist hl
  have hn := (hs.sortedGT).nodup
  dsimp [wordList]
  rw [selected_wordOfList hl]
  exact (List.toFinset_sort (r := (· ≥ ·)) hn).mpr (hs.imp (fun h => h.le))

noncomputable def B (n : ℕ) : ℕ :=
  ((descending n).sublists.filter OMA.S_oeis_a008927.isStarChain).length

open scoped Classical in
lemma B_eq_word_count (n : ℕ) :
    B n = (Finset.univ.filter (fun w : Word n => StarSet (selected w))).card := by
  classical
  let t := ((descending n).sublists.filter OMA.S_oeis_a008927.isStarChain).toFinset
  have ht : t.card = B n := List.toFinset_card_of_nodup
    ((descending_sorted n).nodup.sublists.filter _)
  rw [← ht]
  symm
  apply Finset.card_bij (fun w _ => wordList w)
  · intro w hw
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_sublists.mpr (wordList_sublist w), ?_⟩
    apply (isStarChain_iff (wordList_sorted w).pairwise (wordList_positive w)).mpr
    rw [wordList_toFinset]
    exact (Finset.mem_filter.mp hw).2
  · intro u hu v hv huv
    apply selected_injective_lists
    have := congrArg List.toFinset huv
    simpa only [wordList_toFinset] using this
  · intro l hl
    have hlf := List.mem_filter.mp (List.mem_toFinset.mp hl)
    have hsub := List.mem_sublists.mp hlf.1
    refine ⟨wordOfList n l, ?_, wordList_wordOfList hsub⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [selected_wordOfList hsub]
    apply (isStarChain_iff ((descending_sorted n).pairwise.sublist hsub) ?_).mp hlf.2
    intro x hx
    exact (mem_descending.mp (hsub.subset hx)).1

lemma B_probability (n : ℕ) :
    (B n : ℝ) = (2 : ℝ)^n * chainProbability n / 2 := by
  classical
  rw [B_eq_word_count]
  simp only [chainProbability, prob]
  field_simp


lemma descending_succ (n : ℕ) : descending (n+1) = (n+1) :: descending n := by
  simp [descending, List.range'_concat, Nat.add_comm]

lemma head_ne_succ {n : ℕ} {l : List ℕ} (hl : l.Sublist (descending n)) :
    (l.head? == some (n+1)) = false := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have hx : x ≤ n := (mem_descending.mp (hl.subset (by simp))).2
    have he : x ≠ n+1 := by omega
    simp [he]

lemma a_eq_extension (n : ℕ) :
    OMA.S_oeis_a008927.a (n+1) =
      ((descending n).sublists.filter (fun l =>
        OMA.S_oeis_a008927.isStarChain ((n+1)::l))).length := by
  let p := fun l : List ℕ => (l.head? == some (n+1)) && OMA.S_oeis_a008927.isStarChain l
  have hp := (List.sublists_cons_perm_append (n+1) (descending n)).filter p
  have hf : (descending n).sublists.filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l hl
    simp [p, head_ne_succ (List.mem_sublists.mp hl)]
  change (((descending (n+1)).sublists).filter p).length = _
  rw [descending_succ, hp.length_eq, List.filter_append, hf]
  simp only [List.nil_append, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro l hl
  simp [p]

lemma B_succ (n : ℕ) : B (n+1) = B n + OMA.S_oeis_a008927.a (n+1) := by
  rw [a_eq_extension]
  have hp := (List.sublists_cons_perm_append (n+1) (descending n)).filter
    OMA.S_oeis_a008927.isStarChain
  unfold B
  rw [descending_succ, hp.length_eq, List.filter_append, List.length_append,
    List.filter_map, List.length_map]
  rfl

end OEISA008927Proof

end

section

open Filter Asymptotics
open scoped Topology

namespace OEISA008927Proof

theorem final_of_probability_limit
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) * chainProbability n) atTop (𝓝 4)) :
    IsEquivalent atTop (fun n : ℕ => (OMA.S_oeis_a008927.a n : ℝ))
      (fun n : ℕ => (2 : ℝ)^n / (n : ℝ)) := by
  have hB : Tendsto (fun n : ℕ => (n : ℝ) * (B n : ℝ) / (2 : ℝ)^n)
      atTop (𝓝 2) := by
    convert hlim.div_const 2 using 1
    · funext n
      rw [B_probability]
      field_simp
    · norm_num
  have hstep := hB.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) :
      Tendsto (fun n : ℕ => (1 : ℝ) + 1 / n) atTop (𝓝 (1+0)))
  have h := hstep.sub ((hratio.mul hB).div_const 2)
  norm_num only [one_mul, div_self (by norm_num : (2 : ℝ) ≠ 0), show (2:ℝ)-1=1 by norm_num] at h
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp : (2 : ℝ)^n ≠ 0 := by positivity
  have hs : (B (n+1) : ℝ) = (B n : ℝ) + (OMA.S_oeis_a008927.a (n+1) : ℝ) := by
    exact_mod_cast B_succ n
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [hs, pow_succ]
  push_cast
  field_simp
  ring

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

lemma prob_nonneg (n : ℕ) (P : Word n → Prop) : 0 ≤ prob n P := by
  unfold prob
  positivity

lemma prob_mono {n : ℕ} {P Q : Word n → Prop} (h : ∀ w, P w → Q w) :
    prob n P ≤ prob n Q := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (show univ.filter P ⊆ univ.filter Q from by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, h w (mem_filter.mp hw).2⟩)

lemma prob_union_le {n : ℕ} (P Q : Word n → Prop) :
    prob n (fun w => P w ∨ Q w) ≤ prob n P + prob n Q := by
  classical
  rw [prob_eq_average, prob_eq_average, prob_eq_average]
  unfold coinAverage
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro w _
  by_cases hp : P w <;> by_cases hq : Q w <;> simp [hp, hq]

lemma prob_exists_finset_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Word n → Prop) :
    prob n (fun w => ∃ i ∈ s, P i w) ≤ ∑ i ∈ s, prob n (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | @insert i s hi ih =>
    have he : (fun w => ∃ j ∈ insert i s, P j w) =
        (fun w => P i w ∨ ∃ j ∈ s, P j w) := by funext w; simp
    rw [he, Finset.sum_insert hi]
    exact (prob_union_le _ _).trans (by gcongr)

def FixedBits {n : ℕ} (s : Finset (Fin n)) (b w : Word n) : Prop :=
  ∀ i ∈ s, w i = b i

instance {n : ℕ} (s : Finset (Fin n)) (b : Word n) : DecidablePred (FixedBits s b) :=
  fun w => by unfold FixedBits; infer_instance

lemma card_fixedBits {n : ℕ} (s : Finset (Fin n)) (b : Word n)
    [DecidablePred (FixedBits s b)] :
    (Finset.univ.filter (FixedBits s b)).card = 2 ^ (n - s.card) := by
  classical
  let e : {w : Word n // FixedBits s b w} ≃ ({i : Fin n // i ∉ s} → Bool) :=
    { toFun := fun w i => w.val i.val
      invFun := fun f => ⟨fun i => if h : i ∈ s then b i else f ⟨i, h⟩,
        by intro i hi; simp [hi]⟩
      left_inv := by
        intro w
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ s
        · simp [hi, w.property i hi]
        · simp [hi]
      right_inv := by
        intro f
        funext i
        simp [i.property] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_subtype] at hc
  simpa [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_coe] using hc

lemma prob_fixedBits {n : ℕ} (s : Finset (Fin n)) (b : Word n) :
    prob n (FixedBits s b) = (1 / 2 : ℝ) ^ s.card := by
  classical
  rw [prob]
  rw [card_fixedBits]
  push_cast
  rw [one_div_pow]
  apply (div_eq_div_iff (by positivity : (2 : ℝ) ^ n ≠ 0)
    (by positivity : (2 : ℝ) ^ s.card ≠ 0)).mpr
  rw [one_mul, ← pow_add, Nat.sub_add_cancel]
  simpa using Finset.card_le_univ s

lemma prob_selected_constraints {n : ℕ} (P Z : Finset ℕ)
    (hP : P ⊆ Finset.Icc 1 n) (hZ : Z ⊆ Finset.Icc 1 n)
    (hd : Disjoint P Z) :
    prob n (fun w => P ⊆ selected w ∧ Disjoint Z (selected w)) =
      (1 / 2 : ℝ) ^ (P.card + Z.card) := by
  classical
  let s : Finset (Fin n) := univ.filter (fun i => i.val + 1 ∈ P ∪ Z)
  let b : Word n := fun i => decide (i.val + 1 ∈ P)
  have himage : s.image (fun i => i.val + 1) = P ∪ Z := by
    ext d
    constructor
    · rintro hd
      rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro hd
      have hbnd : d ∈ Finset.Icc 1 n :=
        (Finset.mem_union.mp hd).elim (fun h => hP h) (fun h => hZ h)
      have hbnd' := Finset.mem_Icc.mp hbnd
      let i : Fin n := ⟨d - 1, by omega⟩
      have hi : i.val + 1 = d := by dsimp [i]; omega
      exact Finset.mem_image.mpr ⟨i, by simpa [s, hi] using hd, hi⟩
  have hinj : Function.Injective (fun i : Fin n => i.val + 1) := by
    intro i j hij
    apply Fin.ext
    dsimp at hij
    omega
  have hcard : s.card = P.card + Z.card := by
    rw [← Finset.card_image_of_injective s hinj, himage, Finset.card_union_of_disjoint hd]
  have heq : (fun w : Word n => P ⊆ selected w ∧ Disjoint Z (selected w)) =
      FixedBits s b := by
    funext w
    apply propext
    constructor
    · intro h i hi
      have his := (Finset.mem_filter.mp hi).2
      by_cases hp : i.val + 1 ∈ P
      · simpa [b, hp] using (selected_mem w i).mp (h.1 hp)
      · have hz : i.val + 1 ∈ Z := (Finset.mem_union.mp his).resolve_left hp
        have hfalse : w i = false := by
          cases hwi : w i
          · rfl
          · exact False.elim ((Finset.disjoint_left.mp h.2) hz
              ((selected_mem w i).mpr hwi))
        simpa [b, hp] using hfalse
    · intro h
      constructor
      · intro d hd
        have hbnd := Finset.mem_Icc.mp (hP hd)
        let i : Fin n := ⟨d - 1, by omega⟩
        have hi : i.val + 1 = d := by dsimp [i]; omega
        have his : i ∈ s := by simp [s, hi, hd]
        exact mem_selected_iff.mpr ⟨i, by simpa [b, hi, hd] using h i his, hi⟩
      · apply Finset.disjoint_left.mpr
        intro d hz hds
        rcases mem_selected_iff.mp hds with ⟨i, hwi, hi⟩
        have hp : d ∉ P := fun hp => (Finset.disjoint_left.mp hd) hp hz
        have his : i ∈ s := by simp [s, hi, hz]
        have hfalse : w i = false := by simpa [b, hi, hp] using h i his
        simp_all
  rw [heq, prob_fixedBits, hcard]

end OEISA008927Proof

end

section

open Filter Finset
open scoped Topology

namespace OEISA008927Proof

/-- The average survival probability over a uniform grid on `[0,1/2)`. -/
noncomputable def gridAverage (M m : ℕ) : ℝ :=
  (∑ j ∈ Finset.range M, (1 - (j : ℝ) / (2 * M)) ^ m) / M

/-- The elementary integral represented by `gridAverage`. -/
noncomputable def averageMain (m : ℕ) : ℝ :=
  2 / (m + 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ (m + 1))

lemma power_difference_bounds (m : ℕ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    (m + 1 : ℝ) * (x - y) * y ^ m ≤ x ^ (m + 1) - y ^ (m + 1) ∧
      x ^ (m + 1) - y ^ (m + 1) ≤ (m + 1 : ℝ) * (x - y) * x ^ m := by
  have hx : 0 ≤ x := hy.trans hyx
  induction m with
  | zero => simp
  | succ m ih =>
    have hd : 0 ≤ x ^ (m + 1) - y ^ (m + 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _)
    constructor
    · calc
        ((m + 1 : ℕ) + 1 : ℝ) * (x - y) * y ^ (m + 1) =
            y * ((m + 1 : ℝ) * (x - y) * y ^ m) + (x - y) * y ^ (m + 1) := by
          push_cast
          ring
        _ ≤ y * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1) := by
          gcongr
          exact ih.1
        _ ≤ x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1) := by
          gcongr
        _ = x ^ (m + 1 + 1) - y ^ (m + 1 + 1) := by ring
    · calc
        x ^ (m + 1 + 1) - y ^ (m + 1 + 1) =
            x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1) := by ring
        _ ≤ x * ((m + 1 : ℝ) * (x - y) * x ^ m) + (x - y) * x ^ (m + 1) := by
          gcongr
          exact ih.2
        _ = ((m + 1 : ℕ) + 1 : ℝ) * (x - y) * x ^ (m + 1) := by
          push_cast
          ring

lemma gridAverage_bounds {M : ℕ} (hM : 0 < M) (m : ℕ) :
    averageMain m ≤ gridAverage M m ∧ gridAverage M m ≤ averageMain m + 1 / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMr
  have hm : (0 : ℝ) < m + 1 := by positivity
  let f : ℕ → ℝ := fun j => 1 - (j : ℝ) / (2 * M)
  have hf0 : f 0 = 1 := by simp [f]
  have hfM : f M = 1 / 2 := by dsimp [f]; field_simp; ring
  have hstep (j : ℕ) : f j - f (j + 1) = 1 / (2 * M) := by
    dsimp [f]
    push_cast
    ring
  have hfj {j : ℕ} (hj : j ≤ M) : 0 ≤ f j := by
    have hjr : (j : ℝ) ≤ M := by exact_mod_cast hj
    dsimp [f]
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mpr (by linarith)
  have hmono (j : ℕ) : f (j + 1) ≤ f j := by
    rw [← sub_nonneg, hstep]
    positivity
  have hpoint (j : ℕ) (hj : j ∈ Finset.range M) :=
    power_difference_bounds m (hfj (Nat.le_of_lt_succ (Nat.succ_lt_succ (Finset.mem_range.mp hj))))
      (hmono j)
  have hupper :
      (∑ j ∈ range M, (f j ^ (m + 1) - f (j + 1) ^ (m + 1))) ≤
        ((m + 1 : ℝ) / (2 * M)) * ∑ j ∈ range M, f j ^ m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    simpa [hstep, div_eq_mul_inv, mul_assoc] using (hpoint j hj).2
  have hlower :
      ((m + 1 : ℝ) / (2 * M)) * (∑ j ∈ range M, f (j + 1) ^ m) ≤
        ∑ j ∈ range M, (f j ^ (m + 1) - f (j + 1) ^ (m + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    simpa [hstep, div_eq_mul_inv, mul_assoc] using (hpoint j hj).1
  have htel :
      (∑ j ∈ range M, (f j ^ (m + 1) - f (j + 1) ^ (m + 1))) =
        1 - (1 / 2 : ℝ) ^ (m + 1) := by
    rw [Finset.sum_range_sub']
    simp [hf0, hfM]
  have hshift : (∑ j ∈ range M, f (j + 1) ^ m) =
      (∑ j ∈ range M, f j ^ m) - 1 + (1 / 2 : ℝ) ^ m := by
    have ht := Finset.sum_range_sub' (fun j => f j ^ m) M
    rw [Finset.sum_sub_distrib] at ht
    simp only [hf0, hfM, one_pow] at ht
    linarith
  rw [htel] at hlower hupper
  rw [hshift] at hlower
  rw [div_mul_eq_mul_div] at hupper hlower
  have hu := (le_div_iff₀ (show (0 : ℝ) < 2 * M by positivity)).mp hupper
  have hl := (div_le_iff₀ (show (0 : ℝ) < 2 * M by positivity)).mp hlower
  have hmain : averageMain m * (M : ℝ) =
      ((1 - (1 / 2 : ℝ) ^ (m + 1)) * (2 * M)) / (m + 1) := by
    dsimp [averageMain]
    ring
  change averageMain m ≤ (∑ j ∈ range M, f j ^ m) / M ∧
    (∑ j ∈ range M, f j ^ m) / M ≤ averageMain m + 1 / M
  constructor
  · apply (le_div_iff₀ hMr).mpr
    rw [hmain]
    apply (div_le_iff₀ hm).mpr
    simpa [mul_comm] using hu
  · have hp : 0 ≤ (m + 1 : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
    apply (div_le_iff₀ hMr).mpr
    rw [add_mul, hmain, one_div_mul_cancel hM0]
    calc
      _ ≤ (((1 - (1 / 2 : ℝ) ^ (m + 1)) * (2 * M)) + (m + 1)) / (m + 1) := by
        apply (le_div_iff₀ hm).mpr
        nlinarith
      _ = _ := by field_simp

/-- A positive linear growth rate for the number of tested gaps determines the average. -/
lemma averageMain_scaled_tendsto {m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) * averageMain (m n)) atTop (𝓝 (2 / c)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hmtop : Tendsto m atTop atTop :=
    tendsto_natCast_atTop_iff.mp (hn.num hc hm)
  have hratio : Tendsto (fun n : ℕ => ((m n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 c) := by
    simpa only [add_div, add_zero] using hm.add (hn.const_div_atTop (1 : ℝ))
  have hinv : Tendsto (fun n : ℕ => (n : ℝ) / ((m n : ℝ) + 1)) atTop (𝓝 c⁻¹) := by
    simpa only [inv_div] using hratio.inv₀ (ne_of_gt hc)
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (m n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp ((tendsto_add_atTop_nat 1).comp hmtop)
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  convert (hinv.const_mul 2).mul (hone.sub hpow) using 1
  · funext n
    dsimp [averageMain]
    ring
  · simp [div_eq_mul_inv]

/-- A uniform grid whose size grows faster than `n` has the same scaled average as its
integral, whenever the number of tested gaps is asymptotically `c*n`. -/
lemma gridAverage_scaled_tendsto {M m : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hM : ∀ᶠ n : ℕ in atTop, 0 < M n)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hgrid : Tendsto (fun n : ℕ => (n : ℝ) / (M n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * gridAverage (M n) (m n)) atTop (𝓝 (2 / c)) := by
  have hmain := averageMain_scaled_tendsto hc hm
  have hu : Tendsto
      (fun n : ℕ => (n : ℝ) * averageMain (m n) + (n : ℝ) / (M n : ℝ))
      atTop (𝓝 (2 / c)) := by simpa using hmain.add hgrid
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hu
  · filter_upwards [hM] with n hn
    exact mul_le_mul_of_nonneg_left (gridAverage_bounds hn (m n)).1 (Nat.cast_nonneg n)
  · filter_upwards [hM] with n hn
    have h := mul_le_mul_of_nonneg_left (gridAverage_bounds hn (m n)).2
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa only [mul_add, mul_one_div] using h

end OEISA008927Proof

end

section

open Finset Filter
open scoped Topology

namespace OEISA008927Proof

/-- The dyadic mass of the zero bits of a finite word. -/
noncomputable def dyadicMass {n : ℕ} (w : Word n) : ℝ :=
  ∑ i : Fin n, if w i then 0 else (1 / 2 : ℝ) ^ (i.val + 1)

lemma dyadicMass_cons {n : ℕ} (b : Bool) (w : Word n) :
    dyadicMass (Fin.cons b w) = (if b then 0 else (1 / 2 : ℝ)) + dyadicMass w / 2 := by
  classical
  simp only [dyadicMass, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, zero_add, pow_one]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  cases w i <;> simp [pow_succ]
  ring

lemma forbidden_eq_zero_image {n : ℕ} (w : Word n) :
    forbidden w = (Finset.univ.filter fun i => w i = false).image (fun i => i.val + 1) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨hdI, hdS⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hd1, hdn⟩ := Finset.mem_Icc.mp hdI
    let i : Fin n := ⟨d - 1, by omega⟩
    have hid : i.val + 1 = d := by dsimp [i]; omega
    have hiw : w i = false := by
      cases h : w i with
      | false => rfl
      | true => exact False.elim (hdS (hid ▸ (selected_mem w i).mpr h))
    exact Finset.mem_image.mpr ⟨i, by simp [hiw], hid⟩
  · intro hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    have hiw : w i = false := (Finset.mem_filter.mp hi).2
    apply Finset.mem_sdiff.mpr
    constructor
    · simp only [Finset.mem_Icc]
      constructor <;> omega
    · rw [selected_mem]
      simp [hiw]

lemma badMass_forbidden_eq {n : ℕ} (w : Word n) :
    badMass (forbidden w) = dyadicMass w := by
  classical
  rw [badMass, forbidden_eq_zero_image, Finset.sum_image]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    cases w i <;> simp
  · intro i hi j hj hij
    apply Fin.ext
    dsimp at hij
    omega

/-- The zero-bit masses enumerate the uniform dyadic grid exactly once. -/
lemma sum_dyadicMass (n : ℕ) (f : ℝ → ℝ) :
    (∑ w : Word n, f (dyadicMass w)) =
      ∑ j ∈ Finset.range (2 ^ n), f ((j : ℝ) / (2 : ℝ) ^ n) := by
  classical
  induction n generalizing f with
  | zero => simp [dyadicMass]
  | succ n ih =>
    rw [coin_sum_succ]
    simp_rw [dyadicMass_cons]
    simp only [↓reduceIte, Bool.false_eq_true, zero_add]
    rw [Finset.sum_add_distrib, ih (fun x => f (x / 2)),
      ih (fun x => f ((1 / 2 : ℝ) + x / 2))]
    rw [show (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ]; omega,
      Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      congr 1
      rw [pow_succ]
      ring
    · apply Finset.sum_congr rfl
      intro j hj
      congr 1
      push_cast
      rw [pow_succ]
      field_simp

/-- Conditioning the first bit to be selected leaves a uniform grid on `[0,1/2)`. -/
lemma conditional_prefix_average (L : ℕ) (hL : 0 < L) (f : ℝ → ℝ) :
    2 * coinAverage L (fun w =>
      if 1 ∈ selected w then f (badMass (forbidden w)) else 0) =
      (∑ j ∈ Finset.range (2 ^ (L - 1)),
        f ((j : ℝ) / (2 * (2 : ℝ) ^ (L - 1)))) / (2 : ℝ) ^ (L - 1) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  simp only [Nat.succ_sub_one]
  rw [coinAverage, coin_sum_succ]
  have hm (b : Bool) (w : Word n) : 1 ∈ selected (Fin.cons b w) ↔ b = true := by
    simpa using selected_mem (Fin.cons b w) (0 : Fin (n + 1))
  simp_rw [hm, badMass_forbidden_eq, dyadicMass_cons]
  simp only [↓reduceIte, Bool.false_eq_true, zero_add, add_zero]
  rw [sum_dyadicMass n (fun x => f (x / 2))]
  have hsum : (∑ j ∈ Finset.range (2 ^ n), f (((j : ℝ) / (2 : ℝ) ^ n) / 2)) =
      ∑ j ∈ Finset.range (2 ^ n), f ((j : ℝ) / (2 * (2 : ℝ) ^ n)) := by
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    ring
  rw [hsum, pow_succ]
  field_simp

lemma conditional_prefix_survival_average (L m : ℕ) (hL : 0 < L) :
    2 * coinAverage L (fun w =>
      if 1 ∈ selected w then (1 - badMass (forbidden w)) ^ m else 0) =
      gridAverage (2 ^ (L - 1)) m := by
  classical
  rw [conditional_prefix_average L hL (fun x => (1 - x) ^ m)]
  simp only [gridAverage, Nat.cast_pow, Nat.cast_ofNat]

end OEISA008927Proof

end

section

open Filter Finset
open scoped Topology

namespace OEISA008927Proof

noncomputable section

noncomputable def cutIndex (n : ℕ) : ℕ := Nat.log 16 n
def cutL (n : ℕ) : ℕ := 2 ^ cutIndex n
def cutK (n : ℕ) : ℕ := 3 * cutIndex n
def cutR (n : ℕ) : ℕ := 12 ^ cutIndex n
def tailN (n : ℕ) : ℕ := n - cutL n
def lowerGaps (n : ℕ) : ℕ := tailN n / 2 - 2 * cutR n
def upperGaps (n : ℕ) : ℕ := tailN n / 2 + 2 * cutR n

def cutError (n : ℕ) : ℝ := 1000 *
  ((n : ℝ) ^ 2 / (cutR n : ℝ) ^ 4 +
    (1 - (1 / 2 : ℝ) ^ cutK n) ^ lowerGaps n +
    (cutL n : ℝ) * (1 / 2 : ℝ) ^ (2 * cutK n) +
    (n : ℝ) * (1 / 2 : ℝ) ^ cutL n)

lemma cutIndex_tendsto : Tendsto cutIndex atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (16 ^ b)] with n hn
  exact Nat.le_log_of_pow_le (by norm_num : 1 < 16) hn

lemma cutL_tendsto : Tendsto cutL atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp cutIndex_tendsto

lemma cutL_real_tendsto : Tendsto (fun n : ℕ => (cutL n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp cutL_tendsto

lemma cutL_pos (n : ℕ) : 0 < cutL n := by dsimp [cutL]; positivity
lemma cutR_pos (n : ℕ) : 0 < cutR n := by dsimp [cutR]; positivity

lemma cut_power_lower {n : ℕ} (hn : 0 < n) : 16 ^ cutIndex n ≤ n :=
  Nat.pow_log_le_self 16 (Nat.ne_of_gt hn)

lemma cut_power_upper (n : ℕ) : n < 16 * 16 ^ cutIndex n := by
  simpa [cutIndex, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 16) n

lemma cutL_le {n : ℕ} (hn : 0 < n) : cutL n ≤ n :=
  (Nat.pow_le_pow_left (by norm_num : 2 ≤ 16) _).trans (cut_power_lower hn)

lemma cutL_fourth (n : ℕ) : (cutL n : ℝ) ^ 4 = (16 : ℝ) ^ cutIndex n := by
  simp only [cutL, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, Nat.mul_comm (cutIndex n) 4, pow_mul]
  norm_num

lemma n_le_sixteen_cutL_fourth (n : ℕ) : (n : ℝ) ≤ 16 * (cutL n : ℝ) ^ 4 := by
  rw [cutL_fourth]
  exact_mod_cast (cut_power_upper n).le

lemma power_cut_div_n_tendsto {a : ℝ} (ha : 0 ≤ a) (ha16 : a < 16) :
    Tendsto (fun n : ℕ => a ^ cutIndex n / (n : ℝ)) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (a / 16) ^ cutIndex n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ a / 16)
      (by linarith : a / 16 < 1)).comp cutIndex_tendsto
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ hp
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_pow]
  apply div_le_div_of_nonneg_left (pow_nonneg ha _) (by positivity)
  exact_mod_cast cut_power_lower hn

lemma cutL_div_n_tendsto :
    Tendsto (fun n : ℕ => (cutL n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa [cutL] using power_cut_div_n_tendsto (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 16)

lemma cutR_div_n_tendsto :
    Tendsto (fun n : ℕ => (cutR n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa [cutR] using power_cut_div_n_tendsto (by norm_num : (0 : ℝ) ≤ 12)
    (by norm_num : (12 : ℝ) < 16)

lemma tailN_div_n_tendsto :
    Tendsto (fun n : ℕ => (tailN n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub cutL_div_n_tendsto
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [tailN, Nat.cast_sub (cutL_le hn), sub_div]
  rw [div_self (by positivity : (n : ℝ) ≠ 0)]

lemma half_tailN_div_n_tendsto :
    Tendsto (fun n : ℕ => ((tailN n / 2 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / 2)) := by
  have hh : Tendsto (fun n : ℕ => (tailN n : ℝ) / (n : ℝ) / 2)
      atTop (𝓝 (1 / 2)) := tailN_div_n_tendsto.div_const 2
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  have hlo := hh.sub hi
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hh
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hq : tailN n ≤ 2 * (tailN n / 2) + 1 := by omega
    have hqr : (tailN n : ℝ) ≤ 2 * ((tailN n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hq
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr
    field_simp
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hq : 2 * (tailN n / 2) ≤ tailN n := by omega
    have hqr : 2 * ((tailN n / 2 : ℕ) : ℝ) ≤ tailN n := by exact_mod_cast hq
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < n) (by positivity : (0 : ℝ) < n * 2)).mpr
    nlinarith

lemma cut_constraints : ∀ᶠ n in atTop,
    0 < n ∧ 0 < cutK n ∧ cutK n ≤ cutL n ∧ cutL n ≤ tailN n ∧
      8 * cutR n ≤ tailN n := by
  have hL := cutL_div_n_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hR := cutR_div_n_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))
  have hN := tailN_div_n_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hk := cutIndex_tendsto.eventually (eventually_ge_atTop 4)
  filter_upwards [eventually_gt_atTop 0, hL, hR, hN, hk] with n hn hLn hRn hNn hkn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hLi : 4 * cutL n < n := by
    have h := (div_lt_iff₀ hnr).mp hLn
    exact_mod_cast (show 4 * (cutL n : ℝ) < n by linarith)
  have hRi : 32 * cutR n < n := by
    have h := (div_lt_iff₀ hnr).mp hRn
    exact_mod_cast (show 32 * (cutR n : ℝ) < n by linarith)
  have hNi : n < 2 * tailN n := by
    have h := (lt_div_iff₀ hnr).mp hNn
    exact_mod_cast (show (n : ℝ) < 2 * (tailN n : ℝ) by linarith)
  have hKL : cutK n ≤ cutL n := by
    have hgen : ∀ k : ℕ, 4 ≤ k → 3 * k ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    exact hgen (cutIndex n) hkn
  refine ⟨hn, by dsimp [cutK]; omega, hKL, ?_, ?_⟩
  · dsimp [tailN]
    omega
  · omega

lemma lowerGaps_div_n_tendsto :
    Tendsto (fun n : ℕ => (lowerGaps n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h := half_tailN_div_n_tendsto.sub (cutR_div_n_tendsto.const_mul 2)
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [cut_constraints] with n hn
  have hle : 2 * cutR n ≤ tailN n / 2 := by omega
  simp only [lowerGaps, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, sub_div]
  ring

lemma upperGaps_div_n_tendsto :
    Tendsto (fun n : ℕ => (upperGaps n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h := half_tailN_div_n_tendsto.add (cutR_div_n_tendsto.const_mul 2)
  simp only [mul_zero, add_zero] at h
  convert h using 1
  funext n
  simp only [upperGaps, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div]
  ring

lemma n_pow_half_cutL_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ d * (1 / 2 : ℝ) ^ cutL n)
      atTop (𝓝 0) := by
  have hlim := ((tendsto_pow_const_mul_const_pow_of_lt_one (4 * d)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp
      cutL_tendsto).const_mul ((16 : ℝ) ^ d)
  simp only [mul_zero] at hlim
  apply squeeze_zero (fun n => by positivity) _ hlim
  intro n
  calc
    (n : ℝ) ^ d * (1 / 2 : ℝ) ^ cutL n ≤
        (16 * (cutL n : ℝ) ^ 4) ^ d * (1 / 2 : ℝ) ^ cutL n := by
      gcongr
      exact n_le_sixteen_cutL_fourth n
    _ = 16 ^ d * ((cutL n : ℝ) ^ (4 * d) * (1 / 2 : ℝ) ^ cutL n) := by
      rw [mul_pow, pow_mul]
      ring

lemma cut_grid_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) / ((2 ^ (cutL n - 1) : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hlim := (n_pow_half_cutL_tendsto 1).const_mul 2
  simp only [mul_zero, pow_one] at hlim
  apply hlim.congr
  intro n
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (cutL_pos n))
  rw [hl]
  simp only [Nat.succ_sub_one, Nat.cast_pow, Nat.cast_ofNat, pow_succ, one_div_pow]
  field_simp

lemma lower_grid_scaled_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * gridAverage (2 ^ (cutL n - 1)) (lowerGaps n))
      atTop (𝓝 4) := by
  convert gridAverage_scaled_tendsto (by norm_num : (0 : ℝ) < 1 / 2)
    (Eventually.of_forall (fun n : ℕ => by positivity : ∀ n : ℕ, 0 < 2 ^ (cutL n - 1)))
    lowerGaps_div_n_tendsto cut_grid_tendsto using 1
  norm_num

lemma upper_grid_scaled_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * gridAverage (2 ^ (cutL n - 1)) (upperGaps n))
      atTop (𝓝 4) := by
  convert gridAverage_scaled_tendsto (by norm_num : (0 : ℝ) < 1 / 2)
    (Eventually.of_forall (fun n : ℕ => by positivity : ∀ n : ℕ, 0 < 2 ^ (cutL n - 1)))
    upperGaps_div_n_tendsto cut_grid_tendsto using 1
  norm_num

lemma cut_half_identity (n : ℕ) :
    (1 / 2 : ℝ) ^ cutK n = 1 / (cutL n : ℝ) ^ 3 := by
  simp only [cutK, cutL, Nat.cast_pow, Nat.cast_ofNat, one_div_pow, ← pow_mul]
  rw [Nat.mul_comm 3 (cutIndex n)]

lemma scaled_boundary_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * (cutL n : ℝ) * (1 / 2 : ℝ) ^ (2 * cutK n))
      atTop (𝓝 0) := by
  have hlim := cutL_real_tendsto.const_div_atTop (16 : ℝ)
  apply squeeze_zero (fun n => by positivity) _ hlim
  intro n
  have hL : (0 : ℝ) < cutL n := by exact_mod_cast cutL_pos n
  calc
    (n : ℝ) * (cutL n : ℝ) * (1 / 2 : ℝ) ^ (2 * cutK n) ≤
        (16 * (cutL n : ℝ) ^ 4) * (cutL n : ℝ) * (1 / 2 : ℝ) ^ (2 * cutK n) := by
      gcongr
      exact n_le_sixteen_cutL_fourth n
    _ = 16 / (cutL n : ℝ) := by
      rw [Nat.mul_comm 2 (cutK n), pow_mul, cut_half_identity]
      field_simp

lemma scaled_concentration_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 / (cutR n : ℝ) ^ 4) atTop (𝓝 0) := by
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 16 ^ 3 / 12 ^ 4)
    (by norm_num : (16 : ℝ) ^ 3 / 12 ^ 4 < 1)).comp cutIndex_tendsto).const_mul 4096
  simp only [mul_zero] at hlim
  apply squeeze_zero (fun n => by positivity) _ hlim
  intro n
  have hn : (n : ℝ) ≤ 16 * (16 : ℝ) ^ cutIndex n := by exact_mod_cast (cut_power_upper n).le
  change (n : ℝ) ^ 3 / ((12 ^ cutIndex n : ℕ) : ℝ) ^ 4 ≤ _
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  calc
    (n : ℝ) ^ 3 / ((12 : ℝ) ^ cutIndex n) ^ 4 ≤
        (16 * (16 : ℝ) ^ cutIndex n) ^ 3 / ((12 : ℝ) ^ cutIndex n) ^ 4 := by gcongr
    _ = 4096 * ((16 : ℝ) ^ 3 / 12 ^ 4) ^ cutIndex n := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (cutIndex n) 3,
        Nat.mul_comm (cutIndex n) 4, pow_mul, pow_mul, div_pow]
      norm_num
      ring

lemma scaled_bad_prefix_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (1 / 2 : ℝ) ^ cutK n) ^ lowerGaps n)
      atTop (𝓝 0) := by
  have hL4 : Tendsto (fun n : ℕ => (cutL n : ℝ) / 4) atTop atTop :=
    cutL_real_tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hL4).const_mul 4096
  simp only [mul_zero] at he
  have he' : Tendsto (fun n : ℕ => 16 * (cutL n : ℝ) ^ 4 * Real.exp (-(cutL n : ℝ) / 4))
      atTop (𝓝 0) := by
    convert he using 1
    funext n
    dsimp [Function.comp_def]
    ring
  have hm := lowerGaps_div_n_tendsto.eventually
    (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  apply squeeze_zero' _ _ he'
  · exact Eventually.of_forall (fun n => mul_nonneg (Nat.cast_nonneg n)
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1))) _))
  · filter_upwards [eventually_gt_atTop 0, hm] with n hn hmn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : (0 : ℝ) < cutL n := by exact_mod_cast cutL_pos n
    have hmnr : (n : ℝ) / 4 ≤ lowerGaps n := by
      have h := (lt_div_iff₀ hnr).mp hmn
      linarith
    have hnl : (cutL n : ℝ) ^ 4 ≤ n := by
      rw [cutL_fourth]
      exact_mod_cast cut_power_lower hn
    have hprod : (cutL n : ℝ) / 4 ≤ (lowerGaps n : ℝ) * (1 / 2 : ℝ) ^ cutK n := by
      rw [cut_half_identity, mul_one_div]
      apply (le_div_iff₀ (pow_pos hL 3)).mpr
      nlinarith
    have hbase : 0 ≤ 1 - (1 / 2 : ℝ) ^ cutK n :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have hp : (1 - (1 / 2 : ℝ) ^ cutK n) ^ lowerGaps n ≤
        Real.exp (-(cutL n : ℝ) / 4) := by
      calc
        _ ≤ Real.exp (-((1 / 2 : ℝ) ^ cutK n)) ^ lowerGaps n := by
          apply pow_le_pow_left₀ hbase
          linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) ^ cutK n))]
        _ = Real.exp (-((lowerGaps n : ℝ) * (1 / 2 : ℝ) ^ cutK n)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        _ ≤ Real.exp (-(cutL n : ℝ) / 4) := by apply Real.exp_le_exp.mpr; linarith
    calc
      _ ≤ (n : ℝ) * Real.exp (-(cutL n : ℝ) / 4) := by gcongr
      _ ≤ 16 * (cutL n : ℝ) ^ 4 * Real.exp (-(cutL n : ℝ) / 4) := by
        gcongr
        exact n_le_sixteen_cutL_fourth n

lemma cutError_scaled_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * cutError n) atTop (𝓝 0) := by
  have h := (((scaled_concentration_tendsto.add scaled_bad_prefix_tendsto).add
    scaled_boundary_tendsto).add (n_pow_half_cutL_tendsto 2)).const_mul 1000
  simp only [add_zero, mul_zero] at h
  convert h using 1
  funext n
  dsimp [cutError]
  ring

lemma chainProbability_limit_of_sandwich
    (hfinite : ∀ᶠ n in atTop,
      gridAverage (2 ^ (cutL n - 1)) (upperGaps n) - cutError n ≤ chainProbability n ∧
      chainProbability n ≤ gridAverage (2 ^ (cutL n - 1)) (lowerGaps n) + cutError n) :
    Tendsto (fun n : ℕ => (n : ℝ) * chainProbability n) atTop (𝓝 4) := by
  have hl := upper_grid_scaled_tendsto.sub cutError_scaled_tendsto
  have hu := lower_grid_scaled_tendsto.add cutError_scaled_tendsto
  simp only [sub_zero, add_zero] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hfinite] with n hn
    simpa only [mul_sub] using mul_le_mul_of_nonneg_left hn.1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  · filter_upwards [hfinite] with n hn
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hn.2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

end
end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

lemma lower_count_concentration {N R : ℕ} (hR : 0 < R) (hNR : 8*R ≤ N) :
    prob N (fun w => coinCount w ≤ N/2-2*R) ≤
      3 * (N : ℝ)^2 / (R : ℝ)^4 := by
  have hp : (0 : ℝ) < R := by exact_mod_cast hR
  calc
    _ ≤ prob N (fun w => (R : ℝ) ≤ |coinScore w|) := by
      apply prob_mono
      intro w hw
      have hnat : 2 * coinCount w + R ≤ N := by omega
      have hre : 2 * (coinCount w : ℝ) + (R : ℝ) ≤ N := by exact_mod_cast hnat
      have hs : (R : ℝ) ≤ -coinScore w := by rw [coinScore_eq_count]; linarith
      exact hs.trans (neg_le_abs _)
    _ ≤ _ := by
      simpa only [prob, Finset.filter_congr_decidable] using coin_tail_bound N hp

lemma upper_count_concentration {N R : ℕ} (hR : 0 < R) :
    prob N (fun w => N/2+2*R+1 < coinCount w) ≤
      3 * (N : ℝ)^2 / (R : ℝ)^4 := by
  have hp : (0 : ℝ) < R := by exact_mod_cast hR
  calc
    _ ≤ prob N (fun w => (R : ℝ) ≤ |coinScore w|) := by
      apply prob_mono
      intro w hw
      have hnat : N + R ≤ 2 * coinCount w := by omega
      have hre : (N : ℝ) + R ≤ 2 * (coinCount w : ℝ) := by exact_mod_cast hnat
      have hs : (R : ℝ) ≤ coinScore w := by rw [coinScore_eq_count]; linarith
      exact hs.trans (le_abs_self _)
    _ ≤ _ := by
      simpa only [prob, Finset.filter_congr_decidable] using coin_tail_bound N hp

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

def PrefixOnes (K : ℕ) {n : ℕ} (w : Word n) : Prop :=
  Finset.Icc 1 K ⊆ selected w

def ZeroRun (a K : ℕ) {n : ℕ} (w : Word n) : Prop :=
  ∀ z ∈ Finset.Icc (a + 1) (a + K), z ∉ selected w

def GlobalTail (L : ℕ) {n : ℕ} (w : Word n) : Prop :=
  ∀ x y, Gap (selected w) x y → L < x → y - x ≤ L → y - x ∈ selected w

def EligibleTail (L : ℕ) {n : ℕ} (w : Word n) : Prop :=
  1 ∈ selected w ∧ GlobalTail L w

lemma starSet_eligibleTail {n L : ℕ} {w : Word n}
    (h : StarSet (selected w)) : EligibleTail L w := by
  exact ⟨h.1, fun x y hg _ _ => h.2 x y hg⟩

lemma gap_zeroRun {n x y r : ℕ} {w : Word n}
    (hg : Gap (selected w) x y) (hr : r < y - x) : ZeroRun x r w := by
  intro z hz hzs
  have hz' := Finset.mem_Icc.mp hz
  have hy := hg.2.2.2 z hzs (by omega)
  omega

lemma eligible_discrepancy {n K L : ℕ} {w : Word n}
    (hq : PrefixOnes K w) (hr : EligibleTail L w) (hs : ¬ StarSet (selected w)) :
    (∃ a ∈ Finset.Icc K L, a + K ≤ n ∧ ZeroRun a K w) ∨
      (∃ a ∈ Finset.Icc 1 (n - L), ZeroRun a L w) := by
  classical
  have hex : ∃ x y, Gap (selected w) x y ∧ y - x ∉ selected w := by
    by_contra h
    apply hs
    refine ⟨hr.1, ?_⟩
    intro x y hg
    by_contra hb
    exact h ⟨x, y, hg, hb⟩
  rcases hex with ⟨x, y, hg, hb⟩
  have hx := Finset.mem_Icc.mp (selected_subset w hg.1)
  have hy := Finset.mem_Icc.mp (selected_subset w hg.2.1)
  have hgap := hg.2.2.1
  have hd : K < y - x := by
    by_contra hd
    exact hb (hq (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  by_cases hxl : x ≤ L
  · left
    have hkx : K ≤ x := by
      by_contra hh
      have hsucc : x + 1 ∈ selected w :=
        hq (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have h := hg.2.2.2 (x + 1) hsucc (by omega)
      omega
    exact ⟨x, Finset.mem_Icc.mpr ⟨hkx, hxl⟩, by omega, gap_zeroRun hg hd⟩
  · right
    have hdl : L < y - x := by
      by_contra hh
      exact hb (hr.2 x y hg (by omega) (by omega))
    exact ⟨x, Finset.mem_Icc.mpr ⟨hx.1, by omega⟩, gap_zeroRun hg hdl⟩

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

lemma zeroRun_iff {n a K : ℕ} {w : Word n} :
    ZeroRun a K w ↔ Disjoint (Finset.Icc (a + 1) (a + K)) (selected w) := by
  rw [Finset.disjoint_left]
  rfl

lemma prob_zeroRun {n a K : ℕ} (ha : a + K ≤ n) :
    prob n (ZeroRun a K) = (1 / 2 : ℝ) ^ K := by
  classical
  have hz : Finset.Icc (a + 1) (a + K) ⊆ Finset.Icc 1 n := by
    intro z hz
    have hh := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : (Finset.Icc (a + 1) (a + K)).card = K := by
    rw [Nat.card_Icc]
    omega
  have heq : (fun w : Word n => (∅ : Finset ℕ) ⊆ selected w ∧
      Disjoint (Finset.Icc (a + 1) (a + K)) (selected w)) = ZeroRun a K := by
    funext w
    simp only [Finset.empty_subset, true_and, ← zeroRun_iff]
  have h := prob_selected_constraints (n := n) ∅ (Finset.Icc (a + 1) (a + K))
    (by simp) hz (by simp)
  simpa only [heq, Finset.card_empty, zero_add, hc] using h

lemma prob_prefix_zeroRun {n a K : ℕ} (hKa : K ≤ a) (ha : a + K ≤ n) :
    prob n (fun w => PrefixOnes K w ∧ ZeroRun a K w) = (1 / 2 : ℝ) ^ (2 * K) := by
  classical
  have hp : Finset.Icc 1 K ⊆ Finset.Icc 1 n := by
    intro z hz
    have hh := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨hh.1, by omega⟩
  have hz : Finset.Icc (a + 1) (a + K) ⊆ Finset.Icc 1 n := by
    intro z hz
    have hh := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hd : Disjoint (Finset.Icc 1 K) (Finset.Icc (a + 1) (a + K)) := by
    apply Finset.disjoint_left.mpr
    intro z hp hz
    have hh := Finset.mem_Icc.mp hp
    have hz' := Finset.mem_Icc.mp hz
    omega
  have hc : (Finset.Icc (a + 1) (a + K)).card = K := by
    rw [Nat.card_Icc]
    omega
  have heq : (fun w : Word n => Finset.Icc 1 K ⊆ selected w ∧
      Disjoint (Finset.Icc (a + 1) (a + K)) (selected w)) =
      (fun w => PrefixOnes K w ∧ ZeroRun a K w) := by
    funext w
    simp only [PrefixOnes, ← zeroRun_iff]
  have h := prob_selected_constraints (n := n) (Finset.Icc 1 K)
    (Finset.Icc (a + 1) (a + K)) hp hz hd
  simpa only [heq, hc, Nat.card_Icc, Nat.add_sub_cancel, ← two_mul] using h

lemma prob_prefix_early_le {n K L : ℕ} (hK : 1 ≤ K) :
    prob n (fun w => PrefixOnes K w ∧
      ∃ a ∈ Finset.Icc K L, a + K ≤ n ∧ ZeroRun a K w) ≤
      (L : ℝ) * (1 / 2 : ℝ) ^ (2 * K) := by
  classical
  let P : ℕ → Word n → Prop := fun a w =>
    PrefixOnes K w ∧ a + K ≤ n ∧ ZeroRun a K w
  have hpoint (a : ℕ) (ha : a ∈ Finset.Icc K L) :
      prob n (P a) ≤ (1 / 2 : ℝ) ^ (2 * K) := by
    by_cases han : a + K ≤ n
    · calc
        prob n (P a) ≤ prob n (fun w => PrefixOnes K w ∧ ZeroRun a K w) :=
          prob_mono (fun w h => ⟨h.1, h.2.2⟩)
        _ = _ := prob_prefix_zeroRun (Finset.mem_Icc.mp ha).1 han
    · simp [P, han, prob]
  have hcard : (Finset.Icc K L).card ≤ L := by
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ prob n (fun w => ∃ a ∈ Finset.Icc K L, P a w) := by
      apply prob_mono
      rintro w ⟨hq, a, ha, han, hz⟩
      exact ⟨a, ha, hq, han, hz⟩
    _ ≤ ∑ a ∈ Finset.Icc K L, prob n (P a) := prob_exists_finset_le _ _
    _ ≤ ∑ _a ∈ Finset.Icc K L, (1 / 2 : ℝ) ^ (2 * K) :=
      Finset.sum_le_sum hpoint
    _ = ((Finset.Icc K L).card : ℝ) * (1 / 2 : ℝ) ^ (2 * K) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

lemma prob_long_gap_le {n L : ℕ} :
    prob n (fun w => ∃ a ∈ Finset.Icc 1 (n - L), ZeroRun a L w) ≤
      (n : ℝ) * (1 / 2 : ℝ) ^ L := by
  classical
  have hpoint (a : ℕ) (ha : a ∈ Finset.Icc 1 (n - L)) :
      prob n (ZeroRun a L) ≤ (1 / 2 : ℝ) ^ L := by
    have hh := Finset.mem_Icc.mp ha
    exact (prob_zeroRun (by omega : a + L ≤ n)).le
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 (n - L), prob n (ZeroRun a L) :=
      prob_exists_finset_le _ _
    _ ≤ ∑ _a ∈ Finset.Icc 1 (n - L), (1 / 2 : ℝ) ^ L := Finset.sum_le_sum hpoint
    _ = ((n - L : ℕ) : ℝ) * (1 / 2 : ℝ) ^ L := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n L) (by positivity)

lemma prob_starSet_le_eligibleTail (n L : ℕ) :
    prob n (fun w => StarSet (selected w)) ≤ prob n (EligibleTail L) :=
  prob_mono (fun _ h => starSet_eligibleTail h)

lemma badMass_forbidden_lower {K L : ℕ} (hKL : K ≤ L) {w : Word L}
    (hq : ¬ PrefixOnes K w) : (1 / 2 : ℝ) ^ K ≤ badMass (forbidden w) := by
  classical
  have hex : ∃ d ∈ Finset.Icc 1 K, d ∉ selected w := by
    by_contra h
    apply hq
    intro d hd
    by_contra hn
    exact h ⟨d, hd, hn⟩
  rcases hex with ⟨d, hd, hn⟩
  have hdb := Finset.mem_Icc.mp hd
  have hdf : d ∈ forbidden w := by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hdb.1, hdb.2.trans hKL⟩, hn⟩
  calc
    (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ d :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hdb.2
    _ ≤ badMass (forbidden w) :=
      Finset.single_le_sum (fun _ _ => by positivity) hdf

lemma prob_eligibleTail_le {n K L : ℕ} (hK : 1 ≤ K) :
    prob n (EligibleTail L) ≤ prob n (fun w => StarSet (selected w)) +
      prob n (fun w => EligibleTail L w ∧ ¬ PrefixOnes K w) +
      (L : ℝ) * (1 / 2 : ℝ) ^ (2 * K) + (n : ℝ) * (1 / 2 : ℝ) ^ L := by
  classical
  let S : Word n → Prop := fun w => StarSet (selected w)
  let B : Word n → Prop := fun w => EligibleTail L w ∧ ¬ PrefixOnes K w
  let E : Word n → Prop := fun w => PrefixOnes K w ∧
    ∃ a ∈ Finset.Icc K L, a + K ≤ n ∧ ZeroRun a K w
  let T : Word n → Prop := fun w => ∃ a ∈ Finset.Icc 1 (n - L), ZeroRun a L w
  have hcover : prob n (EligibleTail L) ≤ prob n (fun w => S w ∨ B w ∨ E w ∨ T w) := by
    apply prob_mono
    intro w hw
    by_cases hs : S w
    · exact Or.inl hs
    by_cases hq : PrefixOnes K w
    · rcases eligible_discrepancy hq hw hs with he | ht
      · exact Or.inr (Or.inr (Or.inl ⟨hq, he⟩))
      · exact Or.inr (Or.inr (Or.inr ht))
    · exact Or.inr (Or.inl ⟨hw, hq⟩)
  have h1 := prob_union_le (n := n) S (fun w => B w ∨ E w ∨ T w)
  have h2 := prob_union_le (n := n) B (fun w => E w ∨ T w)
  have h3 := prob_union_le (n := n) E T
  have hE := prob_prefix_early_le (n := n) (L := L) hK
  have hT := prob_long_gap_le (n := n) (L := L)
  change prob n E ≤ _ at hE
  change prob n T ≤ _ at hT
  change prob n (EligibleTail L) ≤ prob n S + prob n B + _ + _
  linarith

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

lemma selected_append {L N : ℕ} (u : Word L) (v : Word N) :
    selected (Fin.append u v) = selected u ∪ (selected v).image (fun x => L+x) := by
  classical
  ext d
  constructor
  · intro hd
    rcases mem_selected_iff.mp hd with ⟨i, hi, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      apply mem_union_left
      apply mem_selected_iff.mpr
      exact ⟨i, by simpa using hi, rfl⟩
    | right i =>
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨i.val+1, (selected_mem v i).mpr (by simpa using hi), ?_⟩
      simp [Nat.add_assoc]
  · intro hd
    rcases mem_union.mp hd with hd | hd
    · rcases mem_selected_iff.mp hd with ⟨i, hi, rfl⟩
      apply mem_selected_iff.mpr
      exact ⟨i.castAdd N, by simpa using hi, rfl⟩
    · rcases mem_image.mp hd with ⟨z, hz, hzeq⟩
      subst d
      rcases mem_selected_iff.mp hz with ⟨i, hi, rfl⟩
      apply mem_selected_iff.mpr
      refine ⟨Fin.natAdd L i, by simpa using hi, ?_⟩
      simp [Nat.add_assoc]

lemma selected_append_prefix {L N d : ℕ} (u : Word L) (v : Word N) (hd : d ≤ L) :
    d ∈ selected (Fin.append u v) ↔ d ∈ selected u := by
  rw [selected_append]
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · exact h
    · rcases mem_image.mp h with ⟨z, hz, he⟩
      have hzpos := (mem_Icc.mp (selected_subset v hz)).1
      omega
  · exact mem_union_left _

lemma selected_append_tail {L N d : ℕ} (u : Word L) (v : Word N) (hd : 0 < d) :
    L+d ∈ selected (Fin.append u v) ↔ d ∈ selected v := by
  rw [selected_append]
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · have hh := (mem_Icc.mp (selected_subset u h)).2
      omega
    · rcases mem_image.mp h with ⟨z, hz, he⟩
      have : z = d := by omega
      simpa [this] using hz
  · intro h
    exact mem_union_right _ (mem_image.mpr ⟨d, h, rfl⟩)

lemma gap_append_tail {L N x y : ℕ} (u : Word L) (v : Word N) (hx : 0 < x) :
    Gap (selected (Fin.append u v)) (L+x) (L+y) ↔ Gap (selected v) x y := by
  constructor
  · rintro ⟨hxmem, hymem, hxy, hnext⟩
    have hy : 0 < y := by omega
    refine ⟨(selected_append_tail u v hx).mp hxmem,
      (selected_append_tail u v hy).mp hymem, by omega, ?_⟩
    intro z hz hxz
    have hzpos := (mem_Icc.mp (selected_subset v hz)).1
    have h := hnext (L+z) ((selected_append_tail u v hzpos).mpr hz) (by omega)
    omega
  · rintro ⟨hxmem, hymem, hxy, hnext⟩
    have hy : 0 < y := by omega
    refine ⟨(selected_append_tail u v hx).mpr hxmem,
      (selected_append_tail u v hy).mpr hymem, by omega, ?_⟩
    intro z hz hxz
    have hzpos : 0 < z-L := by omega
    have hzeq : L+(z-L)=z := by omega
    have hzv : z-L ∈ selected v :=
      (selected_append_tail u v hzpos).mp (by simpa [hzeq] using hz)
    have hh := hnext (z-L) hzv (by omega)
    omega

lemma globalTail_append_iff {L N : ℕ} (u : Word L) (v : Word N) :
    GlobalTail L (Fin.append u v) ↔ TailAvoid (forbidden u) v := by
  classical
  constructor
  · intro h x y hg hd
    have hx := (mem_Icc.mp (selected_subset v hg.1)).1
    have hxy := hg.2.2.1
    have hf := mem_sdiff.mp hd
    have hdl := (mem_Icc.mp hf.1).2
    have hdiff : L+y-(L+x)=y-x := by omega
    have hfull := h (L+x) (L+y) ((gap_append_tail u v hx).mpr hg) (by omega)
      (by omega)
    rw [hdiff] at hfull
    have hsmall : y-x ∈ selected u :=
      (selected_append_prefix u v hdl).mp hfull
    exact hf.2 hsmall
  · intro h x y hg hxl hdl
    have hx : 0 < x-L := by omega
    have hxy := hg.2.2.1
    have hxeq : L+(x-L)=x := by omega
    have hyeq : L+(y-L)=y := by omega
    have hgt : Gap (selected v) (x-L) (y-L) :=
      (gap_append_tail u v hx).mp (by simpa [hxeq, hyeq] using hg)
    have hdnot := h (x-L) (y-L) hgt
    have hdiff : (y-L)-(x-L)=y-x := by omega
    rw [hdiff] at hdnot
    have hsmall : y-x ∈ selected u := by
      by_contra hn
      exact hdnot (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, hdl⟩, hn⟩)
    exact (selected_append_prefix u v hdl).mpr hsmall

lemma eligibleTail_append_iff {L N : ℕ} (u : Word L) (v : Word N) (hL : 0 < L) :
    EligibleTail L (Fin.append u v) ↔
      1 ∈ selected u ∧ TailAvoid (forbidden u) v := by
  exact and_congr (selected_append_prefix u v hL) (globalTail_append_iff u v)

lemma prefixOnes_append_iff {K L N : ℕ} (u : Word L) (v : Word N) (hKL : K ≤ L) :
    PrefixOnes K (Fin.append u v) ↔ PrefixOnes K u := by
  constructor <;> intro h d hd
  · exact (selected_append_prefix u v ((mem_Icc.mp hd).2.trans hKL)).mp (h hd)
  · exact (selected_append_prefix u v ((mem_Icc.mp hd).2.trans hKL)).mpr (h hd)

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

def appendWordEquiv (L N : ℕ) : Word L × Word N ≃ Word (L + N) where
  toFun w := Fin.append w.1 w.2
  invFun w := (fun i => w (Fin.castAdd N i), fun i => w (Fin.natAdd L i))
  left_inv := by
    rintro ⟨u, v⟩
    simp only [Fin.append_left, Fin.append_right]
  right_inv := by
    intro w
    exact Fin.append_castAdd_natAdd

lemma coin_sum_append (L N : ℕ) (f : Word (L + N) → ℝ) :
    (∑ w, f w) = ∑ u : Word L, ∑ v : Word N, f (Fin.append u v) := by
  rw [← (appendWordEquiv L N).sum_comp]
  exact Fintype.sum_prod_type _

lemma coinAverage_append (L N : ℕ) (f : Word (L + N) → ℝ) :
    coinAverage (L + N) f =
      coinAverage L (fun u => coinAverage N (fun v => f (Fin.append u v))) := by
  simp only [coinAverage, coin_sum_append, pow_add, ← Finset.sum_div]
  rw [div_div]
  congr 1
  ring

lemma prob_append (L N : ℕ) (P : Word (L + N) → Prop) :
    prob (L + N) P = coinAverage L (fun u => prob N (fun v => P (Fin.append u v))) := by
  classical
  simp_rw [prob_eq_average]
  exact coinAverage_append L N _

lemma coinAverage_mono (n : ℕ) {f g : Word n → ℝ} (h : ∀ w, f w ≤ g w) :
    coinAverage n f ≤ coinAverage n g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun w hw => h w)

lemma coinAverage_nonneg (n : ℕ) {f : Word n → ℝ} (h : ∀ w, 0 ≤ f w) :
    0 ≤ coinAverage n f := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg (fun w hw => h w)

lemma coinAverage_const (n : ℕ) (c : ℝ) : coinAverage n (fun _ => c) = c := by
  simp [coinAverage]

lemma coinAverage_add (n : ℕ) (f g : Word n → ℝ) :
    coinAverage n (fun w => f w + g w) = coinAverage n f + coinAverage n g := by
  simp only [coinAverage, Finset.sum_add_distrib, add_div]

lemma coinAverage_sub (n : ℕ) (f g : Word n → ℝ) :
    coinAverage n (fun w => f w - g w) = coinAverage n f - coinAverage n g := by
  simp only [coinAverage, Finset.sum_sub_distrib, sub_div]

lemma coinAverage_mul_const (n : ℕ) (f : Word n → ℝ) (c : ℝ) :
    coinAverage n (fun w => f w * c) = coinAverage n f * c := by
  simp only [coinAverage, ← Finset.sum_mul]
  ring

lemma coinAverage_const_mul (n : ℕ) (f : Word n → ℝ) (c : ℝ) :
    coinAverage n (fun w => c * f w) = c * coinAverage n f := by
  simp only [coinAverage, ← Finset.mul_sum]
  ring

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

open scoped Classical

private lemma finite_prob_const_and {n : ℕ} (c : Prop) (P : Word n → Prop) :
    prob n (fun w => c ∧ P w) = if c then prob n P else 0 := by
  classical
  by_cases hc : c <;> simp [hc, prob]

lemma prob_eligibleTail_eq {L N : ℕ} (hL : 0 < L) :
    prob (L + N) (EligibleTail L) =
      coinAverage L (fun u => if 1 ∈ selected u then prob N (TailAvoid (forbidden u)) else 0) := by
  classical
  rw [prob_append]
  congr 1
  funext u
  have he : (fun v : Word N => EligibleTail L (Fin.append u v)) =
      (fun v => 1 ∈ selected u ∧ TailAvoid (forbidden u) v) := by
    funext v
    exact propext (eligibleTail_append_iff u v hL)
  rw [he, finite_prob_const_and]
  split_ifs <;> rfl

lemma prob_bad_prefix_eq {K L N : ℕ} (hL : 0 < L) (hKL : K ≤ L) :
    prob (L + N) (fun w => EligibleTail L w ∧ ¬ PrefixOnes K w) =
      coinAverage L (fun u => if 1 ∈ selected u ∧ ¬ PrefixOnes K u then
        prob N (TailAvoid (forbidden u)) else 0) := by
  classical
  rw [prob_append]
  congr 1
  funext u
  have he : (fun v : Word N => EligibleTail L (Fin.append u v) ∧
      ¬ PrefixOnes K (Fin.append u v)) =
      (fun v => (1 ∈ selected u ∧ ¬ PrefixOnes K u) ∧ TailAvoid (forbidden u) v) := by
    funext v
    apply propext
    rw [eligibleTail_append_iff u v hL, prefixOnes_append_iff u v hKL]
    constructor
    · rintro ⟨⟨h1, ht⟩, hq⟩
      exact ⟨⟨h1, hq⟩, ht⟩
    · rintro ⟨⟨h1, hq⟩, ht⟩
      exact ⟨⟨h1, ht⟩, hq⟩
  rw [he, finite_prob_const_and]
  split_ifs <;> rfl

lemma forbidden_mass_le_one {L : ℕ} (w : Word L) : badMass (forbidden w) ≤ 1 := by
  rw [badMass_forbidden_eq]
  induction L with
  | zero => simp [dyadicMass]
  | succ L ih =>
    rw [← Fin.cons_self_tail w, dyadicMass_cons]
    have hh := ih (Fin.tail w)
    cases hb : w 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

lemma finite_chain_sandwich {L N K mlo mhi : ℕ}
    (hL : 0 < L) (hK : 1 ≤ K) (hKL : K ≤ L) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : ∀ u : Word L, (1 - badMass (forbidden u)) ^ mhi - δ ≤
      prob N (TailAvoid (forbidden u)))
    (hhi : ∀ u : Word L, prob N (TailAvoid (forbidden u)) ≤
      (1 - badMass (forbidden u)) ^ mlo + δ) :
    gridAverage (2 ^ (L - 1)) mhi -
        (4 * δ + 2 * (1 - (1 / 2 : ℝ) ^ K) ^ mlo +
          2 * (L : ℝ) * (1 / 2 : ℝ) ^ (2 * K) +
          2 * (L + N : ℝ) * (1 / 2 : ℝ) ^ L) ≤ chainProbability (L + N) ∧
      chainProbability (L + N) ≤ gridAverage (2 ^ (L - 1)) mlo + 2 * δ := by
  classical
  let lo : Word L → ℝ := fun u =>
    if 1 ∈ selected u then (1 - badMass (forbidden u)) ^ mhi else 0
  let hi : Word L → ℝ := fun u =>
    if 1 ∈ selected u then (1 - badMass (forbidden u)) ^ mlo else 0
  let tail : Word L → ℝ := fun u =>
    if 1 ∈ selected u then prob N (TailAvoid (forbidden u)) else 0
  have hlow : coinAverage L lo - δ ≤ coinAverage L tail := by
    have h := coinAverage_mono L (f := fun u => lo u - δ) (g := tail) (by
      intro u
      by_cases hu : 1 ∈ selected u
      · simpa [lo, tail, hu] using hlo u
      · simp [lo, tail, hu, hδ])
    simpa only [coinAverage_sub, coinAverage_const] using h
  have hupp : coinAverage L tail ≤ coinAverage L hi + δ := by
    have h := coinAverage_mono L (f := tail) (g := fun u => hi u + δ) (by
      intro u
      by_cases hu : 1 ∈ selected u
      · simpa [hi, tail, hu] using hhi u
      · simp [hi, tail, hu, hδ])
    simpa only [coinAverage_add, coinAverage_const] using h
  have hlowavg : 2 * coinAverage L lo = gridAverage (2 ^ (L - 1)) mhi :=
    conditional_prefix_survival_average L mhi hL
  have huppavg : 2 * coinAverage L hi = gridAverage (2 ^ (L - 1)) mlo :=
    conditional_prefix_survival_average L mlo hL
  have htail : prob (L + N) (EligibleTail L) = coinAverage L tail :=
    prob_eligibleTail_eq hL
  have hbase : 0 ≤ 1 - (1 / 2 : ℝ) ^ K :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hbad : prob (L + N) (fun w => EligibleTail L w ∧ ¬ PrefixOnes K w) ≤
      (1 - (1 / 2 : ℝ) ^ K) ^ mlo + δ := by
    rw [prob_bad_prefix_eq hL hKL]
    have h := coinAverage_mono L
      (f := fun u => if 1 ∈ selected u ∧ ¬ PrefixOnes K u then
        prob N (TailAvoid (forbidden u)) else 0)
      (g := fun _ => (1 - (1 / 2 : ℝ) ^ K) ^ mlo + δ) (by
      intro u
      by_cases hu : 1 ∈ selected u ∧ ¬ PrefixOnes K u
      · rw [if_pos hu]
        have hmass := badMass_forbidden_lower hKL hu.2
        have hpow : (1 - badMass (forbidden u)) ^ mlo ≤
            (1 - (1 / 2 : ℝ) ^ K) ^ mlo :=
          pow_le_pow_left₀ (sub_nonneg.mpr (forbidden_mass_le_one u)) (by linarith) _
        linarith [hhi u]
      · rw [if_neg hu]
        exact add_nonneg (pow_nonneg hbase _) hδ)
    simpa only [coinAverage_const] using h
  have hboundary := prob_eligibleTail_le (n := L + N) (L := L) hK
  have hupper := prob_starSet_le_eligibleTail (L + N) L
  have hcast : ((L + N : ℕ) : ℝ) = (L + N : ℝ) := by push_cast; rfl
  rw [hcast] at hboundary
  constructor <;> dsimp only [chainProbability] <;> linarith

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

abbrev GapVector (n : ℕ) := Fin (n + 1) → Fin (n + 1)

/-- Independent geometric gaps capped at the first value beyond the word. -/
noncomputable def gapWeight (n : ℕ) (d : Fin (n + 1)) : ℝ :=
  (1 / 2 : ℝ) ^ min (d.val + 1) n

noncomputable def vectorWeight {n : ℕ} (g : GapVector n) : ℝ :=
  ∏ i, gapWeight n (g i)

def gapAt {n : ℕ} (g : GapVector n) (i : ℕ) : ℕ :=
  if h : i < n + 1 then (g ⟨i, h⟩).val + 1 else 1

def gapSum {n : ℕ} (g : GapVector n) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, gapAt g i

noncomputable def gapWord {n : ℕ} (g : GapVector n) : Word n := by
  classical
  exact fun i => decide (∃ k ∈ Icc 1 n, gapSum g k = i.val + 1)

lemma gapAt_pos {n : ℕ} (g : GapVector n) (i : ℕ) : 0 < gapAt g i := by
  simp only [gapAt]
  split_ifs <;> omega

lemma gapSum_zero {n : ℕ} (g : GapVector n) : gapSum g 0 = 0 := by
  simp [gapSum]

lemma gapSum_succ {n : ℕ} (g : GapVector n) (k : ℕ) :
    gapSum g (k + 1) = gapSum g k + gapAt g k := by
  exact Finset.sum_range_succ _ _

lemma gapSum_strictMono {n : ℕ} (g : GapVector n) : StrictMono (gapSum g) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [gapSum_succ]
  exact Nat.lt_add_of_pos_right (gapAt_pos g k)

lemma le_gapSum {n : ℕ} (g : GapVector n) (k : ℕ) : k ≤ gapSum g k := by
  induction k with
  | zero => simp [gapSum_zero]
  | succ k ih => rw [gapSum_succ]; have := gapAt_pos g k; omega

lemma mem_selected_gapWord {n : ℕ} (g : GapVector n) (d : ℕ) :
    d ∈ selected (gapWord g) ↔ ∃ k, 1 ≤ k ∧ gapSum g k = d ∧ d ≤ n := by
  classical
  rw [mem_selected_iff]
  constructor
  · rintro ⟨i, hi, he⟩
    simp only [gapWord, decide_eq_true_eq] at hi
    rcases hi with ⟨k, hk, hki⟩
    exact ⟨k, (mem_Icc.mp hk).1, hki.trans he, by omega⟩
  · rintro ⟨k, hk, hkd, hdn⟩
    have hd : 1 ≤ d := hk.trans ((le_gapSum g k).trans_eq hkd)
    let i : Fin n := ⟨d - 1, by omega⟩
    refine ⟨i, ?_, by dsimp [i]; omega⟩
    simp only [gapWord, decide_eq_true_eq]
    refine ⟨k, mem_Icc.mpr ⟨hk, ?_⟩, ?_⟩
    · exact (le_gapSum g k).trans (hkd.le.trans hdn)
    · dsimp [i]; omega

lemma selected_injective {n : ℕ} : Function.Injective (@selected n) := by
  intro u v huv
  funext i
  have h : u i = true ↔ v i = true := by
    rw [← selected_mem u i, ← selected_mem v i, huv]
  cases hu : u i <;> cases hv : v i <;> simp_all

lemma gapWeight_nonneg (n : ℕ) (d : Fin (n + 1)) : 0 ≤ gapWeight n d := by
  exact pow_nonneg (by norm_num) _

lemma vectorWeight_nonneg {n : ℕ} (g : GapVector n) : 0 ≤ vectorWeight g := by
  exact Finset.prod_nonneg (fun _ _ => gapWeight_nonneg _ _)

lemma gapWeight_of_le {n : ℕ} (d : Fin (n + 1)) (hd : d.val + 1 ≤ n) :
    gapWeight n d = (1 / 2 : ℝ) ^ (d.val + 1) := by
  simp [gapWeight, Nat.min_eq_left hd]

lemma gapWeight_last (n : ℕ) : gapWeight n (Fin.last n) = (1 / 2 : ℝ) ^ n := by
  simp [gapWeight]

lemma sum_gapWeight (n : ℕ) : (∑ d : Fin (n + 1), gapWeight n d) = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hmain : (∑ d : Fin n, gapWeight n d.castSucc) = 1 - (1 / 2 : ℝ) ^ n := by
    have hrewrite (d : Fin n) : gapWeight n d.castSucc = (1 / 2 : ℝ) ^ (d.val + 1) :=
      gapWeight_of_le _ (by simpa only [Fin.val_castSucc] using Nat.succ_le_of_lt d.isLt)
    simp_rw [hrewrite]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) n]
    simp_rw [pow_succ]
    rw [← Finset.sum_mul]
    have hg := geom_sum_mul (1 / 2 : ℝ) n
    nlinarith
  rw [hmain, gapWeight_last]
  ring

lemma vector_cylinder_weight {n : ℕ} (P : Fin (n + 1) → Fin (n + 1) → Prop)
    [∀ i, DecidablePred (P i)] :
    (∑ g ∈ Finset.univ.filter (fun g : GapVector n => ∀ i, P i (g i)), vectorWeight g) =
      ∏ i, ∑ d ∈ Finset.univ.filter (P i), gapWeight n d := by
  classical
  have hs : Finset.univ.filter (fun g : GapVector n => ∀ i, P i (g i)) =
      Fintype.piFinset (fun i => Finset.univ.filter (P i)) := by
    ext g
    simp
  rw [hs]
  exact (Finset.prod_univ_sum _ (fun _ d => gapWeight n d)).symm

lemma sum_vectorWeight (n : ℕ) : (∑ g : GapVector n, vectorWeight g) = 1 := by
  have h := vector_cylinder_weight (n := n) (fun _ _ => True)
  simpa [sum_gapWeight] using h

lemma gapWeight_tail {n r : ℕ} (hr : r ≤ n) :
    (∑ d : Fin (n + 1), if r < d.val + 1 then gapWeight n d else 0) =
      (1 / 2 : ℝ) ^ r := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (if r < (Fin.last n).val + 1 then gapWeight n (Fin.last n) else 0) =
      (1 / 2 : ℝ) ^ n := by simp [gapWeight_last, show r < n + 1 by omega]
  rw [hlast]
  have hmain : (∑ d : Fin n, if r < d.castSucc.val + 1 then gapWeight n d.castSucc else 0) =
      (1 / 2 : ℝ) ^ r - (1 / 2 : ℝ) ^ n := by
    have hp (d : Fin n) : gapWeight n d.castSucc = (1 / 2 : ℝ) ^ (d.val + 1) :=
      gapWeight_of_le _ (by simpa only [Fin.val_castSucc] using Nat.succ_le_of_lt d.isLt)
    simp_rw [hp]
    simp only [Fin.val_castSucc, Nat.lt_succ_iff]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if r ≤ j then (1 / 2 : ℝ) ^ (j + 1) else 0) n]
    rw [← Finset.sum_filter]
    have hs : (Finset.range n).filter (fun j => r ≤ j) = Finset.Ico r n := by
      ext j; simp; omega
    rw [hs]
    have ht (j : ℕ) : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ (j + 1) := by
      rw [pow_succ]
      ring
    calc
      _ = ∑ j ∈ Ico r n, ((1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ (j + 1)) :=
        Finset.sum_congr rfl (fun j _ => ht j)
      _ = _ := by
        simpa only [neg_sub_neg] using (Finset.sum_Ico_sub (fun j => -(1 / 2 : ℝ) ^ j) hr)
  rw [hmain]
  ring

/-- Ordered selected positions, with a zero at the beginning and an end sentinel. -/
noncomputable def wordPosition {n : ℕ} (w : Word n) (j : ℕ) : ℕ :=
  if hz : j = 0 then 0 else
    if h : j ≤ (selected w).card then
      (selected w).orderEmbOfFin rfl ⟨j - 1, by omega⟩
    else n + 1

lemma wordPosition_zero {n : ℕ} (w : Word n) : wordPosition w 0 = 0 := by
  simp [wordPosition]

lemma wordPosition_end {n : ℕ} (w : Word n) :
    wordPosition w ((selected w).card + 1) = n + 1 := by
  simp [wordPosition]

lemma wordPosition_mem {n : ℕ} (w : Word n) {j : ℕ}
    (hj : 1 ≤ j) (hjr : j ≤ (selected w).card) : wordPosition w j ∈ selected w := by
  simp only [wordPosition, show j ≠ 0 by omega, hjr]
  exact Finset.orderEmbOfFin_mem _ _ _

lemma wordPosition_of_mem {n : ℕ} (w : Word n) {d : ℕ} (hd : d ∈ selected w) :
    ∃ j, 1 ≤ j ∧ j ≤ (selected w).card ∧ wordPosition w j = d := by
  let j := (selected w).orderIsoOfFin rfl |>.symm ⟨d, hd⟩
  refine ⟨j.val + 1, by omega, by have := j.isLt; omega, ?_⟩
  have hj : j.val + 1 ≤ (selected w).card := by have := j.isLt; omega
  simp only [wordPosition, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, hj,
    Nat.add_sub_cancel]
  exact congrArg Subtype.val ((selected w).orderIsoOfFin rfl |>.apply_symm_apply ⟨d, hd⟩)

lemma wordPosition_strictMono {n : ℕ} (w : Word n) {i j : ℕ}
    (hij : i < j) (hjr : j ≤ (selected w).card + 1) : wordPosition w i < wordPosition w j := by
  by_cases hi : i = 0
  · subst i
    rw [wordPosition_zero]
    by_cases hj : j ≤ (selected w).card
    · exact (Finset.mem_Icc.mp (selected_subset w (wordPosition_mem w (by omega) hj))).1
    · have he : j = (selected w).card + 1 := by omega
      rw [he, wordPosition_end]
      omega
  · have hi' : i ≤ (selected w).card := by omega
    by_cases hj : j ≤ (selected w).card
    · simp only [wordPosition, hi, hi', show j ≠ 0 by omega, hj]
      apply (selected w).orderEmbOfFin rfl |>.strictMono
      show i - 1 < j - 1
      omega
    · have he : j = (selected w).card + 1 := by omega
      rw [he, wordPosition_end]
      have hm := Finset.mem_Icc.mp (selected_subset w (wordPosition_mem w (by omega) hi'))
      omega

lemma wordPosition_le {n : ℕ} (w : Word n) {j : ℕ} (hj : j ≤ (selected w).card) :
    wordPosition w j ≤ n := by
  by_cases hzero : j = 0
  · simp [hzero, wordPosition_zero]
  · exact (Finset.mem_Icc.mp (selected_subset w (wordPosition_mem w (by omega) hj))).2


lemma selected_card_le {n : ℕ} (w : Word n) : (selected w).card ≤ n := by
  have h := Finset.card_le_card (selected_subset w)
  simpa using h

lemma wordPosition_next_le {n : ℕ} (w : Word n) {j d : ℕ}
    (hj : j < (selected w).card) (hd : d ∈ selected w)
    (hjd : wordPosition w j < d) : wordPosition w (j + 1) ≤ d := by
  rcases wordPosition_of_mem w hd with ⟨k, hk, hkr, hkd⟩
  have hjk : j < k := by
    by_contra hn
    have hkj : k ≤ j := by omega
    rcases lt_or_eq_of_le hkj with hlt | heq
    · have hh := wordPosition_strictMono w hlt (by omega)
      omega
    · rw [heq] at hkd
      omega
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjk) with hlt | heq
  · exact (wordPosition_strictMono w hlt (by omega)).le.trans_eq hkd
  · exact (congrArg (wordPosition w) heq).le.trans hkd.le

lemma wordPosition_last_ge {n : ℕ} (w : Word n) {d : ℕ} (hd : d ∈ selected w) :
    d ≤ wordPosition w (selected w).card := by
  rcases wordPosition_of_mem w hd with ⟨j, hj, hjr, hje⟩
  rcases lt_or_eq_of_le hjr with hlt | heq
  · exact hje.symm.le.trans (wordPosition_strictMono w hlt (by omega)).le
  · simpa [heq] using hje.symm.le

noncomputable abbrev wordGapCondition {n : ℕ} (w : Word n)
    (i d : Fin (n + 1)) : Prop :=
  (i.val < (selected w).card →
    d.val + 1 = wordPosition w (i.val + 1) - wordPosition w i.val) ∧
  (i.val = (selected w).card → n - wordPosition w (selected w).card < d.val + 1)

lemma gapWord_eq_iff {n : ℕ} (g : GapVector n) (w : Word n) :
    gapWord g = w ↔ ∀ i, wordGapCondition w i (g i) := by
  classical
  let r := (selected w).card
  have hr : r ≤ n := selected_card_le w
  have hat (i : Fin (n + 1)) : gapAt g i.val = (g i).val + 1 := by
    simp [gapAt, i.isLt]
  constructor
  · intro hword
    have hs : selected (gapWord g) = selected w := congrArg selected hword
    have hp (j : ℕ) (hj : j ≤ r) : gapSum g j = wordPosition w j := by
      induction j with
      | zero => simp [gapSum_zero, wordPosition_zero]
      | succ j ih =>
        have hjr : j < r := by omega
        have hprev := ih (by omega)
        have hnext : wordPosition w (j + 1) ∈ selected (gapWord g) := by
          rw [hs]
          exact wordPosition_mem w (by omega) hj
        rcases (mem_selected_gapWord g _).mp hnext with ⟨k, hk, hke, hkn⟩
        have hjk : j < k := by
          have hpj := wordPosition_strictMono w (Nat.lt_succ_self j) (by omega)
          rw [← hprev, ← hke] at hpj
          exact (gapSum_strictMono g).lt_iff_lt.mp hpj
        have hsumle : gapSum g (j + 1) ≤ wordPosition w (j + 1) :=
          ((gapSum_strictMono g).monotone (by omega)).trans_eq hke
        have hsum_mem : gapSum g (j + 1) ∈ selected w := by
          rw [← hs, mem_selected_gapWord]
          exact ⟨j + 1, by omega, rfl, hsumle.trans hkn⟩
        have hsumgt : wordPosition w j < gapSum g (j + 1) := by
          rw [← hprev]
          exact gapSum_strictMono g (Nat.lt_succ_self j)
        exact le_antisymm hsumle (wordPosition_next_le w hjr hsum_mem hsumgt)
    have hend : n < gapSum g (r + 1) := by
      by_contra hh
      have hmem : gapSum g (r + 1) ∈ selected w := by
        rw [← hs, mem_selected_gapWord]
        exact ⟨r + 1, by omega, rfl, by omega⟩
      have hle := wordPosition_last_ge w hmem
      change gapSum g (r + 1) ≤ wordPosition w r at hle
      have hgt : gapSum g r < gapSum g (r + 1) :=
        gapSum_strictMono g (Nat.lt_succ_self r)
      rw [hp r le_rfl] at hgt
      omega
    intro i
    constructor
    · intro hi
      have h0 := hp i.val (by exact Nat.le_of_lt hi)
      have h1 := hp (i.val + 1) (by omega)
      rw [gapSum_succ, hat] at h1
      omega
    · intro hi
      change i.val = r at hi
      have hsuc := gapSum_succ g r
      rw [hp r le_rfl, ← hi, hat] at hsuc
      rw [hi] at hsuc
      change n - wordPosition w r < (g i).val + 1
      have hpbound := wordPosition_le w (j := r) le_rfl
      omega
  · intro hcond
    have hp (j : ℕ) (hj : j ≤ r) : gapSum g j = wordPosition w j := by
      induction j with
      | zero => simp [gapSum_zero, wordPosition_zero]
      | succ j ih =>
        have hprev := ih (by omega)
        let i : Fin (n + 1) := ⟨j, by omega⟩
        have hgap := (hcond i).1 (by dsimp [i]; omega)
        have hmono := wordPosition_strictMono w (Nat.lt_succ_self j) (by omega)
        rw [gapSum_succ, hprev]
        have hat' : gapAt g j = (g i).val + 1 := hat i
        rw [hat']
        change (g i).val + 1 = wordPosition w (j + 1) - wordPosition w j at hgap
        change wordPosition w j < wordPosition w (j + 1) at hmono
        change wordPosition w j + ((g i).val + 1) = wordPosition w (j + 1)
        omega
    have hend : n < gapSum g (r + 1) := by
      let i : Fin (n + 1) := ⟨r, by omega⟩
      have hh := (hcond i).2 rfl
      change n - wordPosition w r < (g i).val + 1 at hh
      have hpos := wordPosition_le w (j := r) le_rfl
      rw [gapSum_succ, hp r le_rfl]
      have hat' : gapAt g r = (g i).val + 1 := hat i
      rw [hat']
      omega
    apply selected_injective
    ext d
    rw [mem_selected_gapWord]
    constructor
    · rintro ⟨k, hk, hkd, hdn⟩
      have hkr : k ≤ r := by
        by_contra hh
        have hle := (gapSum_strictMono g).monotone (show r + 1 ≤ k by omega)
        omega
      rw [hp k hkr] at hkd
      exact hkd ▸ wordPosition_mem w hk hkr
    · intro hd
      rcases wordPosition_of_mem w hd with ⟨k, hk, hkr, hkd⟩
      exact ⟨k, hk, (hp k hkr).trans hkd, (mem_Icc.mp (selected_subset w hd)).2⟩


lemma gapWeight_exact {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (∑ x : Fin (n + 1), if x.val + 1 = d then gapWeight n x else 0) =
      (1 / 2 : ℝ) ^ d := by
  classical
  let x : Fin (n + 1) := ⟨d - 1, by omega⟩
  have hx : x.val + 1 = d := by dsimp [x]; omega
  rw [Finset.sum_eq_single x]
  · rw [if_pos hx, gapWeight_of_le x (by omega), hx]
  · intro y _ hy
    apply if_neg
    intro he
    apply hy
    apply Fin.ext
    omega
  · simp

noncomputable def fiberExponent {n : ℕ} (w : Word n) (i : Fin (n + 1)) : ℕ :=
  if i.val < (selected w).card then wordPosition w (i.val + 1) - wordPosition w i.val
  else if i.val = (selected w).card then n - wordPosition w (selected w).card else 0

lemma coordinate_fiber_weight {n : ℕ} (w : Word n) (i : Fin (n + 1)) :
    (∑ d ∈ Finset.univ.filter (wordGapCondition w i), gapWeight n d) =
      (1 / 2 : ℝ) ^ fiberExponent w i := by
  classical
  rw [Finset.sum_filter]
  by_cases hi : i.val < (selected w).card
  · have hne : i.val ≠ (selected w).card := by omega
    simp only [wordGapCondition, hi, hne, true_implies, false_implies, and_true,
      fiberExponent, ↓reduceIte]
    apply gapWeight_exact
    · have hh : wordPosition w i.val < wordPosition w (i.val + 1) :=
        wordPosition_strictMono w (Nat.lt_succ_self _) (by omega)
      omega
    · exact (Nat.sub_le _ _).trans (wordPosition_le w (by omega))
  · by_cases he : i.val = (selected w).card
    · simp only [wordGapCondition, he, Nat.lt_irrefl, false_implies, true_implies, true_and,
        fiberExponent, ↓reduceIte]
      exact gapWeight_tail (Nat.sub_le _ _)
    · simp only [wordGapCondition, hi, he, false_implies, and_self, fiberExponent,
        ↓reduceIte, pow_zero]
      exact sum_gapWeight n

lemma sum_fiberExponent {n : ℕ} (w : Word n) : (∑ i, fiberExponent w i) = n := by
  let r := (selected w).card
  have hr : r ≤ n := selected_card_le w
  have ht (k : ℕ) (hk : k ≤ r) :
      (∑ j ∈ range k, (wordPosition w (j + 1) - wordPosition w j)) = wordPosition w k := by
    induction k with
    | zero => simp [wordPosition_zero]
    | succ k ih =>
      rw [sum_range_succ, ih (by omega)]
      have hm : wordPosition w k < wordPosition w (k + 1) :=
        wordPosition_strictMono w (Nat.lt_succ_self k) (by omega)
      change wordPosition w k + (wordPosition w (k + 1) - wordPosition w k) = wordPosition w (k + 1)
      omega
  unfold fiberExponent
  change (∑ i : Fin (n + 1), if i.val < r then wordPosition w (i.val + 1) - wordPosition w i.val
    else if i.val = r then n - wordPosition w r else 0) = n
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < r then wordPosition w (j + 1) - wordPosition w j
    else if j = r then n - wordPosition w r else 0) (n + 1)]
  have he (j : ℕ) :
      (if j < r then wordPosition w (j + 1) - wordPosition w j
        else if j = r then n - wordPosition w r else 0) =
      (if j < r then wordPosition w (j + 1) - wordPosition w j else 0) +
        (if j = r then n - wordPosition w r else 0) := by
    split_ifs <;> omega
  simp_rw [he]
  rw [sum_add_distrib]
  have hfilter : (range (n + 1)).filter (fun j => j < r) = range r := by
    ext j; simp; omega
  rw [← sum_filter, hfilter, ht r le_rfl]
  have hsingle : (∑ j ∈ range (n + 1), if j = r then n - wordPosition w r else 0) =
      n - wordPosition w r := by simp [show r < n + 1 by omega]
  rw [hsingle]
  have hp := wordPosition_le w (j := r) le_rfl
  omega

lemma gapWord_fiber_weight {n : ℕ} (w : Word n) :
    (∑ g ∈ Finset.univ.filter (fun g : GapVector n => gapWord g = w), vectorWeight g) =
      (1 / 2 : ℝ) ^ n := by
  classical
  simp only [gapWord_eq_iff]
  rw [vector_cylinder_weight (n := n) (wordGapCondition w)]
  simp_rw [coordinate_fiber_weight]
  rw [Finset.prod_pow_eq_pow_sum, sum_fiberExponent]


lemma gapWord_probability {n : ℕ} (P : Word n → Prop) [DecidablePred P] :
    (∑ g ∈ Finset.univ.filter (fun g : GapVector n => P (gapWord g)), vectorWeight g) =
      prob n P := by
  classical
  have h := Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ : Finset (GapVector n)) (Finset.univ.filter P) gapWord vectorWeight
  simp only [gapWord_fiber_weight, Finset.mem_filter, Finset.mem_univ, true_and] at h
  calc
    _ = ((Finset.univ.filter P).card : ℝ) * (1 / 2 : ℝ) ^ n := by simpa using h.symm
    _ = prob n P := by
      unfold prob
      rw [one_div_pow, div_eq_mul_inv]
      congr 2
      · congr 1
        ext w
        simp
      · simp


end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

noncomputable def vectorProb (n : ℕ) (P : GapVector n → Prop) : ℝ := by
  classical
  exact ∑ g ∈ Finset.univ.filter P, vectorWeight g

open scoped Classical in
lemma vectorProb_eq_sum (n : ℕ) (P : GapVector n → Prop) :
    vectorProb n P = ∑ g, if P g then vectorWeight g else 0 := by
  simp [vectorProb, Finset.sum_filter]

lemma vectorProb_nonneg (n : ℕ) (P : GapVector n → Prop) : 0 ≤ vectorProb n P := by
  classical
  exact Finset.sum_nonneg (fun g _ => vectorWeight_nonneg g)

lemma vectorProb_mono {n : ℕ} {P Q : GapVector n → Prop} (h : ∀ g, P g → Q g) :
    vectorProb n P ≤ vectorProb n Q := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro g hg
    exact Finset.mem_filter.mpr ⟨mem_univ _, h g (Finset.mem_filter.mp hg).2⟩
  · intro g hg hgn
    exact vectorWeight_nonneg g

lemma vectorProb_union_le {n : ℕ} (P Q : GapVector n → Prop) :
    vectorProb n (fun g => P g ∨ Q g) ≤ vectorProb n P + vectorProb n Q := by
  classical
  rw [vectorProb_eq_sum, vectorProb_eq_sum, vectorProb_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g hg
  by_cases hp : P g <;> by_cases hq : Q g <;> simp [hp, hq, vectorWeight_nonneg]

lemma vectorProb_true (n : ℕ) : vectorProb n (fun _ => True) = 1 := by
  simp [vectorProb, sum_vectorWeight]

lemma vectorProb_compl {n : ℕ} (P : GapVector n → Prop) :
    vectorProb n (fun g => ¬ P g) = 1 - vectorProb n P := by
  classical
  have h : vectorProb n P + vectorProb n (fun g => ¬ P g) = 1 := by
    rw [vectorProb_eq_sum, vectorProb_eq_sum, ← Finset.sum_add_distrib]
    convert sum_vectorWeight n using 1
    apply Finset.sum_congr rfl
    intro g hg
    by_cases hp : P g <;> simp [hp]
  linarith

lemma gapWeight_bad {n : ℕ} (F : Finset ℕ) (hF : F ⊆ Icc 1 n) :
    (∑ d ∈ Finset.univ.filter (fun d : Fin (n+1) => d.val+1 ∈ F), gapWeight n d) =
      badMass F := by
  classical
  unfold badMass
  apply Finset.sum_bij (fun d _ => d.val+1)
  · intro d hd
    exact (mem_filter.mp hd).2
  · intro a ha b hb hab
    exact Fin.ext (by omega)
  · intro d hd
    have hdn := mem_Icc.mp (hF hd)
    refine ⟨⟨d-1, by omega⟩, ?_, by simp; omega⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simpa [show d-1+1=d by omega] using hd
  · intro d hd
    have hdn := mem_Icc.mp (hF (mem_filter.mp hd).2)
    exact gapWeight_of_le d hdn.2

lemma gapWeight_good {n : ℕ} (F : Finset ℕ) (hF : F ⊆ Icc 1 n) :
    (∑ d ∈ Finset.univ.filter (fun d : Fin (n+1) => d.val+1 ∉ F), gapWeight n d) =
      1 - badMass F := by
  classical
  have hsplit :
      (∑ d ∈ Finset.univ.filter (fun d : Fin (n+1) => d.val+1 ∈ F), gapWeight n d) +
      (∑ d ∈ Finset.univ.filter (fun d : Fin (n+1) => d.val+1 ∉ F), gapWeight n d) = 1 := by
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    convert sum_gapWeight n using 1
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hf : d.val+1 ∈ F <;> simp [hf]
  rw [gapWeight_bad F hF] at hsplit
  linarith


def FirstGapsGood (F : Finset ℕ) (m : ℕ) {n : ℕ} (g : GapVector n) : Prop :=
  ∀ i : Fin (n+1), 1 ≤ i.val → i.val ≤ m → (g i).val+1 ∉ F

lemma vectorProb_firstGapsGood {n m : ℕ} (hm : m ≤ n)
    (F : Finset ℕ) (hF : F ⊆ Icc 1 n) :
    vectorProb n (FirstGapsGood F m) = (1-badMass F)^m := by
  classical
  unfold vectorProb FirstGapsGood
  trans ∏ i : Fin (n+1), ∑ d ∈ Finset.univ.filter (fun d : Fin (n+1) =>
    1 ≤ i.val → i.val ≤ m → d.val+1 ∉ F), gapWeight n d
  · convert vector_cylinder_weight (n := n) (fun i d =>
      1 ≤ i.val → i.val ≤ m → d.val+1 ∉ F) using 1
    congr 1
    ext g
    simp
  · have hfactor (i : Fin (n+1)) :
        (∑ d ∈ Finset.univ.filter (fun d : Fin (n+1) =>
          1 ≤ i.val → i.val ≤ m → d.val+1 ∉ F), gapWeight n d) =
        if 1 ≤ i.val ∧ i.val ≤ m then 1-badMass F else 1 := by
      by_cases h1 : 1 ≤ i.val <;> by_cases h2 : i.val ≤ m <;>
        simp [h1, h2, gapWeight_good F hF, sum_gapWeight]
    simp_rw [hfactor]
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero]
    have hpred (i : Fin n) : (1 ≤ i.succ.val ∧ i.succ.val ≤ m) ↔ i.val < m := by
      simp only [Fin.val_succ]
      omega
    simp_rw [hpred]
    rw [← Finset.prod_filter]
    simp [Fin.card_filter_val_lt, Nat.min_eq_right hm]

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

lemma selected_card_eq_coinCount {n : ℕ} (w : Word n) :
    (selected w).card = coinCount w := by
  classical
  have hinj : Function.Injective (fun i : Fin n => i.val + 1) := by
    intro i j hij
    apply Fin.ext
    dsimp at hij
    omega
  rw [selected, Finset.card_image_of_injective _ hinj]
  simp only [coinCount, Finset.card_filter]

lemma gap_wordPosition {n j : ℕ} (w : Word n) (hj : 1 ≤ j)
    (hjr : j < (selected w).card) :
    Gap (selected w) (wordPosition w j) (wordPosition w (j + 1)) := by
  refine ⟨wordPosition_mem w hj hjr.le,
    wordPosition_mem w (by omega) (by omega),
    wordPosition_strictMono w (by omega) (by omega), ?_⟩
  intro z hz hxz
  exact wordPosition_next_le w hjr hz hxz

lemma gap_eq_wordPosition {n x y : ℕ} (w : Word n)
    (hg : Gap (selected w) x y) :
    ∃ j, 1 ≤ j ∧ j < (selected w).card ∧
      wordPosition w j = x ∧ wordPosition w (j + 1) = y := by
  rcases wordPosition_of_mem w hg.1 with ⟨j, hj, hjr, hjx⟩
  have hjlt : j < (selected w).card := by
    by_contra hnot
    have he : j = (selected w).card := by omega
    have hy := wordPosition_last_ge w hg.2.1
    rw [← he, hjx] at hy
    have hxy := hg.2.2.1
    omega
  have hnxy : wordPosition w (j + 1) ≤ y :=
    wordPosition_next_le w hjlt hg.2.1 (by rw [hjx]; exact hg.2.2.1)
  have hynx : y ≤ wordPosition w (j + 1) := by
    apply hg.2.2.2
    · exact wordPosition_mem w (by omega) (by omega)
    · rw [← hjx]
      exact wordPosition_strictMono w (by omega) (by omega)
  exact ⟨j, hj, hjlt, hjx, le_antisymm hnxy hynx⟩

lemma tailAvoid_firstGaps {n m : ℕ} (_hm : m ≤ n) (F : Finset ℕ) (g : GapVector n)
    (hav : TailAvoid F (gapWord g)) (hcount : m < coinCount (gapWord g)) :
    ∀ i : Fin (n + 1), 1 ≤ i.val → i.val ≤ m → (g i).val + 1 ∉ F := by
  intro i hi him
  have hir : i.val < (selected (gapWord g)).card := by
    rw [selected_card_eq_coinCount]
    omega
  have hg := gap_wordPosition (gapWord g) hi hir
  have hc := ((gapWord_eq_iff g (gapWord g)).mp rfl i).1 hir
  rw [hc]
  exact hav _ _ hg

lemma firstGaps_tailAvoid {n m : ℕ} (_hm : m ≤ n) (F : Finset ℕ) (g : GapVector n)
    (hav : ∀ i : Fin (n + 1), 1 ≤ i.val → i.val ≤ m → (g i).val + 1 ∉ F)
    (hcount : coinCount (gapWord g) ≤ m + 1) : TailAvoid F (gapWord g) := by
  intro x y hg
  rcases gap_eq_wordPosition (gapWord g) hg with ⟨j, hj, hjr, hjx, hjy⟩
  have hrn := selected_card_le (gapWord g)
  let i : Fin (n + 1) := ⟨j, by omega⟩
  have hjm : j ≤ m := by
    rw [selected_card_eq_coinCount] at hjr
    omega
  have hc := ((gapWord_eq_iff g (gapWord g)).mp rfl i).1 hjr
  have hnot := hav i hj hjm
  change (g i).val + 1 = wordPosition (gapWord g) (j + 1) -
    wordPosition (gapWord g) j at hc
  rw [hjy, hjx] at hc
  exact hc ▸ hnot

end OEISA008927Proof

end

section

open Finset

namespace OEISA008927Proof

lemma vectorProb_gapWord {n : ℕ} (P : Word n → Prop) :
    vectorProb n (fun g => P (gapWord g)) = prob n P := by
  classical
  exact gapWord_probability P

/-- Survival requires the first `m` subsequent gaps to be allowed, unless there are too few ones. -/
lemma tailAvoid_upper {n m : ℕ} (hm : m ≤ n)
    (F : Finset ℕ) (hF : F ⊆ Icc 1 n) :
    prob n (TailAvoid F) ≤ (1 - badMass F) ^ m +
      prob n (fun w => coinCount w ≤ m) := by
  classical
  have hsub := vectorProb_mono (n := n)
    (P := fun g => TailAvoid F (gapWord g))
    (Q := fun g => FirstGapsGood F m g ∨ coinCount (gapWord g) ≤ m) (by
      intro g hg
      by_cases hc : m < coinCount (gapWord g)
      · exact Or.inl (tailAvoid_firstGaps hm F g hg hc)
      · exact Or.inr (by omega))
  have hunion := vectorProb_union_le (n := n)
    (FirstGapsGood F m) (fun g => coinCount (gapWord g) ≤ m)
  rw [vectorProb_gapWord] at hsub
  rw [vectorProb_firstGapsGood hm F hF, vectorProb_gapWord (fun w : Word n => coinCount w ≤ m)] at hunion
  exact hsub.trans hunion

/-- Allowed initial gaps suffice for survival unless the word has too many ones. -/
lemma tailAvoid_lower {n m : ℕ} (hm : m ≤ n)
    (F : Finset ℕ) (hF : F ⊆ Icc 1 n) :
    (1 - badMass F) ^ m - prob n (fun w => m + 1 < coinCount w) ≤
      prob n (TailAvoid F) := by
  classical
  have hsub := vectorProb_mono (n := n)
    (P := FirstGapsGood F m)
    (Q := fun g => TailAvoid F (gapWord g) ∨ m + 1 < coinCount (gapWord g)) (by
      intro g hg
      by_cases hc : coinCount (gapWord g) ≤ m + 1
      · exact Or.inl (firstGaps_tailAvoid hm F g hg hc)
      · exact Or.inr (by omega))
  have hunion := vectorProb_union_le (n := n)
    (fun g => TailAvoid F (gapWord g)) (fun g => m + 1 < coinCount (gapWord g))
  rw [vectorProb_firstGapsGood hm F hF] at hsub
  rw [vectorProb_gapWord (TailAvoid F), vectorProb_gapWord (fun w : Word n => m + 1 < coinCount w)] at hunion
  linarith

end OEISA008927Proof

end

section

open Filter Finset
open scoped Topology

namespace OEISA008927Proof

lemma cutoff_finite_sandwich : ∀ᶠ n in atTop,
    gridAverage (2 ^ (cutL n - 1)) (upperGaps n) - cutError n ≤ chainProbability n ∧
    chainProbability n ≤ gridAverage (2 ^ (cutL n - 1)) (lowerGaps n) + cutError n := by
  filter_upwards [cut_constraints] with n hn
  rcases hn with ⟨hn, hK, hKL, hLN, hRN⟩
  have hNle : tailN n ≤ n := Nat.sub_le _ _
  have hlole : lowerGaps n ≤ tailN n := by dsimp [lowerGaps]; omega
  have hhile : upperGaps n ≤ tailN n := by dsimp [upperGaps]; omega
  let δ : ℝ := 3 * ((n : ℝ)^2 / (cutR n : ℝ)^4)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hconc : 3 * (tailN n : ℝ)^2 / (cutR n : ℝ)^4 ≤ δ := by
    dsimp [δ]
    rw [mul_div_assoc]
    gcongr
  have hF (u : Word (cutL n)) : forbidden u ⊆ Icc 1 (tailN n) := by
    intro d hd
    have hh := mem_Icc.mp (mem_sdiff.mp hd).1
    exact mem_Icc.mpr ⟨hh.1, hh.2.trans hLN⟩
  have hlo (u : Word (cutL n)) :
      (1-badMass (forbidden u))^upperGaps n - δ ≤
        prob (tailN n) (TailAvoid (forbidden u)) := by
    have h := tailAvoid_lower hhile (forbidden u) (hF u)
    have hc := (upper_count_concentration (N := tailN n) (cutR_pos n)).trans hconc
    change prob (tailN n) (fun w => upperGaps n + 1 < coinCount w) ≤ δ at hc
    linarith
  have hhi (u : Word (cutL n)) :
      prob (tailN n) (TailAvoid (forbidden u)) ≤
        (1-badMass (forbidden u))^lowerGaps n + δ := by
    have h := tailAvoid_upper hlole (forbidden u) (hF u)
    have hc := (lower_count_concentration (cutR_pos n) hRN).trans hconc
    change prob (tailN n) (fun w => coinCount w ≤ lowerGaps n) ≤ δ at hc
    linarith
  have hf := finite_chain_sandwich (cutL_pos n) hK hKL hδ hlo hhi
  have hsum : cutL n + tailN n = n := by
    dsimp [tailN]
    have := cutL_le hn
    omega
  have hsumR : (cutL n : ℝ) + tailN n = n := by exact_mod_cast hsum
  rw [hsum] at hf
  rw [hsumR] at hf
  have hA : 0 ≤ (n : ℝ)^2 / (cutR n : ℝ)^4 := by positivity
  have hbase : 0 ≤ 1 - (1/2 : ℝ)^cutK n :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hB : 0 ≤ (1-(1/2 : ℝ)^cutK n)^lowerGaps n := pow_nonneg hbase _
  have hC : 0 ≤ (cutL n : ℝ) * (1/2 : ℝ)^(2*cutK n) := by positivity
  have hD : 0 ≤ (n : ℝ) * (1/2 : ℝ)^cutL n := by positivity
  have he : 4*δ + 2*(1-(1/2 : ℝ)^cutK n)^lowerGaps n +
      2*(cutL n : ℝ)*(1/2 : ℝ)^(2*cutK n) +
      2*(n : ℝ)*(1/2 : ℝ)^cutL n ≤ cutError n := by
    dsimp [cutError, δ]
    nlinarith only [hA, hB, hC, hD]
  have he' : 2*δ ≤ cutError n := by
    dsimp [cutError, δ]
    nlinarith only [hA, hB, hC, hD]
  constructor <;> linarith [hf.1, hf.2]

theorem solved :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (OMA.S_oeis_a008927.a n : ℝ))
      (fun n : ℕ => (2 : ℝ)^n / (n : ℝ)) := by
  exact final_of_probability_limit (chainProbability_limit_of_sandwich cutoff_finite_sandwich)

end OEISA008927Proof

end

theorem OMA.solution : type_of% @OMA.S_oeis_a008927.main := by
  exact OEISA008927Proof.solved
