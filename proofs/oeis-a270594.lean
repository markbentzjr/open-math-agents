import OMAStatements.S_oeis_a270594
import Mathlib

/-!
# OEIS A270594: the list of n with a(n) = 1 is incomplete

We show a(66738) = 1: the only triple is x = 22, y = 74, z = 13, since
253 + 74^2 + 247^2 = 66738 with 253 = 22*23/2 and 247 = 13*38/2.
As 66738 is not in the conjectured list, part (i) fails.

Certificate: every solution has -12 <= z <= 13 and 1 <= y <= 258. For each of these
(z, y) pairs the remainder r = 66738 - y^2 - g(z)^2 is either negative, or a binary search
(whose correctness is not needed) returns c with T c <= r < T (c + 1), where T x = x(x+1)/2,
and T c = r only for (z, y) = (13, 74) with c = 22. Strict monotonicity of T then pins x.
-/

namespace OMA.A270594Helpers

/-- The triangular number x(x+1)/2. -/
def T (x : ℕ) : ℕ := x * (x + 1) / 2

theorem T_succ (x : ℕ) : T (x + 1) = T x + (x + 1) := by
  unfold T
  have h : (x + 1) * (x + 1 + 1) = x * (x + 1) + (x + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num)]

theorem T_strictMono : StrictMono T :=
  strictMono_nat_of_lt_succ fun x => by rw [T_succ]; omega

/-- Binary search for the c with T c <= r < T (c + 1); its output is checked, not trusted. -/
def srch : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, lo, _, _ => lo
  | k + 1, lo, hi, r =>
    if T ((lo + hi) / 2) ≤ r then srch k ((lo + hi) / 2) hi r else srch k lo ((lo + hi) / 2) r

/-- The test for one pair (z, y) with z = i - 12. -/
def ok (i y : ℕ) : Bool :=
  let z : ℤ := (i : ℤ) - 12
  let r : ℤ := 66738 - (y : ℤ) ^ 2 - (z * (3 * z - 1) / 2) ^ 2
  let c := srch 12 0 512 r.toNat
  (y == 0) || decide (r < 0) ||
    (decide (T c ≤ r.toNat) && decide (r.toNat < T (c + 1)) &&
      ((T c != r.toNat) || ((i == 25) && (y == 74) && (c == 22))))

theorem check : (List.range 26).all (fun i => (List.range 259).all (fun y => ok i y)) = true := by
  decide +kernel

theorem unique (x y : ℕ) (z : ℤ) (h : OMA.S_oeis_a270594.P 66738 x y z) :
    x = 22 ∧ y = 74 ∧ z = 13 := by
  obtain ⟨hy, he⟩ := h
  push_cast at he
  set g : ℤ := z * (3 * z - 1) / 2 with hg
  have hTx : ((T x : ℕ) : ℤ) = (x : ℤ) * (x + 1) / 2 := by
    unfold T; push_cast; rfl
  have hT0 : (0 : ℤ) ≤ (x : ℤ) * (x + 1) / 2 := by rw [← hTx]; exact Int.natCast_nonneg _
  have hg2 : g ^ 2 ≤ 66738 := by nlinarith
  have hy2 : (y : ℤ) ^ 2 ≤ 66738 := by nlinarith
  have hzlo : -12 ≤ z := by
    by_contra hc
    have hw : 520 ≤ z * (3 * z - 1) := by nlinarith
    have : 260 ≤ g := by omega
    nlinarith
  have hzhi : z ≤ 13 := by
    by_contra hc
    have hw : 574 ≤ z * (3 * z - 1) := by nlinarith
    have : 287 ≤ g := by omega
    nlinarith
  have hyle : y ≤ 258 := by
    by_contra hc
    have : (259 : ℤ) ≤ y := by exact_mod_cast (by omega : 259 ≤ y)
    nlinarith
  obtain ⟨i, hi⟩ : ∃ i : ℕ, z = (i : ℤ) - 12 := ⟨(z + 12).toNat, by omega⟩
  have hi26 : i < 26 := by omega
  have hc := List.all_eq_true.mp (List.all_eq_true.mp check i (List.mem_range.mpr hi26)) y
    (List.mem_range.mpr (by omega))
  simp only [ok] at hc
  rw [← hi, ← hg] at hc
  set r : ℤ := 66738 - (y : ℤ) ^ 2 - g ^ 2 with hr
  have hrx : r = ((T x : ℕ) : ℤ) := by rw [hTx, hr]; linarith
  have hrn : r.toNat = T x := by rw [hrx]; exact Int.toNat_natCast _
  rw [hrn] at hc
  set c := srch 12 0 512 (T x)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at hc
  rcases hc with ((h0 | hneg) | ⟨⟨hlo, hhi⟩, hc⟩)
  · omega
  · rw [hrx] at hneg; exact absurd hneg (not_lt.mpr (Int.natCast_nonneg _))
  · have h1 : c ≤ x := T_strictMono.le_iff_le.mp hlo
    have h2 : x < c + 1 := T_strictMono.lt_iff_lt.mp hhi
    have hxc : x = c := by omega
    rcases hc with hne | ⟨⟨hi25, hy74⟩, hc22⟩
    · exact (hne (by rw [hxc])).elim
    · refine ⟨by omega, hy74, by omega⟩

end OMA.A270594Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270594.main) := by
  intro h
  have hset : {t : ℕ × ℕ × ℤ | OMA.S_oeis_a270594.P 66738 t.1 t.2.1 t.2.2} =
      {((22 : ℕ), (74 : ℕ), (13 : ℤ))} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · exact OMA.A270594Helpers.unique x y z
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨by norm_num, by norm_num⟩
  have ha : OMA.S_oeis_a270594.a 66738 = 1 := by
    unfold OMA.S_oeis_a270594.a
    rw [hset, Set.ncard_singleton]
  have hm := (h 66738 (by norm_num)).2 ha
  revert hm
  decide
