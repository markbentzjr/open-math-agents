import OMAStatements.S_mo_105448

namespace OMA.S_mo_105448Aux

open OMA.S_mo_105448

def zs : Finset ℤ := ((List.range 10).map (fun i : ℕ => (i : ℤ) - 7)).toFinset

lemma mem_zs (a : ℤ) : a ∈ zs ↔ -7 ≤ a ∧ a ≤ 2 := by
  unfold zs
  simp only [List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨(a + 7).toNat, by omega, by omega⟩

def box : Finset (ℤ × ℤ × ℤ × ℤ) := zs ×ˢ zs ×ˢ zs ×ˢ zs

def cnt (n : ℕ) : ℕ :=
  ∑ a ∈ zs, ∑ b ∈ zs, ∑ c ∈ zs, ∑ d ∈ zs, if Q a b c d = (n : ℤ) then 1 else 0

lemma cnt_eq (n : ℕ) : cnt n = (box.filter (fun z => Q z.1 z.2.1 z.2.2.1 z.2.2.2 = (n : ℤ))).card := by
  unfold cnt box
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_product]

def tbl : List ℕ :=
  [0, 1, 1, 2, 3, 5, 2, 6, 5, 7, 5, 12, 6]

lemma sqb (y : ℤ) (hy : y ^ 2 ≤ 620) : -24 ≤ y ∧ y ≤ 24 := by
  constructor <;> nlinarith

lemma r_eq (n : ℕ) (hn : n ≤ 12) : r n = cnt n := by
  rw [cnt_eq]
  unfold r
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨a, b, c, d⟩
  simp only [Set.mem_setOf_eq, Finset.coe_filter, box, Finset.mem_product, mem_zs]
  constructor
  · intro h
    have hQ : Q a b c d ≤ 12 := by rw [h]; exact_mod_cast hn
    unfold Q at hQ h
    have key : (5 * a + 11) ^ 2 + (5 * b + 12) ^ 2 + (5 * c + 13) ^ 2 + (5 * d + 14) ^ 2
        + 25 * (a + b + c + d) ^ 2 = 10 * (13 + (11 * a + 12 * b + 13 * c + 14 * d) +
    5 * (a * a + a * b + a * c + a * d + b * b + b * c + b * d + c * c + c * d + d * d)) + 500 := by ring
    have s1 := sq_nonneg (5 * a + 11)
    have s2 := sq_nonneg (5 * b + 12)
    have s3 := sq_nonneg (5 * c + 13)
    have s4 := sq_nonneg (5 * d + 14)
    have s5 := sq_nonneg (a + b + c + d)
    have ha' := sqb (5 * a + 11) (by linarith)
    have hb' := sqb (5 * b + 12) (by linarith)
    have hc' := sqb (5 * c + 13) (by linarith)
    have hd' := sqb (5 * d + 14) (by linarith)
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;> omega
  · rintro ⟨-, h⟩
    exact h

lemma cnt_0 : cnt 0 = 0 := by decide +kernel

lemma cnt_1 : cnt 1 = 1 := by decide +kernel

lemma cnt_2 : cnt 2 = 1 := by decide +kernel

lemma cnt_3 : cnt 3 = 2 := by decide +kernel

lemma cnt_4 : cnt 4 = 3 := by decide +kernel

lemma cnt_5 : cnt 5 = 5 := by decide +kernel

lemma cnt_6 : cnt 6 = 2 := by decide +kernel

lemma cnt_7 : cnt 7 = 6 := by decide +kernel

lemma cnt_8 : cnt 8 = 5 := by decide +kernel

lemma cnt_9 : cnt 9 = 7 := by decide +kernel

lemma cnt_10 : cnt 10 = 5 := by decide +kernel

lemma cnt_11 : cnt 11 = 12 := by decide +kernel

lemma cnt_12 : cnt 12 = 6 := by decide +kernel

end OMA.S_mo_105448Aux

open OMA.S_mo_105448 OMA.S_mo_105448Aux in
theorem OMA.solution : type_of% @OMA.S_mo_105448.main := by
  have T : (List.range 13).all (fun k => cnt k == tbl.getD k 0) = true := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    intro k hk
    interval_cases k <;> simp [tbl, cnt_0, cnt_1, cnt_2, cnt_3, cnt_4, cnt_5, cnt_6, cnt_7, cnt_8, cnt_9, cnt_10, cnt_11, cnt_12]
  have P : (List.range 13).all (fun m => (List.range 13).all (fun n =>
      !(decide (1 ≤ m) && decide (1 ≤ n) && (m.gcd n == 1) && decide (m * n ≤ 12)) ||
        (tbl.getD (m * n) 0 == tbl.getD m 0 * tbl.getD n 0))) = true := by decide +kernel
  intro m n hm hn hc hmn
  have hm36 : m ≤ 12 := le_trans (Nat.le_mul_of_pos_right m hn) hmn
  have hn36 : n ≤ 12 := le_trans (Nat.le_mul_of_pos_left n hm) hmn
  have tk : ∀ k, k ≤ 12 → cnt k = tbl.getD k 0 := by
    intro k hk
    have := List.all_eq_true.1 T k (List.mem_range.2 (by omega))
    simpa using this
  rw [r_eq _ hmn, r_eq m hm36, r_eq n hn36, tk _ hmn, tk m hm36, tk n hn36]
  have := List.all_eq_true.1 (List.all_eq_true.1 P m (List.mem_range.2 (by omega))) n
    (List.mem_range.2 (by omega))
  have hg : m.gcd n = 1 := hc
  simp [hm, hn, hg, hmn] at this
  exact this
