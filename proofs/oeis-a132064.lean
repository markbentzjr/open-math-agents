import OMAStatements.S_oeis_a132064
import Mathlib

-- From index 8 on, the term has leading digit 4 and last digit 1; multiplying by 4 keeps the last digit 4,
-- gives leading digit 1 and one more digit, so reversal restores the invariant. Hence a n has n - 1 digits.

namespace OMA.Rev

open Filter Topology

lemma rev_spec (m k c d : ℕ) (hc1 : 1 ≤ c) (hc : c ≤ 9) (hd : m % 10 = d) (hd0 : 1 ≤ d)
    (h1 : c * 10 ^ k ≤ m) (h2 : m < (c + 1) * 10 ^ k) :
    let r := Nat.ofDigits 10 (Nat.digits 10 m).reverse
    d * 10 ^ k ≤ r ∧ r < (d + 1) * 10 ^ k ∧ r % 10 = c := by
  intro r
  have hp : 0 < 10 ^ k := by positivity
  have hlen : (Nat.digits 10 m).length = k + 1 := by
    apply le_antisymm
    · rw [Nat.digits_length_le_iff (by norm_num)]
      calc m < (c + 1) * 10 ^ k := h2
        _ ≤ 10 * 10 ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = 10 ^ (k + 1) := by ring
    · apply Nat.succ_le_of_lt
      rw [Nat.lt_digits_length_iff (by norm_num)]
      calc 10 ^ k = 1 * 10 ^ k := by ring
        _ ≤ c * 10 ^ k := Nat.mul_le_mul_right _ hc1
        _ ≤ m := h1
  have hdig : ∀ x ∈ Nat.digits 10 m, x < 10 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  have hof : Nat.ofDigits 10 (Nat.digits 10 m) = m := Nat.ofDigits_digits 10 m
  have hr : r = Nat.ofDigits 10 (Nat.digits 10 m).reverse := rfl
  generalize Nat.digits 10 m = l at hlen hdig hof hr
  constructor
  · obtain ⟨x, t, rfl⟩ : ∃ x t, l = x :: t := List.exists_cons_of_length_eq_add_one hlen
    have ht : t.length = k := by simpa using hlen
    have hx : x = d := by
      rw [Nat.ofDigits_cons] at hof
      have := hdig x (by simp)
      omega
    rw [hr, List.reverse_cons, Nat.ofDigits_append, List.length_reverse, ht, hx]
    simp [mul_comm]
  · constructor
    · obtain ⟨x, t, rfl⟩ : ∃ x t, l = x :: t := List.exists_cons_of_length_eq_add_one hlen
      have ht : t.length = k := by simpa using hlen
      have hx : x = d := by
        rw [Nat.ofDigits_cons] at hof
        have := hdig x (by simp)
        omega
      have hlt : Nat.ofDigits 10 t.reverse < 10 ^ t.reverse.length :=
        Nat.ofDigits_lt_base_pow_length (by norm_num) fun y hy => hdig y (by simp_all)
      rw [List.length_reverse, ht] at hlt
      rw [hr, List.reverse_cons, Nat.ofDigits_append, List.length_reverse, ht, hx]
      simp only [Nat.ofDigits_singleton]
      nlinarith
    · obtain ⟨t, x, rfl⟩ : ∃ t x, l = t ++ [x] := by
        have hne : l ≠ [] := by intro h; simp [h] at hlen
        exact ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      have ht : t.length = k := by simpa using hlen
      have hx9 : x < 10 := hdig x (by simp)
      have hlt : Nat.ofDigits 10 t < 10 ^ t.length :=
        Nat.ofDigits_lt_base_pow_length (by norm_num) fun y hy => hdig y (by simp [hy])
      rw [Nat.ofDigits_append, ht, Nat.ofDigits_singleton] at hof
      rw [ht] at hlt
      have hxc : x = c := by
        apply le_antisymm
        · by_contra hcon
          have : (c + 1) * 10 ^ k ≤ 10 ^ k * x := by
            rw [mul_comm (10 ^ k)]; exact Nat.mul_le_mul_right _ (by omega)
          omega
        · by_contra hcon
          have : 10 ^ k * x + 10 ^ k ≤ c * 10 ^ k := by
            calc 10 ^ k * x + 10 ^ k = (x + 1) * 10 ^ k := by ring
              _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
          omega
      rw [hr, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        Nat.ofDigits_cons]
      omega

lemma lim (f : ℕ → ℕ) (c k : ℕ) (hc : 0 < c)
    (h : ∀ j, 10 ^ (j + k) ≤ f (j + (k + c)) ∧ f (j + (k + c)) ≤ 10 ^ (j + (k + c))) :
    Tendsto (fun n : ℕ => (f n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 10) := by
  have hlim : Tendsto (fun n : ℕ => (10 : ℝ) ^ (1 - (c : ℝ) / n)) atTop (𝓝 10) := by
    have h1 : Tendsto (fun n : ℕ => 1 - (c : ℝ) / n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    have h2 := (Real.continuous_const_rpow (show (10 : ℝ) ≠ 0 by norm_num)).tendsto (1 - 0)
    have h3 := h2.comp h1
    rw [sub_zero, Real.rpow_one] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (k + c)] with n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + (k + c) := ⟨n - (k + c), by omega⟩
    have hn0 : ((j + (k + c) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hle : (10 : ℝ) ^ (j + k) ≤ (f (j + (k + c)) : ℝ) := by exact_mod_cast (h j).1
    calc (10 : ℝ) ^ (1 - (c : ℝ) / ((j + (k + c) : ℕ) : ℝ))
        = ((10 : ℝ) ^ (j + k)) ^ ((1 : ℝ) / ((j + (k + c) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          field_simp
          push_cast
          ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hle (by positivity)
  · filter_upwards [eventually_ge_atTop (k + c)] with n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + (k + c) := ⟨n - (k + c), by omega⟩
    have hn0 : ((j + (k + c) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hle : (f (j + (k + c)) : ℝ) ≤ (10 : ℝ) ^ (j + (k + c)) := by exact_mod_cast (h j).2
    calc (f (j + (k + c)) : ℝ) ^ ((1 : ℝ) / ((j + (k + c) : ℕ) : ℝ))
        ≤ ((10 : ℝ) ^ (j + (k + c))) ^ ((1 : ℝ) / ((j + (k + c) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = 10 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hn0, Real.rpow_one]

lemma inv (j : ℕ) : 4 * 10 ^ (j + 6) ≤ OMA.S_oeis_a132064.a (j + 8) ∧ OMA.S_oeis_a132064.a (j + 8) < 5 * 10 ^ (j + 6) ∧
    OMA.S_oeis_a132064.a (j + 8) % 10 = 1 := by
  induction j with
  | zero =>
    have : OMA.S_oeis_a132064.a 8 = 4691011 := by decide +kernel
    simp only [Nat.zero_add, this]
    norm_num
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hs := rev_spec (4 * OMA.S_oeis_a132064.a (j + 8)) (j + 6 + 1) 1 4 (by norm_num) (by norm_num)
      (by omega) (by norm_num) (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
    have hrec : OMA.S_oeis_a132064.a (j + 1 + 8) =
        Nat.ofDigits 10 (Nat.digits 10 (4 * OMA.S_oeis_a132064.a (j + 8))).reverse := by
      rw [show j + 1 + 8 = (j + 7) + 2 by omega, OMA.S_oeis_a132064.a, OMA.S_oeis_a132064.reverse]
    rw [hrec, show j + 1 + 6 = j + 6 + 1 by omega]
    exact hs

end OMA.Rev

theorem OMA.solution : type_of% @OMA.S_oeis_a132064.main := by
  refine OMA.Rev.lim OMA.S_oeis_a132064.a 2 6 (by norm_num) fun j => ?_
  obtain ⟨h1, h2, -⟩ := OMA.Rev.inv j
  have h5 : 5 * 10 ^ (j + 6) ≤ 10 ^ (j + (6 + 2)) := by
    calc 5 * 10 ^ (j + 6) ≤ 10 ^ 2 * 10 ^ (j + 6) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by rw [← pow_add]; congr 1; omega
  show 10 ^ (j + 6) ≤ OMA.S_oeis_a132064.a (j + 8) ∧ OMA.S_oeis_a132064.a (j + 8) ≤ _
  constructor
  · omega
  · exact h2.le.trans h5
