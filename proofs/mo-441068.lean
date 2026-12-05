import OMAStatements.S_mo_441068
import Mathlib

namespace MO441068
open Filter Topology

def M (j : ℕ) : ℕ := 2 ^ (j ^ 2)

lemma Mmono {i j : ℕ} (h : i ≤ j) : M i ≤ M j :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left h 2)

open Classical in
noncomputable def a (n : ℕ) : ℝ := if ∃ k, M (2 * k) ≤ n ∧ n < M (2 * k + 1) then 1 else 1 / 2

lemma ha (n : ℕ) : 0 < a n ∧ a n ≤ 1 := by
  unfold a; split_ifs <;> norm_num

lemma ha2 (n : ℕ) : 1 / 2 ≤ a n := by
  unfold a; split_ifs <;> norm_num

lemma a_even (k n : ℕ) (hn : n ∈ Finset.Ico (M (2 * k)) (M (2 * k + 1))) : a n = 1 := by
  rw [Finset.mem_Ico] at hn
  unfold a; rw [if_pos ⟨k, hn⟩]

lemma a_odd (k n : ℕ) (hn : n ∈ Finset.Ico (M (2 * k + 1)) (M (2 * k + 1 + 1))) : a n = 1 / 2 := by
  rw [Finset.mem_Ico] at hn
  unfold a; rw [if_neg]
  rintro ⟨k', h1, h2⟩
  rcases Nat.lt_or_ge k k' with h | h
  · have := Mmono (show 2 * k + 1 + 1 ≤ 2 * k' by omega); omega
  · have := Mmono (show 2 * k' + 1 ≤ 2 * k + 1 by omega); omega

lemma block (s : ℝ) (hs1 : s < 1) (A C : ℕ) (hAC : A ≤ C) :
    (1 - s) * ∑ n ∈ Finset.Ico A C, s ^ n = s ^ A - s ^ C := by
  rw [geom_sum_Ico (ne_of_lt hs1) hAC]
  have : s - 1 ≠ 0 := by intro h; linarith
  field_simp
  ring

lemma summ (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) : Summable (fun n => a n * s ^ n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (ha n).1.le (pow_nonneg hs0 n))
    (fun n => by
      have := (ha n).2
      have := pow_nonneg hs0 n
      nlinarith)
    (summable_geometric_of_lt_one hs0 hs1)

lemma lower (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (A C : ℕ) (hAC : A ≤ C)
    (hB : ∀ n ∈ Finset.Ico A C, a n = 1) :
    1 / 2 + 1 / 2 * (s ^ A - s ^ C) ≤ (1 - s) * ∑' n, a n * s ^ n := by
  have sg := summable_geometric_of_lt_one hs0 hs1
  have sa := summ s hs0 hs1
  set h : ℕ → ℝ := fun n => a n * s ^ n - 1 / 2 * s ^ n with hh
  have hnn : ∀ n, 0 ≤ h n := fun n => by
    have := ha2 n; have := pow_nonneg hs0 n; simp only [hh]; nlinarith
  have hs : Summable h := sa.sub (sg.mul_left (1 / 2))
  have e : ∑' n, a n * s ^ n = 1 / 2 * ∑' n, s ^ n + ∑' n, h n := by
    rw [← tsum_mul_left, ← Summable.tsum_add (sg.mul_left _) hs]
    congr 1; funext n; simp only [hh]; ring
  have le : ∑ n ∈ Finset.Ico A C, h n ≤ ∑' n, h n :=
    Summable.sum_le_tsum _ (fun n _ => hnn n) hs
  have eq : ∑ n ∈ Finset.Ico A C, h n = 1 / 2 * ∑ n ∈ Finset.Ico A C, s ^ n := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [hh, hB n hn]
    ring
  rw [tsum_geometric_of_lt_one hs0 hs1] at e
  have hb := block s hs1 A C hAC
  have h1s : 0 < 1 - s := by linarith
  have k1 : (1 - s) * (1 / 2 * (1 - s)⁻¹) = 1 / 2 := by field_simp
  have k2 : 1 / 2 * (s ^ A - s ^ C) ≤ (1 - s) * ∑' n, h n := by
    rw [← hb]
    calc 1 / 2 * ((1 - s) * ∑ n ∈ Finset.Ico A C, s ^ n)
        = (1 - s) * (1 / 2 * ∑ n ∈ Finset.Ico A C, s ^ n) := by ring
      _ = (1 - s) * ∑ n ∈ Finset.Ico A C, h n := by rw [eq]
      _ ≤ (1 - s) * ∑' n, h n := mul_le_mul_of_nonneg_left le h1s.le
  rw [e, mul_add, k1]
  linarith

lemma upper (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (A C : ℕ) (hAC : A ≤ C)
    (hB : ∀ n ∈ Finset.Ico A C, a n = 1 / 2) :
    (1 - s) * ∑' n, a n * s ^ n ≤ 1 - 1 / 2 * (s ^ A - s ^ C) := by
  have sg := summable_geometric_of_lt_one hs0 hs1
  have sa := summ s hs0 hs1
  set h : ℕ → ℝ := fun n => s ^ n - a n * s ^ n with hh
  have hnn : ∀ n, 0 ≤ h n := fun n => by
    have := (ha n).2; have := pow_nonneg hs0 n; simp only [hh]; nlinarith
  have hs : Summable h := sg.sub sa
  have e : ∑' n, a n * s ^ n = ∑' n, s ^ n - ∑' n, h n := by
    rw [← Summable.tsum_sub sg hs]
    congr 1; funext n; simp only [hh]; ring
  have le : ∑ n ∈ Finset.Ico A C, h n ≤ ∑' n, h n :=
    Summable.sum_le_tsum _ (fun n _ => hnn n) hs
  have eq : ∑ n ∈ Finset.Ico A C, h n = 1 / 2 * ∑ n ∈ Finset.Ico A C, s ^ n := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [hh, hB n hn]
    ring
  rw [tsum_geometric_of_lt_one hs0 hs1] at e
  have hb := block s hs1 A C hAC
  have h1s : 0 < 1 - s := by linarith
  have k1 : (1 - s) * (1 - s)⁻¹ = 1 := by field_simp
  have k2 : 1 / 2 * (s ^ A - s ^ C) ≤ (1 - s) * ∑' n, h n := by
    rw [← hb]
    calc 1 / 2 * ((1 - s) * ∑ n ∈ Finset.Ico A C, s ^ n)
        = (1 - s) * (1 / 2 * ∑ n ∈ Finset.Ico A C, s ^ n) := by ring
      _ = (1 - s) * ∑ n ∈ Finset.Ico A C, h n := by rw [eq]
      _ ≤ (1 - s) * ∑' n, h n := mul_le_mul_of_nonneg_left le h1s.le
  rw [e, mul_sub, k1]
  linarith

noncomputable def sq (j : ℕ) : ℝ := 1 - 1 / (2 : ℝ) ^ (j ^ 2 + j)

lemma sq_lt (j : ℕ) : sq j < 1 := by
  unfold sq; have : (0 : ℝ) < 1 / 2 ^ (j ^ 2 + j) := by positivity
  linarith

lemma sq_nn (j : ℕ) : 0 ≤ sq j := by
  unfold sq
  have : (1 : ℝ) ≤ 2 ^ (j ^ 2 + j) := one_le_pow₀ (by norm_num)
  have : 1 / (2 : ℝ) ^ (j ^ 2 + j) ≤ 1 := by rw [div_le_one (by positivity)]; exact this
  linarith

lemma sA (j : ℕ) : 1 - 1 / (2 : ℝ) ^ j ≤ sq j ^ M j := by
  have hb := one_add_mul_le_pow (a := -(1 / (2 : ℝ) ^ (j ^ 2 + j)))
    (by have : 1 / (2 : ℝ) ^ (j ^ 2 + j) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        linarith) (M j)
  have e1 : (1 : ℝ) + -(1 / 2 ^ (j ^ 2 + j)) = sq j := by unfold sq; ring
  have e2 : ((M j : ℕ) : ℝ) * -(1 / (2 : ℝ) ^ (j ^ 2 + j)) = -(1 / 2 ^ j) := by
    unfold M; push_cast; rw [pow_add]; field_simp
  rw [e1, e2] at hb
  linarith

lemma sC (j : ℕ) : sq j ^ M (j + 1) ≤ 1 / (2 : ℝ) ^ (j + 1) := by
  set n : ℝ := (2 : ℝ) ^ (j ^ 2 + j) with hn
  have hnpos : 0 < n := by positivity
  have h1 : sq j ≤ Real.exp (-(1 / n)) := by
    have := Real.add_one_le_exp (-(1 / n)); unfold sq; rw [← hn]; linarith
  have h2 : sq j ^ M (j + 1) ≤ Real.exp (-(1 / n)) ^ M (j + 1) :=
    pow_le_pow_left₀ (sq_nn j) h1 _
  rw [← Real.exp_nat_mul] at h2
  have e : ((M (j + 1) : ℕ) : ℝ) * -(1 / n) = -((2 : ℝ) ^ (j + 1)) := by
    unfold M; push_cast
    rw [hn, show (j + 1) ^ 2 = (j ^ 2 + j) + (j + 1) by ring, pow_add]
    field_simp
  rw [e] at h2
  have h3 : Real.exp (-((2 : ℝ) ^ (j + 1))) ≤ 1 / (2 : ℝ) ^ (j + 1) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have := Real.add_one_le_exp ((2 : ℝ) ^ (j + 1))
    linarith
  linarith

lemma pow_bd (j : ℕ) (hj : 2 ≤ j) : 1 / (2 : ℝ) ^ j ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  calc (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj

noncomputable def F (s : ℝ) : ℝ := (1 - s) * ∑' n, a n * s ^ n

lemma F_even (k : ℕ) (hk : 1 ≤ k) : 13 / 16 ≤ F (sq (2 * k)) := by
  have hl := lower (sq (2 * k)) (sq_nn _) (sq_lt _) (M (2 * k)) (M (2 * k + 1))
    (Mmono (by omega)) (fun n hn => a_even k n hn)
  have hA := sA (2 * k)
  have hC := sC (2 * k)
  have b1 := pow_bd (2 * k) (by omega)
  have b2 := pow_bd (2 * k + 1) (by omega)
  have b3 : 1 / (2 : ℝ) ^ (2 * k + 1) ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold F
  linarith

lemma F_odd (k : ℕ) (hk : 1 ≤ k) : F (sq (2 * k + 1)) ≤ 19 / 32 := by
  have hu := upper (sq (2 * k + 1)) (sq_nn _) (sq_lt _) (M (2 * k + 1)) (M (2 * k + 1 + 1))
    (Mmono (by omega)) (fun n hn => a_odd k n hn)
  have hA := sA (2 * k + 1)
  have hC := sC (2 * k + 1)
  have b1 : 1 / (2 : ℝ) ^ (2 * k + 1) ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have b2 : 1 / (2 : ℝ) ^ (2 * k + 1 + 1) ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * k + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold F
  linarith

lemma sq_tend : Tendsto sq atTop (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_, Eventually.of_forall sq_lt⟩
  have h : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j ^ 2 + j)) atTop (𝓝 0) := by
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    apply tendsto_atTop_mono (fun j => Nat.le_add_left j (j ^ 2)) tendsto_id
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at this
  refine this.congr (fun j => ?_)
  unfold sq; rw [one_div_pow]

theorem disproof : ¬ (type_of% @OMA.S_mo_441068.main) := by
  intro h
  obtain ⟨L, hL⟩ := h a ha
  have h2 : Tendsto (fun j => F (sq j)) atTop (𝓝 L) := hL.comp sq_tend
  have tev : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩
  have tod : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩
  have he := h2.comp tev
  have ho := h2.comp tod
  have l1 : 13 / 16 ≤ L := ge_of_tendsto he (by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact F_even k hk)
  have l2 : L ≤ 19 / 32 := le_of_tendsto ho (by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact F_odd k hk)
  linarith

end MO441068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441068.main) := MO441068.disproof
