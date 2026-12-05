import FormalConjectures.ErdosProblems.«945»

/-! Short proof of `Erdos945Prop ↔ Erdos945Constant`. -/

open Erdos945 Filter Real Set

theorem OMA.solution : type_of% @Erdos945.erdos_945.variants.equivalence := by
  refine ⟨?_, ?_⟩
  · rintro ⟨O, hO, hF⟩
    obtain ⟨c, hc⟩ := hO.bound
    obtain ⟨Y, hY⟩ := eventually_atTop.mp (hc.and hF)
    let K := max c 0; let C := K + 1
    have hK : 0 ≤ K := le_max_right _ _
    refine ⟨C, by linarith, ?_⟩
    filter_upwards [eventually_ge_atTop (max Y 2),
      (isLittleO_log_rpow_rpow_atTop C zero_lt_one).bound zero_lt_one,
      tendsto_log_atTop.eventually_ge_atTop (2 ^ K + 1)] with x hx hlo hL
    have ⟨hYx, hx2⟩ := max_le_iff.mp hx
    have hL1 : 1 ≤ log x := by linarith [one_le_rpow (by linarith : (1 : ℝ) ≤ 2) hK]
    have hLC : 0 ≤ log x ^ C := rpow_nonneg (by linarith) C
    let y := x + log x ^ C
    obtain ⟨hOy, hFy⟩ := hY y (by linarith)
    have hxy : (⌊x⌋₊ : ℝ) + ⌊log x ^ C⌋₊ ≤ y :=
      add_le_add (Nat.floor_le (by linarith)) (Nat.floor_le hLC)
    by_contra h
    have hm {m} (q : m ∈ Ioc ⌊x⌋₊ (⌊x⌋₊ + ⌊log x ^ C⌋₊)) : (m : ℝ) ∈ Icc x y :=
      ⟨((Nat.floor_lt (by linarith)).mp q.1).le, le_trans (by exact_mod_cast q.2) hxy⟩
    have : (⌊log x ^ C⌋₊ : ℝ) ≤ F y := Nat.cast_le.mpr <| le_csSup
      ⟨⌊y⌋₊, fun _ ⟨n, q, _⟩ => Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      ⟨⌊x⌋₊, hxy, fun a ha b hb t => by_contra fun ab => h ⟨a, b, ab, hm ha, hm hb, t⟩⟩
    have hly : 1 ≤ log y := by linarith [log_le_log (by linarith) (by linarith : x ≤ y)]
    have hy : y ≤ x ^ 2 := by
      rw [rpow_one, norm_of_nonneg hLC, norm_of_nonneg (by linarith)] at hlo; nlinarith
    have : (F y : ℝ) ≤ 2 ^ K * log x ^ K :=
      ((hFy.trans <| rpow_le_rpow_of_exponent_le hly (by simp at hOy; linarith [le_abs_self (O y), le_max_left c 0])).trans <|
        rpow_le_rpow (by linarith) (by simpa [log_pow] using log_le_log (by linarith) hy) hK).trans_eq
        (mul_rpow (by linarith) (by linarith))
    nlinarith [Nat.lt_floor_add_one (log x ^ C), rpow_add_one (by linarith : log x ≠ 0) K, one_le_rpow hL1 hK]
  · rintro ⟨C, hC, h⟩
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h
    let X := max X₀ 1
    have hX0 : X₀ ≤ X := le_max_left _ _
    have hX1 : 1 ≤ X := le_max_right _ _
    refine ⟨fun _ => C + 1, Asymptotics.isBigO_const_const _ one_ne_zero _, ?_⟩
    filter_upwards [eventually_ge_atTop X, tendsto_log_atTop.eventually_ge_atTop (X + 1)] with x hx hL
    have : 0 ≤ log x ^ C := rpow_nonneg (by linarith) C
    have : (F x : ℝ) ≤ X + log x ^ C := (Nat.le_floor_iff (by linarith)).mp <|
      csSup_le' fun k ⟨n, hnk, hinj⟩ => Nat.le_floor <| by_contra fun hc => by
        let u := max ((n : ℝ) + 1) X
        have hu1 : (n : ℝ) + 1 ≤ u := le_max_left _ _
        have huX : X ≤ u := le_max_right _ _
        have : log u ^ C ≤ log x ^ C := rpow_le_rpow (log_nonneg (by linarith))
          (log_le_log (by linarith) (max_le (by linarith) hx)) hC.le
        obtain ⟨a, b, ab, ha, hb, t⟩ := hX₀ u (by linarith)
        have : u ≤ n + X := max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hm {m : ℕ} (q : (m : ℝ) ∈ Icc u (u + log u ^ C)) : m ∈ Ioc n (n + k) := by
          refine ⟨?_, ?_⟩ <;> rify <;> linarith [q.1, q.2]
        exact ab (hinj (hm ha) (hm hb) t)
    nlinarith [rpow_add_one (by linarith : log x ≠ 0) C, one_le_rpow (by linarith : 1 ≤ log x) hC.le]
