import OMAStatements.S_mo_222046
import Mathlib

namespace MO222046

open Filter Topology MeasureTheory

def lv (n : ℕ) : ℕ := Nat.log 2 (n + 1)
def kk (n : ℕ) : ℕ := n + 1 - 2 ^ lv n

def I (n : ℕ) : Set ℝ :=
  Set.Icc ((kk n : ℝ) / 2 ^ lv n) (((kk n : ℝ) + 1) / 2 ^ lv n)

noncomputable def F (n : ℕ) : ℝ → ℝ := (I n).indicator 1

lemma hit (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ n, m ≤ n ∧ F n x = 1 := by
  set k : ℕ := min (⌊x * 2 ^ m⌋₊) (2 ^ m - 1) with hk
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hk1 : k ≤ 2 ^ m - 1 := min_le_right _ _
  set n : ℕ := 2 ^ m + k - 1 with hn
  have hn1 : n + 1 = 2 ^ m + k := by omega
  have hlv : lv n = m := by
    unfold lv
    rw [hn1, Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)]
    constructor
    · omega
    · rw [pow_succ]; omega
  have hkk : kk n = k := by unfold kk; rw [hlv, hn1]; omega
  refine ⟨n, ?_, ?_⟩
  · have := Nat.lt_two_pow_self (n := m); omega
  · unfold F
    rw [Set.indicator_of_mem]
    · rfl
    unfold I
    rw [hkk, hlv]
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    constructor
    · rw [div_le_iff₀ h2]
      have hkf : k ≤ ⌊x * 2 ^ m⌋₊ := min_le_left _ _
      have : (k : ℝ) ≤ (⌊x * 2 ^ m⌋₊ : ℝ) := Nat.cast_le.2 hkf
      have := Nat.floor_le (show 0 ≤ x * 2 ^ m by have := hx.1; positivity)
      linarith
    · rw [le_div_iff₀ h2]
      rcases le_total (⌊x * 2 ^ m⌋₊) (2 ^ m - 1) with h | h
      · have hk' : k = ⌊x * 2 ^ m⌋₊ := min_eq_left h
        rw [hk']
        have := Nat.lt_floor_add_one (x * 2 ^ m)
        linarith
      · have hk' : k = 2 ^ m - 1 := min_eq_right h
        rw [hk']
        have : ((2 ^ m - 1 : ℕ) : ℝ) = 2 ^ m - 1 := by
          rw [Nat.cast_sub hp]; push_cast; ring
        rw [this]
        have := hx.2
        nlinarith

lemma no_conv (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ¬ Tendsto (fun n => F n x) atTop (𝓝 0) := by
  intro h
  have := h (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.mem_map, Filter.mem_atTop_sets] at this
  obtain ⟨N, hN⟩ := this
  obtain ⟨n, hn, h1⟩ := hit N x hx
  have := hN n hn
  simp only [Set.mem_preimage, Set.mem_Iio, h1] at this
  norm_num at this

lemma lv_ge (n j : ℕ) (h : 2 ^ j ≤ n) : j ≤ lv n :=
  Nat.le_log_of_pow_le one_lt_two (by omega)

lemma vol_I (n : ℕ) : volume (I n) = (2⁻¹ : ENNReal) ^ lv n := by
  unfold I
  rw [Real.volume_Icc, show ((kk n : ℝ) + 1) / 2 ^ lv n - (kk n : ℝ) / 2 ^ lv n = (1 / 2) ^ lv n by
    rw [← sub_div, add_sub_cancel_left, one_div_pow]]
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

lemma sub_conv (φ : ℕ → ℕ) (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ D : Set ℝ,
    Dense D ∧ ∀ x ∈ D, Tendsto (fun j => F (φ (ψ j)) x) atTop (𝓝 0) := by
  refine ⟨fun j => 2 ^ j, fun a b h => Nat.pow_lt_pow_right (by norm_num) h, ?_⟩
  set s : ℕ → Set ℝ := fun j => I (φ (2 ^ j)) with hs
  have hb : ∀ j, volume (s j) ≤ (2⁻¹ : ENNReal) ^ j := by
    intro j
    simp only [hs]
    rw [vol_I]
    have hj : j ≤ lv (φ (2 ^ j)) := lv_ge _ _ (hφ.id_le _)
    have h1 : (2⁻¹ : ENNReal) ≤ 1 := by norm_num
    first
    | exact pow_le_pow_right_of_le_one₀ (zero_le _) h1 hj
    | exact pow_le_pow_right_of_le_one' h1 hj
  have hsum : ∑' j, volume (s j) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have hnull := measure_limsup_atTop_eq_zero (μ := (volume : Measure ℝ)) hsum
  refine ⟨(limsup s atTop)ᶜ, ?_, ?_⟩
  · rw [dense_iff_inter_open]
    intro U hU hne
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hsub : U ⊆ limsup s atTop := by
      intro x hx
      by_contra hx'
      have : x ∈ U ∩ (limsup s atTop)ᶜ := ⟨hx, hx'⟩
      rw [h] at this
      exact this
    have := measure_mono_null hsub hnull
    exact (hU.measure_pos volume hne).ne' this
  · intro x hx
    have hx' : ¬ ∃ᶠ j in atTop, x ∈ s j := by
      rw [← Filter.mem_limsup_iff_frequently_mem]; exact hx
    rw [Filter.not_frequently] at hx'
    refine tendsto_const_nhds.congr' (hx'.mono fun j hj => ?_)
    show 0 = (I (φ (2 ^ j))).indicator 1 x
    rw [Set.indicator_of_notMem hj]

theorem disproof : ¬ (type_of% @OMA.S_mo_222046.main) := by
  intro h
  obtain ⟨D, hD, hconv⟩ := h F (fun _ => 0) (fun φ hφ => sub_conv φ hφ)
  obtain ⟨x, hxI, hxD⟩ := hD.inter_open_nonempty (Set.Ioo (0 : ℝ) 1) isOpen_Ioo
    (Set.nonempty_Ioo.2 (by norm_num))
  exact no_conv x ⟨hxI.1.le, hxI.2.le⟩ (hconv x hxD)

end MO222046

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222046.main) := MO222046.disproof
