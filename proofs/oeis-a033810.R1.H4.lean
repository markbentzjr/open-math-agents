import OMAReductions.R_oeis_a033810_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

namespace BirthdayFinite
open Finset
noncomputable def pDistinct (n k : ℕ) : ℝ := ∏ i ∈ range k, ((n : ℝ) - i) / n

noncomputable def formula (n : ℕ) : ℝ :=
  let L := Real.log 2
  let x := Real.sqrt (2*n*L)
  x + (3-2*L)/6 + (9-4*L^2)/(72*x) - 2*L^2/(135*n)

private def L : ℚ := 6931471803/10000000000
private def U : ℚ := 6931471808/10000000000
private def low (n : ℕ) : ℚ := (Nat.sqrt (2*n*6931471803*100) : ℚ)/1000000
private def high (n : ℕ) : ℚ := (Nat.sqrt (2*n*6931471808*100)+1 : ℕ)/1000000
private def lower (n : ℕ) : ℚ :=
  low n + (3-2*U)/6 + (9-4*U^2)/(72*high n) - 2*U^2/(135*n)
private def upper (n : ℕ) : ℚ :=
  high n + (3-2*L)/6 + (9-4*L^2)/(72*low n) - 2*L^2/(135*n)
private def K (n : ℕ) : ℕ := (⌈upper n⌉ : ℤ).toNat

private def Check (n : ℕ) : Prop :=
    0 < low n ∧ low n^2 ≤ 2*n*L ∧ 2*n*U ≤ high n^2 ∧ 0 ≤ high n ∧
    (K n : ℚ)-1 < lower n ∧ upper n ≤ K n ∧
    2*n.descFactorial (K n) ≤ n^(K n) ∧ n^(K n-1) < 2*n.descFactorial (K n-1)
private instance (n : ℕ) : Decidable (Check n) := by unfold Check; infer_instance

private theorem analytic {n : ℕ} (hn : 1 ≤ n) (hc : Check n) : ⌈formula n⌉ = (K n : ℤ) := by
  obtain ⟨hlo,hs₁,hs₂,hhi,h₁,h₂,-,-⟩ := hc
  let lo : ℝ := low n
  let hi : ℝ := high n
  let l : ℝ := L
  let u : ℝ := U
  let x := Real.sqrt (2*(n:ℝ)*Real.log 2)
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hlogL : l ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9.le
    norm_num [l,L] at *; assumption
  have hlogU : Real.log 2 ≤ u := by
    have h := Real.log_two_lt_d9.le
    norm_num [u,U] at *; assumption
  have hl0 : 0 ≤ l := by norm_num [l,L]
  have hlg0 : 0 ≤ Real.log 2 := by linarith
  have hU0 : 0 ≤ u := by norm_num [u,U]
  have hlo' : 0 < lo := by dsimp only [lo,hi,l,u]; exact_mod_cast hlo
  have hhi' : 0 ≤ hi := by dsimp only [lo,hi,l,u]; exact_mod_cast hhi
  have hsql : lo^2 ≤ 2*(n:ℝ)*l := by dsimp only [lo,hi,l,u]; exact_mod_cast hs₁
  have hsqu : 2*(n:ℝ)*u ≤ hi^2 := by dsimp only [lo,hi,l,u]; exact_mod_cast hs₂
  have hxl : lo ≤ x := Real.le_sqrt_of_sq_le
    (hsql.trans (mul_le_mul_of_nonneg_left hlogL (by positivity)))
  have hxu : x ≤ hi := (Real.sqrt_le_iff).mpr
    ⟨hhi', (mul_le_mul_of_nonneg_left hlogU (by positivity)).trans hsqu⟩
  have hx : 0 < x := hlo'.trans_le hxl
  have hlsq : l^2 ≤ (Real.log 2)^2 := by gcongr
  have husq : (Real.log 2)^2 ≤ u^2 := by gcongr
  have hu9 : 0 ≤ 9-4*u^2 := by norm_num [u,U]
  have hld : (9-4*u^2)/(72*hi) ≤ (9-4*(Real.log 2)^2)/(72*x) := by
    apply div_le_div₀ (by linarith) (by linarith) (by positivity)
    linarith
  have hud : (9-4*(Real.log 2)^2)/(72*x) ≤ (9-4*l^2)/(72*lo) := by
    apply div_le_div₀ (by linarith) (by linarith) (by positivity)
    linarith
  have hlastl : 2*l^2/(135*(n:ℝ)) ≤ 2*(Real.log 2)^2/(135*n) := by gcongr
  have hlastu : 2*(Real.log 2)^2/(135*(n:ℝ)) ≤ 2*u^2/(135*n) := by gcongr
  have hlow : ((K n : ℕ) : ℝ)-1 < lo + (3-2*u)/6 + (9-4*u^2)/(72*hi) - 2*u^2/(135*n) := by
    dsimp only [lo,hi,l,u]
    unfold lower at h₁
    exact_mod_cast h₁
  have hhigh : hi + (3-2*l)/6 + (9-4*l^2)/(72*lo) - 2*l^2/(135*n) ≤ ((K n : ℕ):ℝ) := by
    dsimp only [lo,hi,l,u]
    unfold upper at h₂
    exact_mod_cast h₂
  apply Int.ceil_eq_iff.mpr
  change (K n : ℝ)-1 < x + (3-2*Real.log 2)/6 + (9-4*(Real.log 2)^2)/(72*x) - 2*(Real.log 2)^2/(135*n) ∧ _ ≤ (K n : ℝ)
  change _ ∧ x + (3-2*Real.log 2)/6 + (9-4*(Real.log 2)^2)/(72*x) - 2*(Real.log 2)^2/(135*n) ≤ (K n : ℝ)
  constructor <;> linarith only [hlow,hhigh,hxl,hxu,hlogL,hlogU,hld,hud,hlastl,hlastu]

private theorem prob (n k : ℕ) : pDistinct n k = (n.descFactorial k : ℝ)/(n:ℝ)^k := by
  unfold pDistinct
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_range]
  congr 1
  by_cases h : k ≤ n
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi => (Nat.cast_sub ((Finset.mem_range.mp hi).le.trans h)).symm
  · have hlt : n < k := by omega
    rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp)



set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block0 : ∀ i : Fin 32, Check (0 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block1 : ∀ i : Fin 32, Check (32 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block2 : ∀ i : Fin 32, Check (64 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block3 : ∀ i : Fin 32, Check (96 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block4 : ∀ i : Fin 32, Check (128 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block5 : ∀ i : Fin 32, Check (160 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block6 : ∀ i : Fin 32, Check (192 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block7 : ∀ i : Fin 32, Check (224 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block8 : ∀ i : Fin 32, Check (256 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block9 : ∀ i : Fin 32, Check (288 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block10 : ∀ i : Fin 32, Check (320 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block11 : ∀ i : Fin 32, Check (352 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block12 : ∀ i : Fin 32, Check (384 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block13 : ∀ i : Fin 32, Check (416 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block14 : ∀ i : Fin 32, Check (448 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block15 : ∀ i : Fin 32, Check (480 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block16 : ∀ i : Fin 32, Check (512 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block17 : ∀ i : Fin 32, Check (544 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block18 : ∀ i : Fin 32, Check (576 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block19 : ∀ i : Fin 32, Check (608 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block20 : ∀ i : Fin 32, Check (640 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block21 : ∀ i : Fin 32, Check (672 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block22 : ∀ i : Fin 32, Check (704 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block23 : ∀ i : Fin 32, Check (736 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block24 : ∀ i : Fin 32, Check (768 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block25 : ∀ i : Fin 32, Check (800 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block26 : ∀ i : Fin 32, Check (832 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block27 : ∀ i : Fin 32, Check (864 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block28 : ∀ i : Fin 32, Check (896 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block29 : ∀ i : Fin 32, Check (928 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block30 : ∀ i : Fin 32, Check (960 + i.val + 1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem block31 : ∀ i : Fin 32, Check (992 + i.val + 1) := by decide +kernel

private theorem checked {n : ℕ} (hl : 1 ≤ n) (hu : n < 1000) : Check n := by
  let d := (n-1)/32
  let i : Fin 32 := ⟨(n-1)%32, by omega⟩
  have eqn : n = 32*d + i.val + 1 := by dsimp [i,d]; omega
  have h : d ≤ 31 := by dsimp [d]; omega
  rw [eqn]
  interval_cases d
  · exact block0 i
  · exact block1 i
  · exact block2 i
  · exact block3 i
  · exact block4 i
  · exact block5 i
  · exact block6 i
  · exact block7 i
  · exact block8 i
  · exact block9 i
  · exact block10 i
  · exact block11 i
  · exact block12 i
  · exact block13 i
  · exact block14 i
  · exact block15 i
  · exact block16 i
  · exact block17 i
  · exact block18 i
  · exact block19 i
  · exact block20 i
  · exact block21 i
  · exact block22 i
  · exact block23 i
  · exact block24 i
  · exact block25 i
  · exact block26 i
  · exact block27 i
  · exact block28 i
  · exact block29 i
  · exact block30 i
  · exact block31 i

theorem finite_threshold (n : ℕ) (hn : 1 ≤ n) (hu : n < 1000) :
    (1:ℝ)/2 ≤ 1 - pDistinct n ⌈formula n⌉.toNat ∧
    1 - pDistinct n (⌈formula n⌉.toNat-1) < (1:ℝ)/2 := by
  have hc := checked hn hu
  rw [analytic hn hc, Int.toNat_natCast, prob, prob]
  obtain ⟨-, -, -, -, -, -, ha, hb⟩ := hc
  have ha' : (2:ℝ)*(n.descFactorial (K n):ℝ) ≤ (n:ℝ)^(K n) := by exact_mod_cast ha
  have hb' : (n:ℝ)^(K n-1) < (2:ℝ)*(n.descFactorial (K n-1):ℝ) := by exact_mod_cast hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : (n.descFactorial (K n) : ℝ) / (n:ℝ)^(K n) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [ha'])
  have h₂ : (1:ℝ)/2 < (n.descFactorial (K n-1) : ℝ) / (n:ℝ)^(K n-1) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith only [hb'])
  constructor <;> linarith only [h₁,h₂]

end BirthdayFinite

theorem OMA.solution : OMA.R_oeis_a033810_R1.H4 := by
  intro n hn hu
  exact (BirthdayFinite.finite_threshold n hn hu).2
