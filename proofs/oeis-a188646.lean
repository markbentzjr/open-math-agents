import OMAStatements.S_oeis_a188646
import Mathlib

namespace LTS_A188646

open OMA.S_oeis_a188646

def traceZ (x : ℕ) (y : ℤ) : ℤ := 4*(x:ℤ)^2+2*y

theorem k_pos (x : ℕ) (y : ℤ) (hx : 1 ≤ x) : 0 < k x y := by
  have h : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  unfold k
  positivity

theorem trace (x : ℕ) (y : ℤ) (hx : 1 ≤ x) (hy : y=1 ∨ y=-1) :
    k x y + (k x y)⁻¹ = (traceZ x y : ℝ) := by
  let s := Real.sqrt ((x:ℝ)^2+(y:ℝ))
  let q := (s-(x:ℝ))^2
  have hxR : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hxmin : 0 ≤ ((x:ℝ)-1)*((x:ℝ)+1) :=
    mul_nonneg (sub_nonneg.mpr hxR) (by positivity)
  have hym : (-1:ℝ) ≤ y := by rcases hy with rfl | rfl <;> norm_num
  have hy2 : (y:ℝ)^2=1 := by rcases hy with rfl | rfl <;> norm_num
  have hs : s^2=(x:ℝ)^2+(y:ℝ) := Real.sq_sqrt (by nlinarith)
  have hp : k x y*q=1 := by
    change (s+(x:ℝ))^2*(s-(x:ℝ))^2=1
    calc
      _ = (s^2-(x:ℝ)^2)^2 := by ring
      _ = 1 := by rw [hs, show (x:ℝ)^2+(y:ℝ)-(x:ℝ)^2=(y:ℝ) by ring, hy2]
  have hk := (k_pos x y hx).ne'
  have hi : (k x y)⁻¹=q := by
    apply mul_left_cancel₀ hk
    rw [mul_inv_cancel₀ hk, hp]
  rw [hi]
  change (s+(x:ℝ))^2+(s-(x:ℝ))^2=(traceZ x y : ℝ)
  unfold traceZ
  push_cast
  linear_combination 2*hs

theorem a_one (x : ℕ) (y : ℤ) (h : k x y ≠ 0) :
    a x y 1 = k x y+(k x y)⁻¹-1 := by
  simp [a]
  field_simp <;> ring

theorem a_step (x : ℕ) (y : ℤ) (h : k x y ≠ 0) (n : ℕ) :
    a x y (n+2) = (k x y+(k x y)⁻¹)*a x y (n+1)-a x y n := by
  have h1 : a x y (n+1)=a x y n*k x y-(k x y-1)/k x y^(n+1) := by rw [a]
  calc
    _ = a x y (n+1)*k x y-(k x y-1)/k x y^(n+2) := by rw [a]
    _ = _ := by
      rw [h1, pow_succ (k x y) (n+1)]
      field_simp <;> ring

theorem identity (x : ℕ) (hx : 1 ≤ x) (y : ℤ) (hy : y=1 ∨ y=-1) (n : ℕ) :
    ∃ m : ℤ, a x y n = (m:ℝ) := by
  have hk := (k_pos x y hx).ne'
  have ht := trace x y hx hy
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | _ | n
      · exact ⟨1, by simp [a]⟩
      · refine ⟨traceZ x y-1, ?_⟩
        rw [a_one x y hk, ht]
        push_cast <;> rfl
      · obtain ⟨u,hu⟩ := ih (n+1) (by omega)
        obtain ⟨v,hv⟩ := ih n (by omega)
        refine ⟨traceZ x y*u-v, ?_⟩
        rw [a_step x y hk n, ht, hu, hv]
        push_cast <;> rfl

end LTS_A188646

open OMA.S_oeis_a188646 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188646.main := by
  exact LTS_A188646.identity
