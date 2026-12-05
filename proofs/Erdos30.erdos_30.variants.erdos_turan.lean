import FormalConjectures.ErdosProblems.«30»
import Mathlib.Combinatorics.Additive.Energy

/-!
Erdős–Turán upper bound h(N) ≤ √N + 2 N^{1/4} via window counting and additive energy.

For a Sidon set `A` and `B = {0, ..., u}`, the additive energy `E[A, B]` is at most
`|A| (u + 1) + (u + 1) u`: quadruples with `a₁ = a₂` force `b₁ = b₂`, and for `a₁ ≠ a₂`
the pair `(b₁, b₂)` determines `(a₁, a₂)` by the Sidon property.
Combined with Mathlib's `|A|² |B|² ≤ |A + B| E[A, B]` this gives the window bound
`|A|² (u + 1) ≤ (|A| + u) (N + u + 1)` for `A ⊆ [0, N]`. Taking `u = ⌊N^{3/4}⌋` and
writing `t = N^{1/4}` yields `|A|² ≤ |A| + t³ + |A| t + t⁴`, hence `|A| ≤ t² + 2 t`.
-/

open Finset
open scoped Pointwise

abbrev Q := (ℕ × ℕ) × ℕ × ℕ

theorem energy_le (A : Finset ℕ) (hS : IsSidon (A : Set ℕ)) (u : ℕ) :
    addEnergy A (range (u + 1)) ≤ A.card * (u + 1) + (u + 1) * u := by
  unfold addEnergy
  rw [← card_filter_add_card_filter_not (fun x : Q => x.1.1 = x.1.2)]
  refine add_le_add ((card_le_card_of_injOn (fun x : Q => (x.1.1, x.2.1)) (t := A ×ˢ range (u + 1)) ?_ ?_).trans (by simp)) ((card_le_card_of_injOn (fun x : Q => x.2) (t := (range (u + 1)).offDiag) ?_ ?_).trans (by simp [offDiag_card]; nlinarith))
  · rintro ⟨⟨a, c⟩, b, d⟩ hx
    simp at hx ⊢
    grind
  · rintro ⟨⟨a, c⟩, b, d⟩ hx ⟨⟨e, f⟩, g, h⟩ hy hxy
    simp at hx hy hxy ⊢
    grind
  · rintro ⟨⟨a, c⟩, b, d⟩ hx
    simp at hx ⊢
    grind
  · rintro ⟨⟨a, c⟩, b, d⟩ hx ⟨⟨e, f⟩, g, h⟩ hy hxy
    simp at hx hy hxy ⊢
    obtain ⟨rfl, rfl⟩ := hxy
    have := hS a (by simp [hx]) e (by simp [hy]) f (by simp [hy]) c (by simp [hx]) (by omega)
    grind

theorem wb (A : Finset ℕ) (hS : IsSidon (A : Set ℕ)) (D u : ℕ) (hA : ∀ x ∈ A, x ≤ D) :
    A.card ^ 2 * (u + 1) ≤ (A.card + u) * (D + u + 1) := by
  have h1 := le_card_add_mul_addEnergy A (range (u + 1))
  have h2 : (A + range (u + 1)).card ≤ D + u + 1 := by
    refine (card_le_card (t := Icc 0 (D + u)) fun y hy => ?_).trans (by simp)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hy
    have := hA a ha
    simp at hb ⊢
    omega
  refine le_of_mul_le_mul_left (a := u + 1) ?_ u.succ_pos
  rw [card_range] at h1
  nlinarith [Nat.mul_le_mul h2 (energy_le A hS u)]

theorem ex (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  obtain ⟨A, hA, hmax⟩ := exists_mem_eq_sup ((Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ))
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun a ha => by simp at ha⟩⟩ card
  rw [mem_filter, mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, hmax.symm⟩

theorem cr (k t U : ℝ) (ht : 1 ≤ t) (hk : 0 ≤ k) (hU1 : t ^ 3 < U) (hU2 : U - 1 ≤ t ^ 3)
    (hw : k ^ 2 * U ≤ (k + (U - 1)) * (t ^ 4 + U)) : k ≤ t ^ 2 + 2 * t := by
  have hU0 : 0 < U := (pow_pos (by linarith) 3).trans hU1
  have h2 : k * t ^ 4 ≤ k * t * U := by
    have : t ^ 4 ≤ t * U := by nlinarith [mul_le_mul_of_nonneg_left hU1.le (by linarith : (0 : ℝ) ≤ t)]
    nlinarith
  have hb' : k ^ 2 ≤ k + t ^ 3 + k * t + t ^ 4 := le_of_mul_le_mul_left (a := U)
    (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 4, mul_le_mul_of_nonneg_left hU2 hU0.le]) hU0
  by_contra hcon
  push Not at hcon
  have hp : 0 < (k - (t ^ 2 + 2 * t)) * (k - 1 - t + (t ^ 2 + 2 * t)) := by
    apply mul_pos <;> nlinarith
  nlinarith

theorem hle (N : ℕ) (hN : 1 ≤ N) :
    (Erdos30.h N : ℝ) ≤ (N : ℝ).sqrt + 2 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  obtain ⟨A, hsub, hS, hcard⟩ := ex N
  set t : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with htdef
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ht1 : 1 ≤ t := Real.one_le_rpow hN1 (by norm_num)
  have ht4 : t ^ 4 = (N : ℝ) := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hsq : (N : ℝ).sqrt = t ^ 2 := by
    rw [← ht4, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hu1 := Nat.lt_floor_add_one (t ^ 3)
  have hw := wb A hS N ⌊t ^ 3⌋₊ fun x hx => (mem_Icc.mp (hsub hx)).2
  have hk := cr (A.card : ℝ) t ((⌊t ^ 3⌋₊ : ℝ) + 1) ht1 (Nat.cast_nonneg _) hu1
    (by linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ t ^ 3)]) (by
      have := (Nat.cast_le (α := ℝ)).mpr hw
      push_cast at this
      rw [ht4]
      linarith)
  rwa [← hcard, hsq]

theorem OMA.solution : type_of% @Erdos30.erdos_30.variants.erdos_turan := by
  refine ⟨2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  exact hle N hN
