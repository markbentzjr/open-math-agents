import FormalConjectures.ErdosProblems.«160»
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-!
Improved upper bound `h(n) = O(n^(3/5))` for Erdős Problem 160 via a base-41 product colouring
using an explicit 9-colouring `c41 : Fin 41 → Fin 9` whose every nondegenerate 4-AP uses ≥ 3 colours.
-/

noncomputable def OMA.answer : ℕ → ℝ := fun n => (n : ℝ) ^ ((3 : ℝ) / 5)

namespace OMA_Erdos160

open Asymptotics Filter Set

private def c41 : Fin 41 → Fin 9 :=
  ![2, 0, 0, 8, 3, 1, 8, 0, 7, 4, 1, 1, 6, 3, 6, 4, 0, 4, 8, 6, 7, 7, 2, 3, 0, 3, 4, 5, 5,
    1, 6, 7, 4, 7, 5, 5, 8, 1, 5, 8, 3]

private def mod41 (x : ℕ) : Fin 41 := ⟨x % 41, Nat.mod_lt x (by decide)⟩

private def ok41 (a d : Fin 41) : Bool :=
  d == 0 || decide (3 ≤ (Finset.univ.image fun t : Fin 4 => c41 (mod41 (a.1 + t.1 * d.1))).card)

private lemma c41_valid : ∀ a d : Fin 41, ok41 a d = true := by decide

private lemma exists_div_pow_41 :
    ∀ (m d : ℕ), 0 < d → d < 41 ^ m → ∃ (j : Fin m) (u : ℕ), d = u * 41 ^ j.1 ∧ u % 41 ≠ 0
  | 0, _, _, h => by omega
  | m + 1, d, hd0, hdlt => by
    by_cases hmod : d % 41 = 0
    · obtain ⟨j, u, hu, hmu⟩ := exists_div_pow_41 m (d / 41) (by omega) (by rw [pow_succ] at hdlt; omega)
      exact ⟨j.succ, u, by rw [Fin.val_succ, pow_succ, ← mul_assoc, ← hu]; omega, hmu⟩
    · exact ⟨0, d, by simp, hmod⟩

private noncomputable def equiv9 (m : ℕ) : (Fin m → Fin 9) ≃ Fin (9 ^ m) :=
  (Fintype.equivFin (Fin m → Fin 9)).trans (finCongr (by simp))

private lemma h_le_nine_pow (m n : ℕ) (hn : n < 41 ^ m) : Erdos160.erdos_160.h n ≤ 9 ^ m := by
  let col (x : Finset.Icc 1 n) : Fin (9 ^ m) := equiv9 m fun j => c41 (mod41 (x.1 / 41 ^ j.1))
  refine Nat.sInf_le ⟨col, ?_⟩
  rintro prog ⟨hsub, a, d, hcard, hset⟩
  have hmem (t : Fin 4) : a + t.1 * d ∈ prog := by
    rw [hset]; exact ⟨t.1, by exact_mod_cast t.2, by simp⟩
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    have hs : prog = {a} := by
      ext x; rw [hset, h0]; simp only [mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ => by simpa using h.symm, fun h => ⟨0, by norm_num, by simpa using h.symm⟩⟩
    rw [hs] at hcard; simp at hcard
  have hx (t : Fin 4) : a + t.1 * d ∈ Finset.Icc 1 n := Finset.mem_coe.1 (hsub (hmem t))
  obtain ⟨j, u, hd_eq, hu_mod⟩ := exists_div_pow_41 m d hd_pos
    (by have := (Finset.mem_Icc.1 (hx 3)).2; omega)
  let S : Finset (Fin (9 ^ m)) := Finset.univ.image fun t : Fin 4 => col ⟨a + t.1 * d, hx t⟩
  let proj (z : Fin (9 ^ m)) : Fin 9 := (equiv9 m).symm z j
  have h3 : 3 ≤ (S.image proj).card := by
    have hok := c41_valid (mod41 (a / 41 ^ j.1)) (mod41 u)
    have hd0 : (mod41 u == 0) = false := Bool.eq_false_iff.2 fun h => hu_mod (congrArg Fin.val (beq_iff_eq.1 h))
    rw [ok41, hd0, Bool.false_or, decide_eq_true_eq] at hok
    convert hok using 2
    rw [Finset.image_image]
    refine Finset.image_congr fun t _ => ?_
    simp only [Function.comp_apply, proj, col, Equiv.symm_apply_apply]
    congr 1; apply Fin.ext
    have hdiv : (a + t.1 * d) / 41 ^ j.1 = a / 41 ^ j.1 + t.1 * u := by
      rw [hd_eq, ← mul_assoc]; exact Nat.add_mul_div_right a (t.1 * u) (by positivity)
    simp [mod41, hdiv, Nat.add_mod, Nat.mul_mod]
  have hSsub : (S : Set (Fin (9 ^ m))) ⊆ col '' {k : Finset.Icc 1 n | (k : ℕ) ∈ prog} := by
    rintro _ hz; obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact ⟨⟨a + t.1 * d, hx t⟩, hmem t, rfl⟩
  exact (h3.trans Finset.card_image_le).trans <| by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hSsub (Set.toFinite _)

theorem main_proof :
    (fun n => (Erdos160.erdos_160.h n : ℝ)) =O[atTop] OMA.answer ∧
    OMA.answer =o[atTop] fun n => (n : ℝ) ^ ((2 : ℝ) / 3) := by
  refine ⟨IsBigO.of_bound 9 ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    set L := Nat.log 41 n
    have hh : (Erdos160.erdos_160.h n : ℝ) ≤ 9 * (9 : ℝ) ^ L := by
      have := h_le_nine_pow (L + 1) n (Nat.lt_pow_succ_log_self (by decide) n)
      simpa [pow_succ'] using (Nat.cast_le (α := ℝ)).mpr this
    have hpow5 : ((9 : ℝ) ^ L) ^ 5 ≤ ((n : ℝ) ^ ((3 : ℝ) / 5)) ^ 5 := calc
      ((9 : ℝ) ^ L) ^ 5 = (59049 : ℝ) ^ L := by rw [← pow_right_comm]; norm_num
      _ ≤ (68921 : ℝ) ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) L
      _ = ((41 ^ L : ℕ) : ℝ) ^ 3 := by push_cast; rw [← pow_right_comm]; norm_num
      _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.pow_log_le_self 41 (by omega)) 3
      _ = ((n : ℝ) ^ ((3 : ℝ) / 5)) ^ 5 := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 5)) 5, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    have h9L : (9 : ℝ) ^ L ≤ (n : ℝ) ^ ((3 : ℝ) / 5) :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow5
    simp only [OMA.answer, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    linarith
  · rw [isLittleO_iff_tendsto']
    · refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 15)).comp
        tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [OMA.answer, Function.comp_apply]
      rw [← Real.rpow_sub (Nat.cast_pos.mpr hn)]; congr 1; norm_num
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      linarith [Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) ((2 : ℝ) / 3)]

end OMA_Erdos160

theorem OMA.solution :
    Erdos160.erdos_160.better_upper.answer = OMA.answer →
    type_of% @Erdos160.erdos_160.better_upper := by
  intro h; rw [h]; exact OMA_Erdos160.main_proof
