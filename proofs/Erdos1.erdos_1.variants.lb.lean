import FormalConjectures.ErdosProblems.«1»
import Mathlib.Algebra.BigOperators.Fin

-- Problem: Erdős Problem 1 — lb
-- The variance identity and the integer spacing lemma are from @michielkosters's proof.

open Finset

lemma vi (A : Finset ℕ) :
    ∑ S ∈ A.powerset, (2 * (∑ a ∈ S, (a : ℝ)) - ∑ a ∈ A, (a : ℝ)) ^ 2 =
      (2 : ℝ) ^ A.card * ∑ a ∈ A, (a : ℝ) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_powerset_insert hx, ← sum_add_distrib]
    trans ∑ S ∈ A.powerset, (2 * (2 * ∑ a ∈ S, (a : ℝ) - ∑ a ∈ A, (a : ℝ)) ^ 2 + 2 * (x : ℝ) ^ 2)
    · refine sum_congr rfl fun S hS => ?_
      have : x ∉ S := fun h => hx (mem_powerset.mp hS h)
      simp only [sum_insert hx, sum_insert this]; ring
    · rw [sum_add_distrib, ← mul_sum, sum_const, card_powerset, nsmul_eq_mul, ih,
        card_insert_of_notMem hx, sum_insert hx]
      push_cast
      ring

lemma sd {m : ℕ} (g : Fin m → ℕ) (hg : StrictMono g) :
    ∀ i j : ℕ, (hij : i ≤ j) → (hj : j < m) → g ⟨i, hij.trans_lt hj⟩ + (j - i) ≤ g ⟨j, hj⟩ := by
  intro i j hij hj
  induction j generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst this
    simp
  | succ j ih =>
    by_cases hij' : i = j + 1
    · subst hij'; simp
    · have hij2 : i ≤ j := by omega
      have hj' : j < m := by omega
      have h1 := ih i hij2 hj'
      have hlt : g ⟨j, hj'⟩ < g ⟨j + 1, hj⟩ := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      omega

/-- Pair each of the first m integers in the ordered list with the entry m places later. -/
lemma OMA.hp {m : ℕ} (g : Fin (m + m) → ℕ) (hg : StrictMono g) (ce : ℝ) :
    2 * (m : ℝ) ^ 3 ≤ ∑ i, (2 * (g i : ℝ) - ce) ^ 2 := by
  let co (i : Fin (m + m)) : ℝ := (2 * (g i : ℝ) - ce) ^ 2
  have pc (i : Fin m) :
      2 * (m : ℝ) ^ 2 ≤ co (Fin.castAdd m i) + co (Fin.natAdd m i) := by
    have h := sd g hg i.val (m + i.val) (by omega)
      (Nat.add_lt_add_left i.isLt m)
    rw [show m + i.val - i.val = m by omega] at h
    have ga : g (Fin.castAdd m i) + m ≤ g (Fin.natAdd m i) := h
    have gr : (g (Fin.castAdd m i) : ℝ) + m ≤ (g (Fin.natAdd m i) : ℝ) := by
      exact_mod_cast ga
    have df : (m : ℝ) ≤ (g (Fin.natAdd m i) : ℝ) - (g (Fin.castAdd m i) : ℝ) := by
      linarith
    have gs := (sq_le_sq₀ (Nat.cast_nonneg m) ((Nat.cast_nonneg m).trans df)).2 df
    dsimp only [co]
    nlinarith [sq_nonneg ((g (Fin.castAdd m i) : ℝ) + (g (Fin.natAdd m i) : ℝ) - ce)]
  change 2 * (m : ℝ) ^ 3 ≤ ∑ i, co i
  rw [Fin.sum_univ_add, ← sum_add_distrib]
  calc
    2 * (m : ℝ) ^ 3 = ∑ _i : Fin m, 2 * (m : ℝ) ^ 2 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun i _ => pc i

/-- The pairing gives the uniform coefficient 1/2 for sets with distinct subset sums. -/
lemma OMA.sb (N : ℕ) (A : Finset ℕ) (hA : Erdos1.IsSumDistinctSet A N) :
    (1 / 2 : ℝ) * 2 ^ A.card / Real.sqrt (A.card : ℝ) ≤ N := by
  classical
  obtain ⟨hs, hj⟩ := hA
  set n := A.card
  by_cases hn : n = 0
  · simp [hn]
  let m : ℕ := 2 ^ (n - 1)
  have h2 : 2 * m = 2 ^ n := by
    change 2 * 2 ^ (n - 1) = 2 ^ n
    rw [← pow_succ']
    congr 1
    omega
  have hr : (2 : ℝ) ^ n = 2 * (m : ℝ) := by exact_mod_cast h2.symm
  let T : Finset ℕ := A.powerset.image (fun S => S.sum id)
  have hi : Set.InjOn (fun S : Finset ℕ => S.sum id) (A.powerset : Set (Finset ℕ)) := by
    intro S hS T' hT' hST
    have := @hj ⟨S, mem_coe.mp hS⟩ ⟨T', mem_coe.mp hT'⟩ hST
    exact congrArg Subtype.val this
  have hT : T.card = m + m := by
    calc
      T.card = 2 ^ n := by rw [card_image_of_injOn hi, card_powerset]
      _ = m + m := h2.symm.trans (two_mul m)
  let e := T.orderIsoOfFin hT
  let g : Fin (m + m) → ℕ := fun i => (e i : ℕ)
  have hg : StrictMono g := fun i j hij => e.strictMono hij
  let ce : ℝ := ∑ a ∈ A, (a : ℝ)
  have hm : 2 * (m : ℝ) ^ 3 ≤ (2 : ℝ) ^ n * ∑ a ∈ A, (a : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ i : Fin (m + m), (2 * (g i : ℝ) - ce) ^ 2 :=
        OMA.hp g hg ce
      _ = ∑ x ∈ T, (2 * (x : ℝ) - ce) ^ 2 := by
        rw [← sum_coe_sort T]
        exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
      _ = ∑ S ∈ A.powerset, (2 * (∑ a ∈ S, (a : ℝ)) - ce) ^ 2 := by
        dsimp only [T]
        rw [sum_image hi]
        refine sum_congr rfl fun S _ => ?_
        simp [Nat.cast_sum]
      _ = _ := vi A
  have hu : (∑ a ∈ A, (a : ℝ) ^ 2) ≤ (n : ℝ) * (N : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _a ∈ A, (N : ℝ) ^ 2 := by
        refine sum_le_sum fun a ha => ?_
        apply (sq_le_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg N)).2
        exact_mod_cast (mem_Icc.mp (hs ha)).2
      _ = _ := by simp [n]
  have hp : 0 < m := by dsimp [m]; positivity
  have hP : (0 : ℝ) < 2 * (m : ℝ) := mul_pos (by norm_num) (by exact_mod_cast hp)
  rw [hr] at hm
  have hc : (2 * (m : ℝ)) * (m : ℝ) ^ 2 ≤
      (2 * (m : ℝ)) * (∑ a ∈ A, (a : ℝ) ^ 2) := by
    calc
      _ = 2 * (m : ℝ) ^ 3 := by ring
      _ ≤ _ := hm
  have hq := (le_of_mul_le_mul_left hc hP).trans hu
  have hR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [div_le_iff₀ (Real.sqrt_pos.2 hR), hr,
    show (1 / 2 : ℝ) * (2 * (m : ℝ)) = m by ring]
  have hz : 0 ≤ (N : ℝ) * Real.sqrt (n : ℝ) := by positivity
  apply (sq_le_sq₀ (Nat.cast_nonneg m) hz).mp
  calc
    (m : ℝ) ^ 2 ≤ (n : ℝ) * (N : ℝ) ^ 2 := hq
    _ = ((N : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hR.le]
      ring

theorem OMA.solution : type_of% @Erdos1.erdos_1.variants.lb := by
  refine ⟨fun _ => (0 : ℝ), by simp, ?_⟩
  intro N A h
  simp only [sub_zero]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      (by positivity : (0 : ℝ) ≤ 2 ^ A.card)) (Real.sqrt_nonneg _)).trans
    (OMA.sb N A h)
