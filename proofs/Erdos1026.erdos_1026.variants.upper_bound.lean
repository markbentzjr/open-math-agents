import FormalConjectures.ErdosProblems.«1026»

-- Problem: Erdős Problem 1026 — upper bound
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1026.lean:101 (declaration Erdos1026.erdos_1026.variants.upper_bound)
-- Credit: @ldy985 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Proof idea (Cambie-type construction): for n = k*k take k blocks of length k, each block
-- decreasing, the blocks increasing, all values in [M, M + k*k) with M huge. Every monotone
-- subsequence has at most k terms, so its sum is at most k*(M + k*k), while the total sum is
-- at least k*k*M. This rules out every constant c > 1.

namespace OMA.O5

open Erdos1026 Filter

def v (k : ℕ) (i : ℕ) : ℕ := k * (i / k) + (k - 1 - i % k)

lemma v_lt_of_same (k i j : ℕ) (hk : 0 < k) (hij : i < j) (hq : i / k = j / k) :
    v k j < v k i := by
  unfold v
  have := Nat.div_add_mod i k
  have := Nat.div_add_mod j k
  have := Nat.mod_lt i hk
  have := Nat.mod_lt j hk
  rw [hq] at *
  omega

lemma v_lt_of_lt (k i j : ℕ) (hk : 0 < k) (hq : i / k < j / k) : v k i < v k j := by
  have := Nat.mul_le_mul_left k hq
  have := Nat.mod_lt i hk
  rw [Nat.mul_succ] at *
  unfold v
  omega

lemma v_lt (k i : ℕ) (hk : 0 < k) (hi : i < k * k) : v k i < k * k := by
  have := Nat.mul_le_mul_left k (Nat.div_lt_of_lt_mul hi)
  rw [Nat.mul_succ] at *
  unfold v
  omega

lemma v_inj (k i j : ℕ) (hk : 0 < k) (h : v k i = v k j) : i = j := by
  have := Nat.div_add_mod i k
  have := Nat.div_add_mod j k
  have := Nat.mod_lt i hk
  have := Nat.mod_lt j hk
  rcases lt_trichotomy (i / k) (j / k) with h1 | h1 | h1
  · have := v_lt_of_lt k i j hk h1; omega
  · unfold v at h; simp only [h1] at *; omega
  · have := v_lt_of_lt k j i hk h1; omega

noncomputable def x (k : ℕ) (M : ℝ) : Fin (k * k) → ℝ := fun i => M + v k i

lemma card_le (k : ℕ) (hk : 0 < k) (M : ℝ) (I : Finset (Fin (k * k)))
    (hI : MonotoneOn (x k M) ↑I ∨ AntitoneOn (x k M) ↑I) : I.card ≤ k := by
  have hv (i j : Fin (k * k)) (h : i < j) (hq : (i : ℕ) / k = j / k) := v_lt_of_same k i j hk h hq
  rcases hI with hI | hI
  · refine (Finset.card_le_card_of_injOn (fun i : Fin (k * k) => (i : ℕ) / k) (t := Finset.range k)
      (fun i _ => by simpa using Nat.div_lt_of_lt_mul i.isLt) fun i hi j hj hij => ?_).trans (by simp)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : v k i ≤ v k j := by simpa [x] using hI hi hj h.le
      have := hv i j h hij; omega
    · have : v k j ≤ v k i := by simpa [x] using hI hj hi h.le
      have := hv j i h hij.symm; omega
  · have key (i j : Fin (k * k)) (hi : i ∈ I) (hj : j ∈ I) (h : i < j) : (i : ℕ) / k = j / k := by
      refine (Nat.div_le_div_right (Fin.lt_def.mp h).le).eq_or_lt.elim id fun hq => ?_
      have : v k j ≤ v k i := by simpa [x] using hI hi hj h.le
      have := v_lt_of_lt k i j hk hq; omega
    refine (Finset.card_le_card_of_injOn (fun i : Fin (k * k) => (i : ℕ) % k) (t := Finset.range k)
      (fun i _ => by simpa using Nat.mod_lt (i : ℕ) hk) fun i hi j hj hij => ?_).trans (by simp)
    have hq : (i : ℕ) / k = j / k := by
      rcases lt_trichotomy i j with h | h | h
      · exact key i j hi hj h
      · rw [h]
      · exact (key j i hj hi h).symm
    apply Fin.ext
    rw [← Nat.div_add_mod (i : ℕ) k, ← Nat.div_add_mod (j : ℕ) k, hq]
    simp only at hij
    rw [hij]

end OMA.O5

open OMA.O5 in
theorem OMA.solution : type_of% @Erdos1026.erdos_1026.variants.upper_bound := by
  rw [mem_upperBounds]
  intro c hc
  by_contra hlt
  push_neg at hlt
  obtain ⟨ε, hε, hce⟩ : ∃ ε : ℝ, 0 < ε ∧ c - ε = 1 + ε := ⟨(c - 1) / 2, by linarith, by ring⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hc ε hε)
  obtain ⟨k, hk, hkN⟩ : ∃ k : ℕ, 0 < k ∧ N ≤ k * k := ⟨N + 1, N.succ_pos, by nlinarith⟩
  have hkR : (0 : ℝ) < k := mod_cast hk
  obtain ⟨M, hMε⟩ : ∃ M : ℝ, ε * M = k * k + ε := ⟨(k * k + ε) / ε, by field_simp⟩
  have hM : 0 < M := by nlinarith [mul_pos hkR hkR]
  obtain ⟨S, ⟨I, hI, rfl⟩, hS⟩ := hN (k * k) hkN (x k M)
    (fun i j h => Fin.ext (v_inj k i j hk (by simpa [x] using h))) fun i => by simp only [x]; positivity
  rw [show Real.sqrt ((k * k : ℕ) : ℝ) = k by push_cast; exact Real.sqrt_mul_self hkR.le, hce] at hS
  have hT : (k : ℝ) * k * M ≤ ∑ i, x k M i := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin (k * k) => M) (g := x k M) fun i _ =>
      le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hU : ∑ i ∈ I, x k M i ≤ k * (M + k * k) :=
    calc _ ≤ ∑ _ ∈ I, (M + (k : ℝ) * k) := Finset.sum_le_sum fun i _ => by
          have : ((v k i : ℕ) : ℝ) < (k : ℝ) * k := mod_cast v_lt k i hk i.isLt
          simp only [x]; linarith
      _ = I.card * (M + k * k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mod_cast card_le k hk M I hI) (by positivity)
  have h2 : (1 + ε) * k * M ≤ (1 + ε) / k * ∑ i, x k M i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hkR]
    nlinarith [mul_le_mul_of_nonneg_left hT (by linarith : (0 : ℝ) ≤ 1 + ε)]
  nlinarith [mul_pos hkR hε, congrArg (· * (k : ℝ)) hMε, h2, hS, hU]
