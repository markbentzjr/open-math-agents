import OMAStatements.S_mo_130208
import Mathlib

/-!
The prefix words 0, 1, ..., N form a path with consecutive Hamming distance one and end-to-end
distance N. Distortion at a consecutive pair forces the scale c to be at most 1 + eps, and the
end-to-end pair then gives (1 - eps) N <= c n <= (1 + eps) n. For the second part take
N = M^2 + M with M > 6 C + 2, and compare with log x < 2 sqrt x.
-/

open OMA.S_mo_130208

lemma dist_zero_last (N : ℕ) :
    hammingDist (prefixWord N 0) (prefixWord N (Fin.last N)) = N := by
  unfold hammingDist
  have : (Finset.univ.filter fun k : Fin N => prefixWord N 0 k ≠ prefixWord N (Fin.last N) k)
      = Finset.univ := by
    ext k; simp [prefixWord, k.isLt]
  rw [this, Finset.card_univ, Fintype.card_fin]

lemma dist_zero_one (N : ℕ) (hN : 0 < N) :
    hammingDist (prefixWord N 0) (prefixWord N ⟨1, by omega⟩) = 1 := by
  unfold hammingDist
  have : (Finset.univ.filter fun k : Fin N => prefixWord N 0 k ≠ prefixWord N ⟨1, by omega⟩ k)
      = {⟨0, hN⟩} := by
    ext k
    simp [prefixWord, Fin.ext_iff, Nat.lt_one_iff]
  rw [this, Finset.card_singleton]

lemma part1 : ∀ (N n : ℕ), 0 < N → ∀ (ε : ℝ), 0 ≤ ε → ε < 1 →
      ∀ (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ),
        PreservesChain N n ε f c → (1 - ε) * (N : ℝ) ≤ (1 + ε) * (n : ℝ) := by
  intro N n hN ε hε0 hε1 f c ⟨hc, h⟩
  obtain ⟨a1, a2⟩ := h 0 ⟨1, by omega⟩
  obtain ⟨b1, -⟩ := h 0 (Fin.last N)
  rw [dist_zero_one N hN] at a1 a2
  rw [dist_zero_last N] at b1
  have hd : (1 : ℝ) ≤ (hammingDist (f (prefixWord N 0)) (f (prefixWord N ⟨1, by omega⟩)) : ℝ) := by
    rcases Nat.eq_zero_or_pos (hammingDist (f (prefixWord N 0)) (f (prefixWord N ⟨1, by omega⟩)))
      with h0 | h0
    · rw [h0] at a1; push_cast at a1; linarith
    · exact_mod_cast h0
  have hc1 : c ≤ 1 + ε := by
    push_cast at a2; nlinarith
  have hle : (hammingDist (f (prefixWord N 0)) (f (prefixWord N (Fin.last N))) : ℝ) ≤ n := by
    have := hammingDist_le_card_fintype (x := f (prefixWord N 0)) (y := f (prefixWord N (Fin.last N)))
    simp at this
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := by positivity
  calc (1 - ε) * (N : ℝ) ≤ c * _ := b1
    _ ≤ c * n := by gcongr
    _ ≤ (1 + ε) * n := by gcongr

lemma log_bound (x : ℝ) (hx : 0 < x) : Real.log x < 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_130208.main := by
  refine ⟨part1, ?_⟩
  intro C hC
  obtain ⟨M, hM⟩ := exists_nat_gt (6 * C + 2)
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hMn : 1 ≤ M := by exact_mod_cast hM1
  refine ⟨M ^ 2 + M, by positivity, ?_⟩
  intro n hn ⟨f, c, hfc⟩
  have h1 := part1 (M ^ 2 + M) n (by positivity) (1 / 2) (by norm_num) (by norm_num) f c hfc
  push_cast at h1 hn
  have hpos : (0 : ℝ) < (M : ℝ) ^ 2 + M + 1 := by positivity
  have hlog := log_bound _ hpos
  have hsq : Real.sqrt ((M : ℝ) ^ 2 + M + 1) ≤ M + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have : (M : ℝ) ^ 2 + M ≤ 3 * C * Real.log ((M : ℝ) ^ 2 + M + 1) := by nlinarith
  nlinarith
