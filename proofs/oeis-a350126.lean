import OMAStatements.S_oeis_a350126
import Mathlib

namespace OMA.S_oeis_a350126

private lemma K_pos {K : ℕ → ℕ} (hK : IsKolakoski K) (i : ℕ) : 1 ≤ K i := by
  rcases hK.1 i with h | h <;> omega

private lemma S_zero (K : ℕ → ℕ) : S K 0 = 0 := by
  simp [S]

private lemma S_succ (K : ℕ → ℕ) (k : ℕ) : S K (k + 1) = S K k + K k := by
  simp [S, Finset.sum_range_succ]

private lemma S_strictMono {K : ℕ → ℕ} (hK : IsKolakoski K) : StrictMono (S K) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [S_succ]
  have := K_pos hK k
  omega

private lemma b_spec {K : ℕ → ℕ} (hK : IsKolakoski K) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ b K n ∧ S K (b K n - 1) < n ∧ n ≤ S K (b K n) := by
  have hne : {k : ℕ | n ≤ S K k}.Nonempty := ⟨n, (S_strictMono hK).id_le n⟩
  have hhi : n ≤ S K (b K n) := Nat.sInf_mem hne
  have hpos : 1 ≤ b K n := by
    by_contra h0
    have hb0 : b K n = 0 := by omega
    rw [hb0, S_zero] at hhi
    omega
  have hlo : S K (b K n - 1) < n := by
    by_contra hnot
    have hle : b K n ≤ b K n - 1 := Nat.sInf_le (show n ≤ S K (b K n - 1) by omega)
    omega
  exact ⟨hpos, hlo, hhi⟩

private lemma b_eq_of_bounds {K : ℕ → ℕ} (hK : IsKolakoski K) {n r : ℕ}
    (hr : 1 ≤ r) (hlo : S K (r - 1) < n) (hhi : n ≤ S K r) : b K n = r := by
  refine le_antisymm (Nat.sInf_le hhi) (le_csInf ⟨r, hhi⟩ fun k hk => ?_)
  by_contra hlt
  have hle : k ≤ r - 1 := by omega
  have hSk : S K k ≤ S K (r - 1) := (S_strictMono hK).monotone hle
  have hk' : n ≤ S K k := hk
  omega

private lemma K_pred_eq {K : ℕ → ℕ} (hK : IsKolakoski K) {m : ℕ} (hm : 1 ≤ m) :
    K (m - 1) = if b K m % 2 = 0 then 2 else 1 := by
  obtain ⟨hq1, hlo, hhi⟩ := b_spec hK hm
  set q := b K m
  have hSq : S K q = S K (q - 1) + K (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, S_succ]
  set j := (m - 1) - S K (q - 1)
  have hj : j < K (q - 1) := by omega
  have hmj : S K (q - 1) + j = m - 1 := by omega
  have hrun := hK.2.2 (q - 1) j hj
  change K (S K (q - 1) + j) = _ at hrun
  rw [hmj] at hrun
  rw [hrun]
  split_ifs <;> omega

private theorem main_proof : ∀ K : ℕ → ℕ, IsKolakoski K → ∀ n : ℕ, 3 ≤ n →
    b K n = b K (b K (n - 1)) % 2 + b K (n - 2) + 1 := by
  intro K hK n hn
  obtain ⟨hm1, hlo, hhi⟩ := b_spec hK (n := n - 1) (by omega)
  set m := b K (n - 1)
  have hSm : S K m = S K (m - 1) + K (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, S_succ]
  have hKm_par := K_pred_eq hK hm1
  have hKm_pos := K_pos hK m
  rcases hK.1 (m - 1) with hK1 | hK2
  · have hpar : b K m % 2 = 1 := by
      rw [hK1] at hKm_par
      split_ifs at hKm_par with h0
      · omega
      · omega
    have hn1 : n - 1 = S K (m - 1) + 1 := by omega
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm_eq : m = 1 := by omega
      have hS0 : S K (m - 1) = 0 := by rw [hm_eq]; exact S_zero K
      omega
    have hbn2 : b K (n - 2) = m - 1 := by
      apply b_eq_of_bounds hK (by omega)
      · have := S_strictMono hK (show m - 1 - 1 < m - 1 by omega)
        omega
      · omega
    have hbn : b K n = m + 1 := by
      apply b_eq_of_bounds hK (by omega)
      · simp only [Nat.add_sub_cancel]; omega
      · rw [S_succ]; omega
    omega
  · have hpar : b K m % 2 = 0 := by
      rw [hK2] at hKm_par
      split_ifs at hKm_par with h0
      · exact h0
      · omega
    have hcases : n - 1 = S K (m - 1) + 1 ∨ n - 1 = S K (m - 1) + 2 := by omega
    rcases hcases with hn1 | hn2
    · have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq : m = 1 := by omega
        have hS0 : S K (m - 1) = 0 := by rw [hm_eq]; exact S_zero K
        omega
      have hbn2 : b K (n - 2) = m - 1 := by
        apply b_eq_of_bounds hK (by omega)
        · have := S_strictMono hK (show m - 1 - 1 < m - 1 by omega)
          omega
        · omega
      have hbn : b K n = m := by
        apply b_eq_of_bounds hK hm1 <;> omega
      omega
    · have hbn2 : b K (n - 2) = m := by
        apply b_eq_of_bounds hK hm1 <;> omega
      have hbn : b K n = m + 1 := by
        apply b_eq_of_bounds hK (by omega)
        · simp only [Nat.add_sub_cancel]; omega
        · rw [S_succ]; omega
      omega

end OMA.S_oeis_a350126

theorem OMA.solution : type_of% @OMA.S_oeis_a350126.main :=
  OMA.S_oeis_a350126.main_proof
