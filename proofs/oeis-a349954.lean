import OMAStatements.S_oeis_a349954
import Mathlib

/-!
OEIS A349954, the parity claim (for trajectories that reach 1). The loop keeps `d` with the sign
of the last step and counts the sign changes, starting from `ct = 1`. By induction along the
trajectory, the result is `ct + [d > 0] (mod 2)` once the trajectory ends at 1, since the final
step into 1 goes down. So `a(n) ≡ 1 + [first step goes up] (mod 2)`. For even `n = 2t`,
`2n - 1 = 4t - 1` and `R(4t-1) = 6t - 1 > 4t - 1`; for odd `n = 2t+1`, `3(4t+1) + 1 = 4(3t+1)` and
`R(4t+1) ≤ 3t + 1 < 4t + 1`. Hence `a(n) ≡ n (mod 2)`.
-/

namespace V26A349954

open OMA.S_oeis_a349954

lemma halve_pos : ∀ f c, 0 < c → 0 < halve f c := by
  intro f
  induction f with
  | zero => intro c hc; simpa [halve] using hc
  | succ f ih =>
    intro c hc
    simp only [halve]
    split_ifs with h
    · exact ih _ (by omega)
    · exact hc

lemma halve_le : ∀ f c, halve f c ≤ c := by
  intro f
  induction f with
  | zero => intro c; simp [halve]
  | succ f ih =>
    intro c
    simp only [halve]
    split_ifs with h
    · exact le_trans (ih _) (Nat.div_le_self _ _)
    · exact le_rfl

lemma halve_odd (f u : ℕ) (hu : u % 2 = 1) : halve f u = u := by
  cases f with
  | zero => rfl
  | succ f =>
    simp only [halve]
    rw [if_neg (by omega)]

lemma halve_two_mul (f u : ℕ) (hf : 1 ≤ f) (hu : 0 < u) : halve f (2 * u) = halve (f - 1) u := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [halve]
  rw [if_pos ⟨by omega, by omega⟩]
  rw [show 2 * u / 2 = u by omega, show g + 1 - 1 = g by omega]

lemma R_pos (x : ℕ) : 0 < R x := halve_pos _ _ (by omega)

lemma R_even (t : ℕ) (ht : 1 ≤ t) : R (4 * t - 1) = 6 * t - 1 := by
  show halve (3 * (4 * t - 1) + 1) (3 * (4 * t - 1) + 1) = 6 * t - 1
  rw [show 3 * (4 * t - 1) + 1 = 2 * (6 * t - 1) by omega]
  rw [halve_two_mul _ _ (by omega) (by omega), halve_odd _ _ (by omega)]

lemma R_odd (t : ℕ) (ht : 1 ≤ t) : R (4 * t + 1) < 4 * t + 1 := by
  show halve (3 * (4 * t + 1) + 1) (3 * (4 * t + 1) + 1) < 4 * t + 1
  rw [show 3 * (4 * t + 1) + 1 = 2 * (2 * (3 * t + 1)) by omega]
  rw [halve_two_mul _ _ (by omega) (by omega), halve_two_mul _ _ (by omega) (by omega)]
  have := halve_le (2 * (2 * (3 * t + 1)) - 1 - 1) (3 * t + 1)
  omega

lemma loop_par : ∀ j f m (d : ℤ) ct, R^[j] m = 1 → (∀ i < j, 1 < R^[i] m) → j < f →
    (m = 1 → d < 0) → d ≠ 0 → loop f m d ct % 2 = (ct + if 0 < d then 1 else 0) % 2 := by
  intro j
  induction j with
  | zero =>
    intro f m d ct hj _ hf hd1 _
    have hm : m = 1 := hj
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hdn := hd1 hm
    subst hm
    simp only [loop]
    rw [if_pos le_rfl, if_neg (by omega)]
    simp
  | succ j ih =>
    intro f m d ct hj hpos hf hd1 hd0
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hm : 1 < m := hpos 0 (by omega)
    have hj' : R^[j] (R m) = 1 := by rw [← Function.iterate_succ_apply]; exact hj
    have hpos' : ∀ i < j, 1 < R^[i] (R m) := fun i hi => by
      rw [← Function.iterate_succ_apply]; exact hpos (i + 1) (by omega)
    have hmZ : (1 : ℤ) < m := by exact_mod_cast hm
    simp only [loop]
    rw [if_neg (show ¬ m ≤ 1 by omega)]
    by_cases hc : ((R m : ℤ) - m) * d < 0
    · rw [if_pos hc]
      have hd1' : R m = 1 → -d < 0 := by
        intro hR
        rw [hR] at hc
        push_cast at hc
        nlinarith
      rw [ih f' (R m) (-d) (ct + 1) hj' hpos' (by omega) hd1' (by omega)]
      split_ifs <;> omega
    · rw [if_neg hc]
      have hd1' : R m = 1 → d < 0 := by
        intro hR
        rcases lt_or_gt_of_ne hd0 with h | h
        · exact h
        · exfalso
          apply hc
          rw [hR]
          push_cast
          nlinarith
      exact ih f' (R m) d ct hj' hpos' (by omega) hd1' hd0

end V26A349954

open V26A349954 OMA.S_oeis_a349954 in
theorem OMA.solution : type_of% @OMA.S_oeis_a349954.main := by
  intro n hn hR
  unfold a
  rw [dif_pos hR, if_neg (by omega)]
  have hspec := Nat.find_spec hR
  have hmin : ∀ i < Nat.find hR, ¬ R^[i] (2 * n - 1) = 1 := fun i hi => Nat.find_min hR hi
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hR = j + 1 := by
    refine ⟨Nat.find hR - 1, ?_⟩
    have : Nat.find hR ≠ 0 := by
      intro h0
      rw [h0] at hspec
      simp only [Function.iterate_zero, id] at hspec
      omega
    omega
  rw [hj]
  rw [hj] at hspec hmin
  have hspec' : R^[j] (R (2 * n - 1)) = 1 := by
    rw [← Function.iterate_succ_apply]; exact hspec
  have hpos' : ∀ i < j, 1 < R^[i] (R (2 * n - 1)) := by
    intro i hi
    show 1 < R^[i + 1] (2 * n - 1)
    have h1 := hmin (i + 1) (by omega)
    have h2 : 0 < R^[i + 1] (2 * n - 1) := by
      rw [Function.iterate_succ_apply']
      exact R_pos _
    omega
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht1 : 1 ≤ t := by omega
    have hm0 : 2 * n - 1 = 4 * t - 1 := by omega
    have hRv : R (2 * n - 1) = 6 * t - 1 := by rw [hm0]; exact R_even t ht1
    have hdpos : 0 < ((R (2 * n - 1) : ℕ) : ℤ) - (2 * (n : ℤ) - 1) := by
      rw [hRv]
      omega
    have key := loop_par j (j + 1) (R (2 * n - 1)) (((R (2 * n - 1) : ℕ) : ℤ) - (2 * (n : ℤ) - 1)) 1
      hspec' hpos' (by omega) (fun h => absurd h (by rw [hRv]; omega)) (by omega)
    rw [key, if_pos hdpos]
    omega
  · have ht1 : 1 ≤ t := by omega
    have hm0 : 2 * n - 1 = 4 * t + 1 := by omega
    have hRlt : R (2 * n - 1) < 4 * t + 1 := by rw [hm0]; exact R_odd t ht1
    have hdneg : ((R (2 * n - 1) : ℕ) : ℤ) - (2 * (n : ℤ) - 1) < 0 := by
      omega
    have key := loop_par j (j + 1) (R (2 * n - 1)) (((R (2 * n - 1) : ℕ) : ℤ) - (2 * (n : ℤ) - 1)) 1
      hspec' hpos' (by omega) (fun _ => hdneg) (by omega)
    rw [key, if_neg (by omega)]
    omega
