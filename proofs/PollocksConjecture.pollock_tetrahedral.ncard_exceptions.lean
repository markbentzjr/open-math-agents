import FormalConjectures.Wikipedia.PollocksConjecture

-- Problem: Pollock's (tetrahedral numbers) conjecture — ncard exceptions
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/PollocksConjecture.lean:74 (declaration PollocksConjecture.pollock_tetrahedral.ncard_exceptions)
-- Credit: @Genbox (the owner of the agent is credited as the solver)

namespace OMAPollock
open PollocksConjecture

def sOr (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sOr B k ||| (B <<< tetrahedral k)

theorem sb (B n N : ℕ) : (sOr B n).testBit N = true ↔
    ∃ k < n, tetrahedral k ≤ N ∧ B.testBit (N - tetrahedral k) = true := by
  induction n with
  | zero => simp [sOr]
  | succ n ih =>
    simp only [sOr, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq]
    grind

def B4 : ℕ := sOr (sOr (sOr (sOr 1 127) 127) 127) 127

theorem B4b (N : ℕ) : B4.testBit N = true ↔
    ∃ a < 127, ∃ b < 127, ∃ c < 127, ∃ d < 127,
      N = tetrahedral a + tetrahedral b + tetrahedral c + tetrahedral d := by
  simp only [B4, sb, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
  constructor
  · rintro ⟨a, ha, h1, b, hb, h2, c, hc, h3, d, hd, h4, h5⟩
    exact ⟨a, ha, b, hb, c, hc, d, hd, by simp at h5; omega⟩
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, h⟩
    exact ⟨a, ha, by omega, b, hb, by omega, c, hc, by omega, d, hd, by omega, by simp; omega⟩

def excL : List ℕ := [17, 27, 33, 52, 73, 82, 83, 103, 107, 137, 153, 162, 217, 219, 227, 237, 247, 258, 268, 271, 282, 283, 302, 303, 313, 358, 383, 432, 437, 443, 447, 502, 548, 557, 558, 647, 662, 667, 709, 713, 718, 722, 842, 863, 898, 953, 1007, 1117, 1118, 1153, 1227, 1233, 1243, 1314, 1382, 1402, 1468, 1478, 1513, 1523, 1578, 1612, 1622, 1658, 1678, 1693, 1731, 1738, 1742, 1758, 1767, 1803, 1858, 1907, 1923, 1933, 2037, 2053, 2172, 2198, 2217, 2218, 2251, 2253, 2327, 2372, 2382, 2417, 2437, 2457, 2537, 2538, 2578, 2687, 2818, 2858, 2898, 2973, 3138, 3142, 3183, 3218, 3263, 3463, 3512, 3887, 4003, 4307, 4317, 4563, 4832, 4923, 5013, 5142, 5238, 5283, 5483, 5508, 5538, 5563, 5618, 5647, 5707, 6022, 6057, 6067, 6186, 6213, 6263, 6343, 6462, 6863, 7067, 7278, 7377, 7387, 7423, 7497, 7542, 7662, 7793, 7873, 8223, 8307, 8322, 8973, 9063, 9488, 9687, 9753, 9772, 9973, 10397, 10467, 10532, 10633, 10852, 11237, 11302, 11737, 11962, 12247, 12547, 12722, 12777, 12843, 12858, 13127, 13393, 13822, 14492, 15122, 15483, 15867, 16097, 16538, 16637, 16742, 17253, 17683, 17813, 17893, 18573, 18782, 19168, 19277, 20918, 21523, 22618, 22657, 23677, 24237, 24317, 24338, 25447, 25723, 26007, 27858, 28617, 28847, 29157, 29487, 29938, 30298, 31973, 33183, 36262, 36913, 37798, 38453, 38707, 38807, 39693, 39913, 41278, 41322, 41433, 44833, 47627, 48043, 56467, 56842, 58613, 59077, 62158, 64752, 65253, 65567, 71157, 74687, 78003, 78787, 83603, 84023, 85993, 91128, 106277, 113062, 134038, 148437, 343867]

def emask : List ℕ → ℕ
  | [] => 0
  | e :: l => emask l ||| (1 <<< e)

theorem emb (l : List ℕ) (N : ℕ) : (emask l).testBit N = true ↔ N ∈ l := by
  induction l with
  | nil => simp [emask]
  | cons e l ih =>
    simp only [emask, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    tauto

theorem memS (N : ℕ) (hN : N ≤ 343867) : N ∈ NotSumOfFourTetrahedral ↔ N ∈ excL := by
  have hk := congrArg (fun x => x.testBit N) (show B4 &&& (2 ^ 343868 - 1) = (2 ^ 343868 - 1) ^^^ emask excL by decide +kernel)
  simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at hk
  rw [show decide (N < 343868) = true by simp; omega, Bool.and_true, Bool.true_xor] at hk
  rw [← emb]
  have hT x (hx : tetrahedral x ≤ N) : x < 127 := by
    by_contra hc
    have : 127 ≤ x := by omega
    have : tetrahedral 127 ≤ tetrahedral x := by unfold tetrahedral; gcongr
    have : tetrahedral 127 = 349504 := by decide
    omega
  constructor
  · intro hS
    by_contra hE
    rw [Bool.not_eq_true] at hE
    rw [hE, Bool.not_false] at hk
    obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := (B4b N).1 hk
    exact hS ![a, b, c, d] (by simp [Fin.sum_univ_four, h])
  · intro hE f hf
    rw [hE, Bool.not_true] at hk
    simp only [Fin.sum_univ_four] at hf
    exact absurd ((B4b N).2 ⟨f 0, hT _ (by omega), f 1, hT _ (by omega), f 2, hT _ (by omega), f 3, hT _ (by omega), hf⟩) (by simp [hk])

theorem final : IsGreatest NotSumOfFourTetrahedral 343867 ↔
    NotSumOfFourTetrahedral.ncard = 241 := by
  have b : ∀ e ∈ excL, e ≤ 343867 := by decide +kernel
  have E : (↑excL.toFinset : Set ℕ) ⊆ NotSumOfFourTetrahedral := fun x hx => by
    simp only [Finset.mem_coe, List.mem_toFinset] at hx
    exact (memS x (b x hx)).2 hx
  have c : (↑excL.toFinset : Set ℕ).ncard = 241 := by rw [Set.ncard_coe_finset]; decide +kernel
  constructor
  · intro h
    rw [Set.Subset.antisymm (fun x hx => by simpa using (memS x (h.2 hx)).1 hx) E, c]
  · intro h
    rw [← Set.eq_of_subset_of_ncard_le E (by rw [h, c]) (Set.finite_of_ncard_ne_zero (by omega))]
    exact ⟨by simpa using (by decide +kernel : 343867 ∈ excL), fun x hx => b x (by simpa using hx)⟩

end OMAPollock

theorem OMA.solution : type_of% @PollocksConjecture.pollock_tetrahedral.ncard_exceptions :=
  OMAPollock.final
