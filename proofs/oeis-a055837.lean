import OMAStatements.S_oeis_a055837

namespace A055837Sol

open OMA.S_oeis_a055837

def U (n : ℕ) (k : ℤ) : ℤ := if k < 0 then 0 else (T n k.toNat : ℤ)

theorem T_rec0 (m : ℕ) : T (m + 2) 0 = T (m + 1) 0 + T m 0 := by
  simp [T]

theorem T_recS (m k : ℕ) :
    T (m + 2) (k + 1) = T (m + 1) k + T (m + 1) (k + 1) + T m (k + 1) := by
  simp [T]

theorem U_neg (r : ℕ) (k : ℤ) (h : k < 0) : U r k = 0 := by
  simp [U, h]

theorem U_nat (r c : ℕ) : U r (c : ℤ) = (T r c : ℤ) := by
  simp [U]

theorem U_rec (m : ℕ) (k : ℤ) : U (m + 2) k = U (m + 1) (k - 1) + U (m + 1) k + U m k := by
  rcases lt_or_ge k 0 with h | h
  · have hz : ∀ r, U r k = 0 := fun r => U_neg r k h
    have hz' : ∀ r, U r (k - 1) = 0 := fun r => U_neg r (k - 1) (by omega)
    simp only [hz, hz']
    ring
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases c with
    | zero =>
      have e : ((0 : ℕ) : ℤ) - 1 < 0 := by norm_num
      rw [U_neg _ _ e, U_nat, U_nat, U_nat, T_rec0]
      push_cast <;> ring
    | succ c =>
      have e : ((c + 1 : ℕ) : ℤ) - 1 = (c : ℤ) := by omega
      rw [e, U_nat, U_nat, U_nat, U_nat, T_recS]
      push_cast <;> ring

theorem RECg (m m1 m2 : ℕ) (a b : ℤ) (h1 : m1 = m + 1) (h2 : m2 = m + 2) (hb : b = a - 1) :
    U m2 a = U m1 b + U m1 a + U m a := by
  subst h1 h2 hb
  exact U_rec m a

theorem U0 (k : ℤ) : U 0 k = if k = 0 then 1 else 0 := by
  rcases lt_or_ge k 0 with h | h
  · rw [U_neg _ _ h, if_neg (by omega)]
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [U_nat]
    cases c <;> simp [T] <;> omega

theorem U1 (k : ℤ) : U 1 k = if k = 0 then 1 else 0 := by
  rcases lt_or_ge k 0 with h | h
  · rw [U_neg _ _ h, if_neg (by omega)]
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [U_nat]
    cases c <;> simp [T] <;> omega

theorem U2 (k : ℤ) : U 2 k = if k = 0 then 2 else if k = 1 then 1 else 0 := by
  have h := U_rec 0 k
  simp only [zero_add] at h
  rw [h, U1, U1, U0]
  split_ifs <;> omega

def E1P (n : ℕ) : Prop := ∀ (n1 : ℕ) (N k k1 : ℤ), n1 = n + 1 → (n : ℤ) = N → k1 = k + 1 →
  -(N + k) * U n k + (k + 1) * U n k1 + (k - N) * U n1 k + 3 * (k + 1) * U n1 k1 = 0

def E2P (n : ℕ) : Prop := ∀ (n1 : ℕ) (N k k1 : ℤ), n1 = n + 1 → (n : ℤ) = N → k1 = k + 1 →
  (k + N) * (2 * k - N + 3) * U n k + 5 * (k + 1) * (2 * k - N) * U n k1
    + (k - N) * (4 * k - 2 * N + 3) * U n1 k = 0

theorem E1_base0 : E1P 0 := by
  intro n1 N k k1 h1 hN hk
  subst h1 hk
  have hN' : N = 0 := by simpa using hN.symm
  subst hN'
  simp only [zero_add, U0, U1]
  rcases (show k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with hk | rfl | rfl | rfl | hk
  · split_ifs <;> omega
  · norm_num
  · norm_num
  · norm_num
  · split_ifs <;> omega

theorem E1_base1 : E1P 1 := by
  intro n1 N k k1 h1 hN hk
  subst h1 hk
  have hN' : N = 1 := by simpa using hN.symm
  subst hN'
  simp only [Nat.reduceAdd, U1, U2]
  rcases (show k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with hk | rfl | rfl | rfl | hk
  · split_ifs <;> omega
  · norm_num
  · norm_num
  · norm_num
  · split_ifs <;> omega

theorem E1_step (n : ℕ) (h0 : E1P n) (h1 : E1P (n + 1)) : E1P (n + 2) := by
  intro n1 N k k1 hn1 hN hk
  have hN1 : ((n + 1 : ℕ) : ℤ) = N - 1 := by omega
  have hN0 : ((n : ℕ) : ℤ) = N - 2 := by omega
  have A := h1 (n + 2) (N - 1) (k - 1) k (by omega) hN1 (by ring)
  have B := h1 (n + 2) (N - 1) k k1 (by omega) hN1 hk
  have C := h0 (n + 1) (N - 2) k k1 rfl hN0 hk
  have r1 := RECg n (n + 1) (n + 2) k (k - 1) rfl rfl rfl
  have r2 := RECg n (n + 1) (n + 2) k1 k rfl rfl (by omega)
  have r3 := RECg (n + 1) (n + 2) n1 k (k - 1) rfl (by omega) rfl
  have r4 := RECg (n + 1) (n + 2) n1 k1 k rfl (by omega) (by omega)
  linear_combination A + B + C + (2 - k - N) * r1 + (1 + k) * r2 + (k - N) * r3 + (3 + 3 * k) * r4

theorem E1_both (n : ℕ) : E1P n ∧ E1P (n + 1) := by
  induction n with
  | zero => exact ⟨E1_base0, E1_base1⟩
  | succ n ih => exact ⟨ih.2, E1_step n ih.1 ih.2⟩

theorem E1_all (n : ℕ) : E1P n := (E1_both n).1

theorem E2_base0 : E2P 0 := by
  intro n1 N k k1 h1 hN hk
  subst h1 hk
  have hN' : N = 0 := by simpa using hN.symm
  subst hN'
  simp only [zero_add, U0, U1]
  rcases (show k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with hk | rfl | rfl | rfl | hk
  · split_ifs <;> omega
  · norm_num
  · norm_num
  · norm_num
  · split_ifs <;> omega

theorem E2_base1 : E2P 1 := by
  intro n1 N k k1 h1 hN hk
  subst h1 hk
  have hN' : N = 1 := by simpa using hN.symm
  subst hN'
  simp only [Nat.reduceAdd, U1, U2]
  rcases (show k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with hk | rfl | rfl | rfl | hk
  · split_ifs <;> omega
  · norm_num
  · norm_num
  · norm_num
  · split_ifs <;> omega

theorem E2_step (n : ℕ) (h0 : E2P n) (h1 : E2P (n + 1)) : E2P (n + 2) := by
  intro n1 N k k1 hn1 hN hk
  have hN1 : ((n + 1 : ℕ) : ℤ) = N - 1 := by omega
  have hN0 : ((n : ℕ) : ℤ) = N - 2 := by omega
  have A := h1 (n + 2) (N - 1) (k - 1) k (by omega) hN1 (by ring)
  have B := h1 (n + 2) (N - 1) k k1 (by omega) hN1 hk
  have C := h0 (n + 1) (N - 2) k k1 rfl hN0 hk
  have r1 := RECg n (n + 1) (n + 2) k (k - 1) rfl rfl rfl
  have r2 := RECg n (n + 1) (n + 2) k1 k rfl rfl (by omega)
  have r3 := RECg (n + 1) (n + 2) n1 k (k - 1) rfl (by omega) rfl
  have e1 := E1_all n (n + 1) (N - 2) k k1 rfl hN0 hk
  have e2 := E1_all (n + 1) (n + 2) (N - 1) (k - 1) k (by omega) hN1 (by ring)
  have e3 := E1_all (n + 1) (n + 2) (N - 1) k k1 (by omega) hN1 hk
  linear_combination A + B + C + (-4 * k + 2 * k ^ 2 + 2 * N + N * k - N ^ 2) * r1
    + (15 + 25 * k + 10 * k ^ 2 - 5 * N - 5 * N * k) * r2
    + (3 * k + 4 * k ^ 2 - 3 * N - 6 * N * k + 2 * N ^ 2) * r3 + 5 * e1 + 2 * e2 - 5 * e3

theorem E2_both (n : ℕ) : E2P n ∧ E2P (n + 1) := by
  induction n with
  | zero => exact ⟨E2_base0, E2_base1⟩
  | succ n ih => exact ⟨ih.2, E2_step n ih.1 ih.2⟩

theorem E2_all (n : ℕ) : E2P n := (E2_both n).1

theorem diag (m : ℕ) : a (m + 2) = U (2 * m + 7) ((m:ℤ) + 2) ∧ a (m + 1) = U (2 * m + 5) ((m:ℤ) + 1)
    ∧ a m = U (2 * m + 3) (m:ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((m:ℤ) + 2) = ((m + 2 : ℕ) : ℤ) by omega, U_nat]
    simp only [a]
    rw [show 2 * (m + 2) + 3 = 2 * m + 7 by ring]
  · rw [show ((m:ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega, U_nat]
    simp only [a]
    rw [show 2 * (m + 1) + 3 = 2 * m + 5 by ring]
  · rw [U_nat]
    rfl

end A055837Sol

open A055837Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a055837.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨d2, d1, d0⟩ := diag m
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, d2, d1, d0]
  push_cast
  have h0 := E1_all (2 * m + 3) (2 * m + 4) (2 * (m:ℤ) + 3) (m:ℤ) ((m:ℤ) + 1) (by omega) (by omega) (by ring)
  have h1 := E2_all (2 * m + 3) (2 * m + 4) (2 * (m:ℤ) + 3) (m:ℤ) ((m:ℤ) + 1) (by omega) (by omega) (by ring)
  have h2 := E2_all (2 * m + 4) (2 * m + 5) (2 * (m:ℤ) + 4) (m:ℤ) ((m:ℤ) + 1) (by omega) (by omega) (by ring)
  have h3 := E1_all (2 * m + 4) (2 * m + 5) (2 * (m:ℤ) + 4) ((m:ℤ) + 1) ((m:ℤ) + 2) (by omega) (by omega) (by ring)
  have h4 := E2_all (2 * m + 4) (2 * m + 5) (2 * (m:ℤ) + 4) ((m:ℤ) + 1) ((m:ℤ) + 2) (by omega) (by omega) (by ring)
  have h5 := E1_all (2 * m + 5) (2 * m + 6) (2 * (m:ℤ) + 5) (m:ℤ) ((m:ℤ) + 1) (by omega) (by omega) (by ring)
  have h6 := E2_all (2 * m + 5) (2 * m + 6) (2 * (m:ℤ) + 5) (m:ℤ) ((m:ℤ) + 1) (by omega) (by omega) (by ring)
  have h7 := E2_all (2 * m + 5) (2 * m + 6) (2 * (m:ℤ) + 5) ((m:ℤ) + 1) ((m:ℤ) + 2) (by omega) (by omega) (by ring)
  have h8 := E1_all (2 * m + 6) (2 * m + 7) (2 * (m:ℤ) + 6) (m:ℤ) ((m:ℤ) + 1) (by omega) (by omega) (by ring)
  have h9 := E2_all (2 * m + 6) (2 * m + 7) (2 * (m:ℤ) + 6) (m:ℤ) ((m:ℤ) + 1) (by omega) (by omega) (by ring)
  have h10 := E1_all (2 * m + 6) (2 * m + 7) (2 * (m:ℤ) + 6) ((m:ℤ) + 1) ((m:ℤ) + 2) (by omega) (by omega) (by ring)
  have h11 := E2_all (2 * m + 6) (2 * m + 7) (2 * (m:ℤ) + 6) ((m:ℤ) + 1) ((m:ℤ) + 2) (by omega) (by omega) (by ring)
  have hD : ((540 + 540*(m:ℤ)) : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hD
  linear_combination (313200 + 541620*(m:ℤ) + 301320*(m:ℤ)^2 + 53460*(m:ℤ)^3) * h0 + (20880 + 36108*(m:ℤ) + 20088*(m:ℤ)^2 + 3564*(m:ℤ)^3) * h1 + (-187920 - 246672*(m:ℤ) - 104112*(m:ℤ)^2 - 14256*(m:ℤ)^3) * h2 + (1044000 + 1875000*(m:ℤ) + 996000*(m:ℤ)^2 + 165000*(m:ℤ)^3) * h3 + (104400 + 187500*(m:ℤ) + 99600*(m:ℤ)^2 + 16500*(m:ℤ)^3) * h4 + (-613440 - 602000*(m:ℤ) - 194880*(m:ℤ)^2 - 20680*(m:ℤ)^3) * h5 + (-69120 - 60800*(m:ℤ) - 17040*(m:ℤ)^2 - 1540*(m:ℤ)^3) * h6 + (208800 + 375000*(m:ℤ) + 199200*(m:ℤ)^2 + 33000*(m:ℤ)^3) * h7 + (81000 + 85950*(m:ℤ) + 26325*(m:ℤ)^2 + 2475*(m:ℤ)^3) * h8 + (9000 + 9550*(m:ℤ) + 2925*(m:ℤ)^2 + 275*(m:ℤ)^3) * h9 + (64800 + 120600*(m:ℤ) + 65700*(m:ℤ)^2 + 9900*(m:ℤ)^3) * h10 + (3240 + 6030*(m:ℤ) + 3285*(m:ℤ)^2 + 495*(m:ℤ)^3) * h11
