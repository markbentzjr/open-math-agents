import OMAStatements.S_oeis_a214973
import Mathlib

-- Problem: A214973: Number of terms in greedy representation of n using Fibonacci and Lucas numbers.
-- Upstream: statements/oeis-a214973.lean (declaration OMA.S_oeis_a214973.main)

namespace OMA.A214973Proof

open OMA.S_oeis_a214973

theorem L_succ (k : ℕ) : L (k + 1) = Nat.fib (k + 2) + Nat.fib k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => decide
    | 1, _ => decide
    | k + 2, ih =>
      have h1 : L (k + 1 + 1) = Nat.fib (k + 1 + 2) + Nat.fib (k + 1) := ih (k + 1) (by omega)
      have h0 : L (k + 1) = Nat.fib (k + 2) + Nat.fib k := ih k (by omega)
      have e : L (k + 2 + 1) = L (k + 1 + 1) + L (k + 1) := rfl
      have f1 : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 2 + 1) := Nat.fib_add_two
      have f2 : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := Nat.fib_add_two
      have f3 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have g1 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1 + 2) := rfl
      have g2 : Nat.fib (k + 1 + 1) = Nat.fib (k + 2) := rfl
      rw [e, h1, h0]
      omega

theorem B_one : B 1 := ⟨by norm_num, Or.inl ⟨1, by decide⟩⟩

theorem B_two : B 2 := ⟨by norm_num, Or.inl ⟨3, by decide⟩⟩

theorem B_fib (k : ℕ) (hk : 0 < Nat.fib k) : B (Nat.fib k) := ⟨hk, Or.inl ⟨k, rfl⟩⟩

theorem B_L (k : ℕ) : B (Nat.fib (k + 2) + Nat.fib k) := by
  refine ⟨?_, Or.inr ⟨k + 1, L_succ k⟩⟩
  have : 0 < Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
  omega

theorem fg_ge [DecidablePred B] {x m : ℕ} (hx : B x) (hxm : x ≤ m) :
    x ≤ Nat.findGreatest B m := Nat.le_findGreatest hxm hx

/-- Below `F(j+3)` every gap between consecutive basis elements is at most `F(j)`. -/
theorem gap [DecidablePred B] : ∀ j : ℕ, 1 ≤ j → ∀ m : ℕ, 1 ≤ m → m < Nat.fib (j + 3) →
    m - Nat.findGreatest B m < Nat.fib j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro m hm1 hm
    have h4 : Nat.fib (1 + 3) = 3 := by decide
    have h1 : Nat.fib 1 = 1 := by decide
    rw [h4] at hm
    rw [h1]
    have hb : B m := by
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl
      · exact B_one
      · exact B_two
    have := fg_ge hb le_rfl
    omega
  | succ j hj ih =>
    intro m hm1 hm
    have f4 : Nat.fib (j + 1 + 3) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
    have f3 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
    have f2 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
    have hle : Nat.findGreatest B m ≤ m := Nat.findGreatest_le m
    have hmono : Nat.fib j ≤ Nat.fib (j + 1) := Nat.fib_mono (by omega)
    by_cases hc : m < Nat.fib (j + 3)
    · have := ih m hm1 hc
      omega
    · have hF : B (Nat.fib (j + 3)) := B_fib _ (Nat.fib_pos.mpr (by omega))
      have h1 := fg_ge hF (not_lt.mp hc)
      by_cases hd : m < Nat.fib (j + 3) + Nat.fib (j + 1)
      · omega
      · have hL : B (Nat.fib (j + 1 + 2) + Nat.fib (j + 1)) := B_L (j + 1)
        have e : Nat.fib (j + 1 + 2) = Nat.fib (j + 3) := rfl
        rw [e] at hL
        have h2 := fg_ge hL (not_lt.mp hd)
        omega

/-- No basis element lies strictly between `F(k+2)` and `L(k+1) = F(k+2) + F(k)`. -/
theorem no_basis_between (k y : ℕ) (hy : B y) (h1 : Nat.fib (k + 2) < y)
    (h2 : y < Nat.fib (k + 2) + Nat.fib k) : False := by
  obtain ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := hy
  · by_cases hi : i ≤ k + 2
    · have := Nat.fib_mono hi
      omega
    · have h3 : Nat.fib (k + 3) ≤ Nat.fib i := Nat.fib_mono (by omega)
      have f3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have h4 : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
      omega
  · rcases i with _ | i
    · have hL0 : L 0 = 2 := rfl
      rw [hL0] at h1 h2
      rcases k with _ | k
      · have e2 : Nat.fib (0 + 2) = 1 := by decide
        have e0 : Nat.fib 0 = 0 := by decide
        omega
      · have h3 : Nat.fib 3 ≤ Nat.fib (k + 1 + 2) := Nat.fib_mono (by omega)
        have e3 : Nat.fib 3 = 2 := by decide
        omega
    · rw [L_succ] at h1 h2
      by_cases hi : k ≤ i
      · have a1 : Nat.fib (k + 2) ≤ Nat.fib (i + 2) := Nat.fib_mono (by omega)
        have a2 : Nat.fib k ≤ Nat.fib i := Nat.fib_mono hi
        omega
      · have a1 : Nat.fib (i + 2) ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
        have a2 : Nat.fib i ≤ Nat.fib k := Nat.fib_mono (by omega)
        have f2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
        omega

theorem fib_step (n : ℕ) :
    Nat.fib (3 * (n + 1) + 1) = 2 * Nat.fib (3 * n + 2) + Nat.fib (3 * n + 1) := by
  have e : 3 * (n + 1) + 1 = 3 * n + 2 + 2 := by ring
  have f1 : Nat.fib (3 * n + 2 + 2) = Nat.fib (3 * n + 2) + Nat.fib (3 * n + 2 + 1) :=
    Nat.fib_add_two
  have f2 : Nat.fib (3 * n + 1 + 2) = Nat.fib (3 * n + 1) + Nat.fib (3 * n + 1 + 1) :=
    Nat.fib_add_two
  have g1 : Nat.fib (3 * n + 2 + 1) = Nat.fib (3 * n + 1 + 2) := rfl
  have g2 : Nat.fib (3 * n + 1 + 1) = Nat.fib (3 * n + 2) := rfl
  rw [e]
  omega

theorem fib_M (n : ℕ) : Nat.fib (3 * n + 1) = 2 * A049651 n + 1 := by
  have hodd : ∀ n : ℕ, Nat.fib (3 * n + 1) % 2 = 1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have := fib_step n
      omega
  have := hodd n
  unfold A049651
  omega

theorem M_succ (n : ℕ) : A049651 (n + 1) = Nat.fib (3 * n + 2) + A049651 n := by
  have h1 := fib_M (n + 1)
  have h0 := fib_M n
  have := fib_step n
  omega

theorem greedy_zero (fuel : ℕ) : greedy fuel 0 = 0 := by
  cases fuel <;> simp [greedy]

open Classical in
theorem greedy_succ (fuel m : ℕ) (hm : m ≠ 0) :
    greedy (fuel + 1) m = 1 + greedy fuel (m - Nat.findGreatest B m) := by
  simp [greedy, hm]

open Classical in
theorem main_ind : ∀ n : ℕ,
    (∀ fuel m : ℕ, m ≤ fuel → m < A049651 (n + 1) → greedy fuel m < n + 1) ∧
    (∀ fuel : ℕ, A049651 (n + 1) ≤ fuel → greedy fuel (A049651 (n + 1)) = n + 1) := by
  intro n
  induction n with
  | zero =>
    have hA : A049651 (0 + 1) = 1 := by decide
    rw [hA]
    refine ⟨?_, ?_⟩
    · intro fuel m _ hm
      have : m = 0 := by omega
      subst this
      rw [greedy_zero]
      omega
    · intro fuel hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [greedy_succ f 1 (by norm_num)]
      have h1 : 1 ≤ Nat.findGreatest B 1 := fg_ge B_one le_rfl
      have h2 : Nat.findGreatest B 1 ≤ 1 := Nat.findGreatest_le 1
      have h3 : 1 - Nat.findGreatest B 1 = 0 := by omega
      rw [h3, greedy_zero]
  | succ n ih =>
    obtain ⟨ihP, ihQ⟩ := ih
    have hM : A049651 (n + 1 + 1) = Nat.fib (3 * (n + 1) + 2) + A049651 (n + 1) := M_succ (n + 1)
    have hodd : Nat.fib (3 * (n + 1) + 1) = 2 * A049651 (n + 1) + 1 := fib_M (n + 1)
    -- Fibonacci bookkeeping, all indices written as 3 * n + c
    have i5 : 3 * (n + 1) + 2 = 3 * n + 5 := by ring
    have i4 : 3 * (n + 1) + 1 = 3 * n + 4 := by ring
    rw [i5] at hM
    rw [i4] at hodd
    have f5 : Nat.fib (3 * n + 5) = Nat.fib (3 * n + 3) + Nat.fib (3 * n + 4) := Nat.fib_add_two
    have f4 : Nat.fib (3 * n + 4) = Nat.fib (3 * n + 2) + Nat.fib (3 * n + 3) := Nat.fib_add_two
    have f3 : Nat.fib (3 * n + 3) = Nat.fib (3 * n + 1) + Nat.fib (3 * n + 2) := Nat.fib_add_two
    have p1 : 0 < Nat.fib (3 * n + 1) := Nat.fib_pos.mpr (by omega)
    have p5 : 0 < Nat.fib (3 * n + 5) := Nat.fib_pos.mpr (by omega)
    have m23 : Nat.fib (3 * n + 2) ≤ Nat.fib (3 * n + 3) := Nat.fib_mono (by omega)
    have hF : B (Nat.fib (3 * n + 5)) := B_fib _ p5
    set M := A049651 (n + 1) with hMdef
    set F := Nat.fib (3 * n + 5) with hFdef
    rw [hM]
    refine ⟨?_, ?_⟩
    · intro fuel m hmf hm
      by_cases hm0 : m = 0
      · subst hm0
        rw [greedy_zero]
        omega
      · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        rw [greedy_succ f m hm0]
        have hb1 : 1 ≤ Nat.findGreatest B m := fg_ge B_one (by omega)
        have hb2 : Nat.findGreatest B m ≤ m := Nat.findGreatest_le m
        have hr : m - Nat.findGreatest B m < M := by
          by_cases hc : F ≤ m
          · have := fg_ge hF hc
            omega
          · have hg := gap (3 * n + 2) (by omega) m (by omega) (by
              have e : 3 * n + 2 + 3 = 3 * n + 5 := by ring
              rw [e]
              omega)
            omega
        have := ihP f (m - Nat.findGreatest B m) (by omega) hr
        omega
    · intro fuel hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [greedy_succ f (F + M) (by omega)]
      have hge : F ≤ Nat.findGreatest B (F + M) := fg_ge hF (by omega)
      have hle : Nat.findGreatest B (F + M) ≤ F := by
        by_contra hcon
        have hB : B (Nat.findGreatest B (F + M)) := Nat.findGreatest_spec (show F ≤ F + M by omega) hF
        have hub : Nat.findGreatest B (F + M) ≤ F + M := Nat.findGreatest_le _
        have e : Nat.fib (3 * n + 3 + 2) = F := rfl
        exact no_basis_between (3 * n + 3) _ hB (by rw [e]; omega) (by rw [e]; omega)
      have hfg : Nat.findGreatest B (F + M) = F := le_antisymm hle hge
      have hsub : F + M - F = M := by omega
      rw [hfg, hsub, ihQ f (by omega)]
      omega

end OMA.A214973Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a214973.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hP, hQ⟩ := OMA.A214973Proof.main_ind k
  refine ⟨hQ _ le_rfl, ?_⟩
  intro m _ hm
  have := hP m m le_rfl hm
  show OMA.S_oeis_a214973.greedy m m ≠ k + 1
  omega
