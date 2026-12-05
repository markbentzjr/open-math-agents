import OMAStatements.S_oeis_a307407
import Mathlib

open OMA.S_oeis_a307407

theorem sq_even (k : ℕ) (st : Option ℕ) (hst : ∀ y, st = some y → 2 ∣ y) :
    ∀ y, squeezed k st = some y → 2 ∣ y := by
  induction k with
  | zero => intro y hy; exact hst y hy
  | succ k ih =>
    intro y hy
    simp only [squeezed] at hy
    cases h : squeezed k st with
    | none => rw [h] at hy; simp at hy
    | some x =>
      rw [h] at hy
      simp only [Option.bind_some] at hy
      unfold divide at hy
      split_ifs at hy
      · simp only [Option.map_some, Option.some.injEq] at hy
        exact ⟨_, hy.symm⟩
      · simp at hy

theorem start_even (r j : ℕ) : ∀ y,
    (if j % 2 = 0 then some (4 * seed r) else (divide (seed r)).map (4 * ·)) = some y →
      2 ∣ y ∧ y ≠ 8 := by
  intro y hy
  split_ifs at hy
  · simp only [Option.some.injEq] at hy
    simp only [seed] at hy
    exact ⟨⟨2 * (6 * r + 4), by omega⟩, by omega⟩
  · unfold divide at hy
    split_ifs at hy
    · simp only [Option.map_some, Option.some.injEq, seed] at hy
      exact ⟨⟨2 * ((6 * r + 4 - 1) / 3), by omega⟩, by omega⟩
    · simp at hy

theorem cand_ne (r j : ℕ) : candidate r j ≠ some 8 := by
  intro h
  unfold candidate at h
  simp only at h
  have hS := start_even r j
  generalize (if j % 2 = 0 then some (4 * seed r) else (divide (seed r)).map (4 * ·)) = st at h hS
  have hE := sq_even (j / 4) st (fun y hy => (hS y hy).1)
  by_cases h4 : j % 4 < 2
  · rw [if_pos h4] at h
    cases hk : j / 4 with
    | zero =>
      rw [hk] at h
      simp only [squeezed] at h
      exact (hS 8 h).2 rfl
    | succ k =>
      have hE' := sq_even k st (fun y hy => (hS y hy).1)
      rw [hk] at h
      simp only [squeezed] at h
      cases hs : squeezed k st with
      | none => rw [hs] at h; simp at h
      | some x =>
        rw [hs] at h
        have := hE' x hs
        simp only [Option.bind_some] at h
        unfold divide at h
        split_ifs at h
        · simp only [Option.map_some, Option.some.injEq] at h
          omega
        · simp at h
  · rw [if_neg h4] at h
    cases hs : squeezed (j / 4) st with
    | none => rw [hs] at h; simp at h
    | some x =>
      rw [hs] at h
      have := hE x hs
      simp only [Option.bind_some] at h
      unfold divide at h
      split_ifs at h
      simp only [Option.some.injEq] at h
      omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a307407.main) := by
  rintro ⟨-, h⟩
  obtain ⟨p, hp, -⟩ := h 8 (by norm_num)
  unfold printed at hp
  split_ifs at hp
  unfold wordPrefix at hp
  split_ifs at hp
  exact cand_ne p.1 p.2 hp
