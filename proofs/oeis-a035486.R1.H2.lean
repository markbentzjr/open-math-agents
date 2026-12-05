import OMAReductions.R_oeis_a035486_R1
import Mathlib

-- Step oeis-a035486.R1.H2: hypothesis H2 of reduction oeis-a035486.R1
-- Credit: @ehsanmok

namespace OMA.Step_a035486
open OMA.S_oeis_a035486

theorem nextRow_pos (i : ℕ) (t : ℕ → ℕ) (h : ∀ c, 1 ≤ t c) (c : ℕ) : 1 ≤ nextRow i t c := by
  unfold nextRow
  dsimp only
  split_ifs <;> exact h _

theorem row_pos : ∀ i c, 1 ≤ row i c
  | 0, c => by simp [row]
  | 1, c => by simp [row]
  | i + 2, c => by
    show 1 ≤ nextRow (i + 1) (row (i + 1)) c
    exact nextRow_pos _ _ (row_pos (i + 1)) c

theorem H1 : Set.MapsTo diag {i : ℕ | 1 ≤ i} {n : ℕ | 1 ≤ n} := by
  intro i _
  exact row_pos i (i - 1)

def sig (i c : ℕ) : ℕ :=
  if c + 1 ≤ 2 * i - 2 then
    (if (c + 1) % 2 = 1 then i + (c + 1 + 1) / 2 - 1 else i - (c + 1) / 2 - 1)
  else c + 1 + 1 - 1

theorem sig_inj (i : ℕ) : Function.Injective (sig i) := by
  intro a b h
  unfold sig at h
  split_ifs at h <;> omega

theorem sig_ne (i : ℕ) (hi : 1 ≤ i) (c : ℕ) : sig i c ≠ i - 1 := by
  unfold sig
  split_ifs <;> omega

theorem nextRow_eq (i : ℕ) (t : ℕ → ℕ) (c : ℕ) : nextRow i t c = t (sig i c) := by
  unfold nextRow sig
  dsimp only
  split_ifs <;> rfl

theorem row_succ (i : ℕ) (hi : 1 ≤ i) (c : ℕ) : row (i + 1) c = row i (sig i c) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  show nextRow (k + 1) (row (k + 1)) c = _
  exact nextRow_eq _ _ _

theorem row_inj : ∀ i, Function.Injective (row i)
  | 0 => fun a b h => by simpa [row] using h
  | 1 => fun a b h => by simpa [row] using h
  | i + 2 => fun a b h => by
    rw [row_succ (i + 1) (by omega), row_succ (i + 1) (by omega)] at h
    exact sig_inj _ (row_inj (i + 1) h)

theorem row_sub (i : ℕ) (hi : 1 ≤ i) : ∀ n c, ∃ d, row (i + 1 + n) c = row (i + 1) d
  | 0, c => ⟨c, rfl⟩
  | n + 1, c => by
    obtain ⟨d, hd⟩ := row_sub i hi n (sig (i + 1 + n) c)
    refine ⟨d, ?_⟩
    rw [show i + 1 + (n + 1) = (i + 1 + n) + 1 by omega, row_succ _ (by omega)]
    exact hd

theorem diag_not (i : ℕ) (hi : 1 ≤ i) (d : ℕ) : row (i + 1) d ≠ diag i := by
  intro h
  rw [row_succ i hi] at h
  exact sig_ne i hi d (row_inj i h)

theorem lt_case (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) : diag b ≠ diag a := by
  obtain ⟨n, rfl⟩ : ∃ n, b = a + 1 + n := ⟨b - a - 1, by omega⟩
  obtain ⟨d, hd⟩ := row_sub a ha n (a + 1 + n - 1)
  unfold diag
  rw [hd]
  exact diag_not a ha d

theorem H2 : Set.InjOn diag {i : ℕ | 1 ≤ i} := by
  intro a ha b hb h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h.symm (lt_case a b ha hab)
  · exact hab
  · exact absurd h (lt_case b a hb hab)

end OMA.Step_a035486

theorem OMA.solution : OMA.R_oeis_a035486_R1.H2 := OMA.Step_a035486.H2
