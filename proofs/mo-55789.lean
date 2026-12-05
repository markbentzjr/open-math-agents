import OMAStatements.S_mo_55789
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_55789.main := by
  intro h g hb ha gb ga μ₁ μ₂ m0 m1 m4 m3
  constructor
  · intro y hy
    have e0 : h 0 y = (h (0 + 1) y + h (0 - 1) y) / 2 := ha y 0 (by decide)
    have e1 : h 1 y = (h (1 + 1) y + h (1 - 1) y) / 2 := ha y 1 (by decide)
    have e2 : h 2 y = (h (2 + 1) y + h (2 - 1) y) / 2 := ha y 2 (by decide)
    rw [show (0 : ZMod 5) + 1 = 1 by decide, show (0 : ZMod 5) - 1 = 4 by decide] at e0
    rw [show (1 : ZMod 5) + 1 = 2 by decide, show (1 : ZMod 5) - 1 = 0 by decide] at e1
    rw [show (2 : ZMod 5) + 1 = 3 by decide, show (2 : ZMod 5) - 1 = 1 by decide] at e2
    have b3 : h 3 y = if (3 : ZMod 5) = y then 1 else 0 := hb y 3 (by decide)
    have b4 : h 4 y = if (4 : ZMod 5) = y then 1 else 0 := hb y 4 (by decide)
    rw [Finset.sum_pair (show (0 : ZMod 5) ≠ 1 by decide), m0, m1]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [if_pos rfl] at b3
      rw [if_neg (show (4 : ZMod 5) ≠ 3 by decide)] at b4
      rw [m3]
      linarith
    · rw [if_neg (show (3 : ZMod 5) ≠ 4 by decide)] at b3
      rw [if_pos rfl] at b4
      rw [m4]
      linarith
  · intro y hy
    have e2 : g 2 y = (g (2 + 1) y + g (2 - 1) y) / 2 := ga y 2 (by decide)
    have e3 : g 3 y = (g (3 + 1) y + g (3 - 1) y) / 2 := ga y 3 (by decide)
    have e4 : g 4 y = (g (4 + 1) y + g (4 - 1) y) / 2 := ga y 4 (by decide)
    rw [show (2 : ZMod 5) + 1 = 3 by decide, show (2 : ZMod 5) - 1 = 1 by decide] at e2
    rw [show (3 : ZMod 5) + 1 = 4 by decide, show (3 : ZMod 5) - 1 = 2 by decide] at e3
    rw [show (4 : ZMod 5) + 1 = 0 by decide, show (4 : ZMod 5) - 1 = 3 by decide] at e4
    have b0 : g 0 y = if (0 : ZMod 5) = y then 1 else 0 := gb y 0 (by decide)
    have b1 : g 1 y = if (1 : ZMod 5) = y then 1 else 0 := gb y 1 (by decide)
    rw [Finset.sum_pair (show (3 : ZMod 5) ≠ 4 by decide), m3, m4]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [if_pos rfl] at b0
      rw [if_neg (show (1 : ZMod 5) ≠ 0 by decide)] at b1
      rw [m0]
      linarith
    · rw [if_neg (show (0 : ZMod 5) ≠ 1 by decide)] at b0
      rw [if_pos rfl] at b1
      rw [m1]
      linarith
