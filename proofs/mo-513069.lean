import OMAStatements.S_mo_513069
import Mathlib

open OMA.S_mo_513069

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513069.main) := by
  intro h
  obtain ⟨s, hs, _, hcycle⟩ := h 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have hspos : 0 < s := by omega
  have hthird := (hcycle s hspos (Nat.ModEq.refl s)).2.2
  change ((s * 4) * (s * 2)) % (s * 4 + s * 2) = s * 3 at hthird
  rw [show (s * 4) * (s * 2) = s * (8 * s) by ring,
    show s * 4 + s * 2 = s * 6 by ring, Nat.mul_mod_mul_left] at hthird
  have hrem : (8 * s) % 6 = 3 := Nat.eq_of_mul_eq_mul_left hspos hthird
  omega
