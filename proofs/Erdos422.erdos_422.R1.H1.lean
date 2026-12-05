import OMAReductions.R_Erdos422_erdos_422_R1
import Mathlib

-- Step Erdos422.erdos_422.R1.H1: hypothesis H1 of reduction Erdos422.erdos_422.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos422_erdos_422_R1.H1 := by
  intro H f hf
  obtain ⟨h1, h2, hrec⟩ := hf
  let g : ℕ → ℕ := fun n => if h : 0 < n then ((f ⟨n, h⟩ : ℕ+) : ℕ) else 0
  have hg : ∀ n (h : 0 < n), g n = ((f ⟨n, h⟩ : ℕ+) : ℕ) := by
    intro n h
    simp [g, h]
  have hg' : ∀ p : ℕ+, g p = (f p : ℕ) := by
    intro p
    rw [hg p p.pos]
    rfl
  have g0 : g 0 = 0 := by simp [g]
  have g1 : g 1 = 1 := by
    have := hg' 1
    rw [h1] at this
    simpa using this
  have g2 : g 2 = 1 := by
    have := hg' 2
    rw [h2] at this
    simpa using this
  have gpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ g n := by
    intro n hn
    rw [hg n (by omega)]
    exact PNat.pos _
  have grec : ∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2)) := by
    intro n hn
    obtain ⟨p, hpn⟩ : ∃ p : ℕ+, (p : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
    have hp : 2 < p := by
      rw [← PNat.coe_lt_coe, hpn]
      simpa using (show 2 < n by omega)
    obtain ⟨a, b, c⟩ := hrec p hp
    have e1 : n - 1 = ((p - 1 : ℕ+) : ℕ) := by
      rw [PNat.sub_coe, if_pos (by rw [← PNat.coe_lt_coe, hpn]; simpa using (show 1 < n by omega))]
      simp [hpn]
    have e2 : n - 2 = ((p - 2 : ℕ+) : ℕ) := by
      rw [PNat.sub_coe, if_pos (by rw [← PNat.coe_lt_coe, hpn]; simpa using (show 2 < n by omega))]
      simp [hpn]
    have a' : (f (p - 1) : ℕ) < n := by
      rw [← hpn]
      exact (PNat.coe_lt_coe _ _).mpr a
    have b' : (f (p - 2) : ℕ) < n := by
      rw [← hpn]
      exact (PNat.coe_lt_coe _ _).mpr b
    have r1 : n - (f (p - 1) : ℕ) = ((p - f (p - 1) : ℕ+) : ℕ) := by
      rw [PNat.sub_coe, if_pos a, hpn]
    have r2 : n - (f (p - 2) : ℕ) = ((p - f (p - 2) : ℕ+) : ℕ) := by
      rw [PNat.sub_coe, if_pos b, hpn]
    have gn : g n = (f p : ℕ) := by
      rw [← hg' p, hpn]
    have q1 : g (n - 1) = (f (p - 1) : ℕ) := by
      rw [e1, hg']
    have q2 : g (n - 2) = (f (p - 2) : ℕ) := by
      rw [e2, hg']
    rw [q1, q2]
    refine ⟨a', b', ?_⟩
    rw [r1, r2, hg', hg', gn, c, PNat.add_coe]
  have key := H g g0 g1 g2 gpos grec
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨m, hm, hmx⟩ := key a
  refine ⟨(⟨m, by have := a.pos; omega⟩ : ℕ+), ?_, ?_⟩
  · intro x hx
    apply hmx x x.pos
    rw [hg' x, hx]
    rfl
  · exact (PNat.coe_lt_coe a ⟨m, by have := a.pos; omega⟩).mp hm
