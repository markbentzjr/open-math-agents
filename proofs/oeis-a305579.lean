import OMAStatements.S_oeis_a305579
import Mathlib

open OMA.S_oeis_a305579

theorem OMA.solution : type_of% @OMA.S_oeis_a305579.main := by
  constructor
  · intro k hk
    simpa [good, row, rows] using (hk.2 0).1
  · intro h
    have h4 : good 4 := h (by norm_num)
    have : row 4 1 = 6 := by simpa using (h4.2 1).2
    have h5 : allowed [4] 5 := by
      constructor
      · simp
      · intro s hs hn
        have he : s = {0} := by
          ext i
          constructor
          · intro hi
            have := hs hi
            simp only [List.length_singleton, Finset.mem_range] at this
            simp only [Finset.mem_singleton]
            omega
          · intro hi
            simp only [Finset.mem_singleton] at hi
            subst i
            obtain ⟨j, hj⟩ := hn
            have hj0 := hs hj
            simp only [List.length_singleton, Finset.mem_range] at hj0
            have : j = 0 := by omega
            simpa [this] using hj
        subst s
        norm_num
    have lo : 5 ≤ sInf {m : ℕ | allowed [4] m} := by
      have hm : allowed [4] (sInf {m : ℕ | allowed [4] m}) :=
        Nat.sInf_mem (s := {m : ℕ | allowed [4] m}) ⟨5, h5⟩
      have := hm.1
      change 4 < sInf {m : ℕ | allowed [4] m} at this
      omega
    have hi : sInf {m : ℕ | allowed [4] m} ≤ 5 := Nat.sInf_le h5
    have heq : sInf {m : ℕ | allowed [4] m} = 5 := by omega
    have heq' : row 4 1 = 5 := by
      change sInf {m : ℕ | allowed [4] m} = 5
      exact heq
    omega

