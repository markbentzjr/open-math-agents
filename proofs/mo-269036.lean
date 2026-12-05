import OMAStatements.S_mo_269036
import Mathlib

open Filter Topology OMA.S_mo_269036

theorem OMA.solution : type_of% @OMA.S_mo_269036.main := by
  intro s hs hs1
  let w (i : ℕ) : ℝ := if i = 0 then s else 1
  let P (i j : ℕ) : ℝ := if j = i+1 then w i else 0
  have hw (i : ℕ) : 0 ≤ w i ∧ w i ≤ 1 := by
    by_cases h : i = 0 <;> simp_all [w]
  have step (n i : ℕ) : survive P (n+1) i = w i * survive P n (i+1) := by
    simp [survive, P, ite_mul]
  have pos (n i : ℕ) : survive P n (i+1) = 1 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [step, ih]; simp [w]
  have atzero (n : ℕ) : survive P (n+1) 0 = s := by rw [step, pos]; simp [w]
  have upper (n i : ℕ) : survive P n i ≤ 1 := by
    cases i with
    | zero => cases n with | zero => exact le_rfl | succ n => simpa [atzero] using hs1
    | succ i => rw [pos]
  have hsup (n : ℕ) : sSup (Set.range (survive P n)) = 1 := by
    apply le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact upper n i))
    rw [← pos n 0]
    exact le_csSup ⟨1, by rintro _ ⟨i,rfl⟩; exact upper n i⟩ (Set.mem_range_self 1)
  refine ⟨P, ?_, ?_, ?_, ?_, hsup, ?_⟩
  · intro i j; by_cases h : j = i+1 <;> simp [P,h,(hw i).1]
  · intro i j hj; simp [P, show j ≠ i+1 by omega]
  · intro i
    exact ⟨(hasSum_ite_eq (i+1) (w i)).summable, by simpa [P] using (hw i).2⟩
  · apply tendsto_congr' (f₁ := fun _ : ℕ ↦ s) _ |>.mp
    · exact tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact (atzero k).symm
  · simpa [hsup] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
