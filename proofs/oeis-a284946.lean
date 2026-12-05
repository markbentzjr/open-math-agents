import OMAStatements.S_oeis_a284946
import Mathlib

namespace OMA.S_oeis_a284946

theorem pos_n : (fun i => 1 ≤ i ∧ A284944 i = 1) 3 := by
  show 1 ≤ 3 ∧ A284944 3 = 1
  decide +kernel

theorem cnt_n : Nat.count (fun i => 1 ≤ i ∧ A284944 i = 1) 3 = 1 := by decide +kernel

theorem a_n : a 2 = 3 := by
  have h := Nat.nth_count (p := fun i => 1 ≤ i ∧ A284944 i = 1) pos_n
  rw [cnt_n] at h
  simpa [a] using h

end OMA.S_oeis_a284946

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284946.main) := by
  intro h
  have e := (h 2 (by norm_num)).2
  rw [OMA.S_oeis_a284946.a_n] at e
  have q01 : (14142/10000:ℝ) < Real.sqrt 2 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have q02 : Real.sqrt 2 < (14143/10000:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  push_cast at e
  nlinarith
