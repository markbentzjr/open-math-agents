import OMAReductions.R_OeisA219023_conjecture_4_R1_H2_R1
import Mathlib


/-! Each `n ≤ 20030` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA219023_conjecture_4_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · exact ⟨20347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
