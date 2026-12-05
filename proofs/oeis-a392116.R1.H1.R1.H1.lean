import OMAReductions.R_oeis_a392116_R1_H1_R1
import Mathlib


/-! Each `k ≤ 18` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a392116_R1_H1_R1.H1 := by
  intro k h0 hN
  interval_cases k
  · refine ⟨139, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨887, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨4297, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨19333, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨31907, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨43331, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨173359, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨542603, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨404851, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨396733, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨1468277, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨1895359, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨5518687, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨7621259, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨13626257, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨33803689, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨27915737, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨17051707, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
