import OMAStatements.S_oeis_a147801

open OMA.S_oeis_a147801

theorem OMA.solution : type_of% @OMA.S_oeis_a147801.main := by
  intro n hn
  have hpow : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  norm_num at hpow
  have h1 : 1 ∈ splits n := ⟨by decide, by omega, by decide⟩
  have himage := (Set.nonempty_of_mem h1).image (kernelValue n)
  obtain ⟨m, hm, heq⟩ := Nat.sInf_mem himage
  let mins := {j ∈ splits n | ∀ i ∈ splits n, kernelValue n j ≤ kernelValue n i}
  have hmmin : m ∈ mins := by
    refine ⟨hm, fun i hi => ?_⟩
    rw [heq]
    exact Nat.sInf_le (Set.mem_image_of_mem _ hi)
  have hchosen : a147802 n ∈ mins := Nat.sInf_mem (Set.nonempty_of_mem hmmin)
  apply le_antisymm
  · exact (hchosen.2 m hm).trans heq.le
  · exact Nat.sInf_le (Set.mem_image_of_mem _ hchosen.1)
