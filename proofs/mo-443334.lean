import OMAStatements.S_mo_443334

namespace RooLcm

private theorem norm_dvd {x y : Zsqrtd (-5)} (h : x ∣ y) : x.norm ∣ y.norm := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.norm, Zsqrtd.norm_mul x k⟩

private theorem no_twelve (x y : ℤ) : x * x + 5 * (y * y) ≠ 12 := by
  intro h
  have hy1 : y ≤ 1 := by nlinarith [mul_self_nonneg x, mul_self_nonneg (y - 2)]
  have hy2 : -1 ≤ y := by nlinarith [mul_self_nonneg x, mul_self_nonneg (y + 2)]
  have hx1 : x ≤ 3 := by nlinarith [mul_self_nonneg y, mul_self_nonneg (x - 4)]
  have hx2 : -3 ≤ x := by nlinarith [mul_self_nonneg y, mul_self_nonneg (x + 4)]
  interval_cases y <;> interval_cases x <;> omega

end RooLcm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443334.main) := by
  intro h
  have hd : ¬ IsSquare (-5 : ℤ) := by
    rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  obtain ⟨⟨c, hc⟩⟩ := h (-5) hd ⟨2, 0⟩ ⟨1, 1⟩
  have key : ∀ z : Zsqrtd (-5), (⟨2, 0⟩ : Zsqrtd (-5)) ∣ z → (⟨1, 1⟩ : Zsqrtd (-5)) ∣ z → c ∣ z := by
    intro z h1 h2
    have hz : z ∈ Ideal.span ({⟨2, 0⟩} : Set (Zsqrtd (-5))) ⊓ Ideal.span ({⟨1, 1⟩} : Set (Zsqrtd (-5))) :=
      ⟨Ideal.mem_span_singleton.mpr h1, Ideal.mem_span_singleton.mpr h2⟩
    have hz' : z ∈ Submodule.span (Zsqrtd (-5)) {c} := by
      rw [← hc]
      exact hz
    exact Ideal.mem_span_singleton.mp hz'
  have hcm : c ∈ Ideal.span ({⟨2, 0⟩} : Set (Zsqrtd (-5))) ⊓ Ideal.span ({⟨1, 1⟩} : Set (Zsqrtd (-5))) := by
    rw [hc]
    exact Submodule.mem_span_singleton_self c
  have h2c : (⟨2, 0⟩ : Zsqrtd (-5)) ∣ c := Ideal.mem_span_singleton.mp hcm.1
  have h1c : (⟨1, 1⟩ : Zsqrtd (-5)) ∣ c := Ideal.mem_span_singleton.mp hcm.2
  have c6 : c ∣ (⟨6, 0⟩ : Zsqrtd (-5)) := key _ ⟨⟨3, 0⟩, by decide⟩ ⟨⟨1, -1⟩, by decide⟩
  have c22 : c ∣ (⟨2, 2⟩ : Zsqrtd (-5)) := key _ ⟨⟨1, 1⟩, by decide⟩ ⟨⟨2, 0⟩, by decide⟩
  have n4 := RooLcm.norm_dvd h2c
  have n6 := RooLcm.norm_dvd h1c
  have n36 := RooLcm.norm_dvd c6
  have n24 := RooLcm.norm_dvd c22
  have e4 : (⟨2, 0⟩ : Zsqrtd (-5)).norm = 4 := by decide
  have e6 : (⟨1, 1⟩ : Zsqrtd (-5)).norm = 6 := by decide
  have e36 : (⟨6, 0⟩ : Zsqrtd (-5)).norm = 36 := by decide
  have e24 : (⟨2, 2⟩ : Zsqrtd (-5)).norm = 24 := by decide
  rw [e4] at n4
  rw [e6] at n6
  rw [e36] at n36
  rw [e24] at n24
  have hN : c.norm = c.re * c.re + 5 * (c.im * c.im) := by
    simp only [Zsqrtd.norm]
    ring
  have hpos : 0 ≤ c.norm := by
    rw [hN]
    nlinarith [mul_self_nonneg c.re, mul_self_nonneg c.im]
  have d12 : c.norm ∣ 12 := by
    have h3 := dvd_sub n36 n24
    norm_num at h3
    exact h3
  have hle : c.norm ≤ 12 := Int.le_of_dvd (by norm_num) d12
  obtain ⟨s, hs⟩ := n4
  obtain ⟨t, ht⟩ := n6
  have h012 : c.norm = 0 ∨ c.norm = 12 := by omega
  rcases h012 with h0 | h12
  · rw [h0] at d12
    norm_num at d12
  · exact RooLcm.no_twelve c.re c.im (hN.symm.trans h12)
