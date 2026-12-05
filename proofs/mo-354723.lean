import OMAStatements.S_mo_354723

namespace ThrustStep

open MeasureTheory Set intervalIntegral OMA.S_mo_354723

noncomputable def curve (s n m x : ℝ) := if x ≤ s then n⁻¹ else m⁻¹
noncomputable def density (s n m : ℝ) (p : ℕ) (x : ℝ) := 1/(curve s n m x)^p

theorem leftD {s n m x : ℝ} (p : ℕ) (h : x ≤ s) : density s n m p x = n^p := by
  simp [density,curve,h]
theorem rightD {s n m x : ℝ} (p : ℕ) (h : s < x) : density s n m p x = m^p := by
  simp [density,curve,h.not_ge]

theorem left_int {s n m z : ℝ} (p : ℕ) (hz : 0 ≤ z) (hzs : z ≤ s) :
    IntervalIntegrable (density s n m p) volume 0 z ∧
    (∫ x in (0:ℝ)..z, density s n m p x) = z*n^p := by
  have e : EqOn (density s n m p) (fun _ => n^p) (Icc 0 z) := fun _ hx => leftD _ (hx.2.trans hzs)
  constructor
  · apply IntervalIntegrable.congr (f := fun _ => n^p) _ intervalIntegrable_const
    rw [uIoc_of_le hz]
    exact e.symm.mono Ioc_subset_Icc_self
  · rw [integral_congr (by simpa [uIcc_of_le hz] using e),intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem right_int {s n m z : ℝ} (p : ℕ) (hsz : s ≤ z) :
    IntervalIntegrable (density s n m p) volume s z ∧
    (∫ x in s..z, density s n m p x) = (z-s)*m^p := by
  have e : EqOn (density s n m p) (fun _ => m^p) (Ioc s z) := fun _ hx => rightD _ hx.1
  constructor
  · apply IntervalIntegrable.congr (f := fun _ => m^p) _ intervalIntegrable_const
    simpa only [uIoc_of_le hsz] using e.symm
  · rw [integral_congr_uIoo (by simpa only [uIoo_of_le hsz] using e.mono Ioo_subset_Ioc_self),
      intervalIntegral.integral_const,smul_eq_mul]

theorem after_int {s n m z : ℝ} (p : ℕ) (hs : 0 ≤ s) (hz : s ≤ z) :
    (∫ x in (0:ℝ)..z, density s n m p x) = s*n^p + (z-s)*m^p := by
  obtain ⟨hi,he⟩ := left_int (n := n) (m := m) p hs (le_refl s)
  obtain ⟨hi',he'⟩ := right_int (n := n) (m := m) p hz
  rw [← integral_add_adjacent_intervals hi hi',he,he']

theorem value {s n m : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    J (curve s n m) = s*(1-s)/2 * n^3*m^3*(n-m) := by
  let D := n^3*m^3*(n-m)
  let F (z : ℝ) := (∫ x in (0:ℝ)..1, density s n m 3 x) * (∫ x in (0:ℝ)..z, density s n m 4 x) -
    (∫ x in (0:ℝ)..z, density s n m 3 x) * (∫ x in (0:ℝ)..1, density s n m 4 x)
  have l : EqOn F (fun z => ((1-s)*D)*z) (Icc 0 s) := by
    intro z hz
    dsimp only [F,D]
    rw [after_int 3 hs hs',after_int 4 hs hs',(left_int 3 hz.1 hz.2).2,(left_int 4 hz.1 hz.2).2]
    ring
  have r : EqOn F (fun z => (s*D)*(1-z)) (Icc s 1) := by
    intro z hz
    dsimp only [F,D]
    rw [after_int 3 hs hs',after_int 4 hs hs',after_int 3 hs hz.1,after_int 4 hs hz.1]
    ring
  have li : IntervalIntegrable F volume 0 s := by
    refine IntervalIntegrable.congr (f := fun z : ℝ => ((1-s)*D)*z) ?_ ((continuous_const.mul continuous_id).intervalIntegrable ..)
    rw [uIoc_of_le hs]
    exact l.symm.mono Ioc_subset_Icc_self
  have ri : IntervalIntegrable F volume s 1 := by
    refine IntervalIntegrable.congr (f := fun z : ℝ => (s*D)*(1-z)) ?_ ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable ..)
    rw [uIoc_of_le hs']
    exact r.symm.mono Ioc_subset_Icc_self
  change (∫ z in (0:ℝ)..1, F z) = _
  rw [← integral_add_adjacent_intervals li ri,integral_congr (by simpa only [uIcc_of_le hs] using l),
    integral_congr (f := F) (a := s) (b := 1) (by simpa only [uIcc_of_le hs'] using r),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => x) (μ := volume) (a := s) (b := 1) intervalIntegrable_const (continuous_id.intervalIntegrable ..),intervalIntegral.integral_const,integral_id,integral_id]
  dsimp [D]
  ring

end ThrustStep

open ThrustStep MeasureTheory OMA.S_mo_354723

theorem OMA.solution : type_of% @OMA.S_mo_354723.main := by
  intro L hL hbounded
  obtain ⟨C,hC⟩ := hbounded
  let m := min L 1 / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have msmall : m ≤ 1 := by dsimp [m]; linarith [min_le_right L (1:ℝ)]
  have mL : m < L := by dsimp [m]; linarith [min_le_left L (1:ℝ)]
  have m3 : m^3 < L := (show m^3 ≤ m by
    calc m^3 = m*m*m := by ring
         _ ≤ m*1*1 := by gcongr
         _ = _ := by ring).trans_lt mL
  let A := (L-m^3)*m^3
  have hA : 0 < A := mul_pos (sub_pos.mpr m3) (pow_pos hm _)
  obtain ⟨n,hn⟩ := exists_gt (max (2*L+2) (m+4*C/A))
  have hnb := (le_max_left _ _).trans_lt hn
  have hnc := (le_max_right _ _).trans_lt hn
  have hn1 : 1 ≤ n := by linarith
  have np : 0 < n := by linarith
  have n3 : n ≤ n^3 := le_self_pow₀ hn1 (by decide)
  have den : 0 < n^3-m^3 := by linarith
  let s := (L-m^3)/(n^3-m^3)
  have sp : 0 < s := div_pos (sub_pos.mpr m3) den
  have sh : s ≤ 1/2 := (div_le_iff₀ den).mpr (by nlinarith [pow_pos hm 3])
  have s1 : s ≤ 1 := by linarith
  have energy : s*(n^3-m^3) = L-m^3 := div_mul_cancel₀ _ den.ne'
  have adm : Admissible L (curve s n m) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x _
      dsimp [curve]
      split <;> positivity
    · exact (left_int 3 sp.le (le_refl s)).1.trans (right_int 3 s1).1
    · exact (left_int 4 sp.le (le_refl s)).1.trans (right_int 4 s1).1
    · change (∫ x in (0:ℝ)..1, density s n m 3 x) = L
      rw [after_int 3 sp.le s1]
      linarith only [energy]
  have bound : J (curve s n m) ≤ C := hC ⟨curve s n m,adm,rfl⟩
  rw [value sp.le s1] at bound
  have sn : L-m^3 ≤ s*n^3 := by nlinarith [mul_nonneg sp.le (pow_nonneg hm.le 3)]
  have nm : 0 ≤ n-m := by linarith
  have lower : (L-m^3)*(1/2)*m^3*(n-m)/2 ≤ s*(1-s)/2*n^3*m^3*(n-m) := by
    calc
      _ ≤ (s*n^3)*(1-s)*m^3*(n-m)/2 := by gcongr <;> linarith
      _ = _ := by ring
  have lt : 4*C < (n-m)*A := (div_lt_iff₀ hA).mp (by linarith)
  dsimp [A] at lt
  nlinarith only [lower,lt,bound]
