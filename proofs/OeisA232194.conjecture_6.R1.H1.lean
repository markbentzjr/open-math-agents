import OMAReductions.R_OeisA232194_conjecture_6_R1

/-!
For each n from 6 through 1000, the table supplies q. The kernel checks that
q is positive, p = n - q is prime, and n * q² + 1 is prime.
The verified trial-division routine is from @prathameshnium’s proof on main.
-/

/-- `noDiv p f d = true` means: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test, with a fixed divisor budget `9105` (enough for every number checked
here; a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 9105 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 9105 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

private def witnesses : ℕ → List ℕ
  | 0 => [1, 2, 3, 2, 5, 6, 1, 2, 3, 2, 5, 6, 1, 8, 3, 4, 3, 6, 5, 2, 15, 4, 5, 12, 1, 20, 9, 10, 3,
      24, 25, 14, 9, 2, 29, 30, 1, 2, 3, 2, 5, 6, 5, 2, 9, 10, 5, 24, 7, 14]
  | 1 => [15, 10, 5, 30, 1, 50, 9, 4, 3, 6, 19, 8, 21, 2, 3, 24, 1, 2, 15, 4, 5, 36, 5, 20, 9, 10, 3,
      12, 13, 6, 39, 8, 9, 18, 11, 30, 3, 4, 5, 12, 29, 14, 15, 2, 11, 30, 1, 6, 3, 2]
  | 2 => [45, 6, 1, 8, 3, 4, 3, 12, 5, 2, 9, 4, 39, 12, 7, 24, 9, 10, 15, 66, 29, 18, 45, 50, 3, 84,
      5, 6, 27, 4, 29, 6, 1, 2, 27, 34, 3, 12, 7, 8, 9, 16, 11, 78, 1, 80, 21, 2, 5, 6]
  | 3 => [25, 6, 9, 8, 33, 24, 5, 6, 15, 2, 35, 30, 5, 2, 3, 34, 9, 6, 7, 2, 69, 4, 5, 108, 1, 30, 45,
      2, 3, 6, 5, 6, 39, 8, 9, 24, 1, 2, 3, 4, 15, 30, 1, 2, 3, 4, 5, 6, 5, 8]
  | 4 => [15, 8, 11, 12, 11, 14, 15, 2, 35, 18, 19, 18, 27, 22, 21, 24, 11, 24, 45, 14, 45, 30, 1, 18,
      39, 4, 3, 6, 5, 2, 69, 4, 15, 48, 1, 14, 3, 4, 5, 6, 5, 6, 9, 8, 17, 24, 11, 2, 3, 28]
  | 5 => [15, 18, 19, 48, 3, 4, 5, 30, 13, 2, 75, 4, 5, 12, 1, 14, 21, 2, 3, 6, 65, 6, 21, 2, 3, 90,
      1, 14, 3, 4, 5, 6, 11, 12, 33, 10, 15, 12, 17, 2, 15, 20, 5, 60, 19, 20, 21, 32, 23,
      48]
  | 6 => [25, 66, 69, 2, 3, 84, 1, 20, 33, 8, 5, 24, 5, 2, 39, 94, 9, 30, 7, 48, 9, 76, 17, 90, 19,
      14, 69, 20, 17, 18, 29, 24, 21, 62, 3, 84, 25, 12, 27, 34, 9, 66, 1, 32, 69, 20, 3,
      84, 47, 6]
  | 7 => [9, 26, 5, 78, 49, 30, 3, 26, 15, 12, 35, 14, 21, 10, 3, 114, 13, 24, 63, 8, 69, 18, 61, 12,
      27, 44, 33, 186, 5, 12, 39, 14, 29, 42, 43, 24, 3, 10, 5, 6, 79, 8, 159, 2, 17, 144,
      13, 2, 3, 4]
  | 8 => [5, 6, 7, 8, 9, 14, 3, 12, 35, 26, 15, 16, 125, 18, 1, 54, 21, 2, 5, 36, 5, 6, 69, 8, 33,
      174, 1, 2, 3, 2, 15, 6, 17, 8, 39, 10, 9, 12, 13, 12, 45, 14, 15, 18, 7, 30, 63, 14,
      5, 6]
  | 9 => [119, 26, 57, 38, 11, 234, 1, 14, 3, 2, 9, 24, 5, 2, 3, 4, 5, 6, 7, 54, 9, 10, 11, 48, 37,
      50, 3, 20, 5, 18, 19, 24, 27, 58, 23, 90, 5, 2, 3, 28, 5, 78, 11, 20, 33, 10, 3, 186,
      5, 6]
  | 10 => [39, 16, 9, 42, 19, 24, 93, 4, 47, 6, 25, 14, 9, 32, 11, 54, 1, 20, 33, 16, 5, 6, 7, 8, 27,
      10, 9, 12, 13, 12, 225, 14, 107, 18, 17, 20, 21, 20, 77, 24, 239, 56, 27, 58, 3, 60,
      109, 12, 63, 8]
  | 11 => [15, 54, 17, 2, 39, 20, 5, 6, 17, 8, 75, 10, 11, 12, 1, 24, 63, 2, 3, 18, 5, 6, 9, 8, 11, 90,
      5, 14, 117, 8, 119, 96, 17, 2, 21, 14, 15, 24, 23, 2, 39, 20, 5, 12, 1, 14, 3, 4, 3,
      12]
  | 12 => [29, 14, 39, 2, 9, 54, 19, 26, 105, 38, 29, 18, 1, 2, 3, 20, 5, 30, 5, 6, 9, 8, 11, 30, 11,
      14, 33, 62, 33, 126, 5, 36, 69, 8, 21, 324, 1, 12, 75, 4, 29, 6, 17, 18, 3, 10, 5, 6,
      13, 2]
  | 13 => [69, 4, 5, 180, 1, 84, 9, 10, 23, 18, 5, 8, 15, 22, 11, 30, 25, 14, 15, 16, 35, 24, 19, 32,
      3, 74, 9, 30, 85, 2, 69, 4, 29, 42, 7, 60, 9, 16, 3, 42, 5, 20, 15, 38, 9, 84, 19, 26,
      3, 14]
  | 14 => [45, 6, 7, 8, 51, 64, 21, 12, 5, 6, 69, 44, 57, 60, 11, 60, 21, 14, 15, 84, 35, 44, 27, 2, 3,
      90, 5, 14, 117, 8, 9, 18, 5, 12, 87, 40, 3, 24, 53, 6, 45, 4, 5, 48, 17, 24, 9, 52,
      27, 54]
  | 15 => [65, 6, 15, 2, 3, 330, 5, 12, 45, 4, 9, 66, 7, 60, 117, 10, 3, 30, 13, 6, 219, 4, 51, 120,
      19, 20, 21, 10, 15, 12, 25, 44, 15, 28, 17, 174, 5, 6, 75, 34, 39, 138, 37, 12, 147,
      44, 5, 6, 7, 8]
  | 16 => [9, 10, 47, 90, 1, 54, 3, 2, 27, 54, 65, 8, 75, 10, 23, 180, 1, 14, 3, 2, 39, 30, 1, 72, 9,
      4, 3, 6, 7, 8, 75, 8, 11, 12, 11, 14, 33, 14, 5, 24, 19, 24, 21, 20, 29, 54, 25, 24,
      255, 26]
  | 17 => [35, 30, 1, 20, 3, 40, 3, 6, 5, 2, 45, 4, 5, 42, 13, 44, 15, 34, 45, 12, 65, 18, 15, 2, 21,
      54, 1, 2, 75, 2, 75, 66, 11, 2, 3, 10, 9, 120, 83, 74, 9, 40, 35, 12, 19, 14, 39, 16,
      47, 18]
  | 18 => [155, 20, 21, 2, 3, 234, 25, 6, 33, 34, 5, 6, 7, 62, 9, 40, 39, 42, 13, 6, 69, 16, 9, 18, 49,
      20, 3, 4, 75, 24, 49, 30, 9, 10, 3, 84, 13, 14, 33, 4, 39, 18, 41, 2, 129, 4, 5, 66,
      7, 2]
  | 19 => [69, 4, 21, 78, 7, 50, 15, 104, 35, 138, 79, 26, 21, 2, 3, 24, 35, 92, 33, 4, 89, 24, 49, 2,
      3, 10, 5, 54, 13, 48, 9, 34, 11, 42, 13, 114, 21, 16, 27, 12, 55, 14, 69, 32, 3]
  | _ => []

private def valid (n w : ℕ) : Prop := 0 < w ∧ w ≤ n ∧ isPrimeB (n-w) = true ∧ isPrimeB (n*w^2+1) = true

private instance (n w : ℕ) : Decidable (valid n w) := by
  unfold valid
  infer_instance

private def checkedBlock (i : ℕ) :=
    (witnesses i).length = min 50 (995 - 50*i) ∧
    ((witnesses i).zipIdx (6 + 50*i)).all (fun (w,n) => decide (valid n w)) = true

private instance (i : ℕ) : Decidable (checkedBlock i) := by
  unfold checkedBlock
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check0 : checkedBlock 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1 : checkedBlock 1 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check2 : checkedBlock 2 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check3 : checkedBlock 3 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check4 : checkedBlock 4 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5 : checkedBlock 5 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check6 : checkedBlock 6 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check7 : checkedBlock 7 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check8 : checkedBlock 8 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check9 : checkedBlock 9 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check10 : checkedBlock 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check11 : checkedBlock 11 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check12 : checkedBlock 12 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check13 : checkedBlock 13 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check14 : checkedBlock 14 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check15 : checkedBlock 15 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check16 : checkedBlock 16 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check17 : checkedBlock 17 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check18 : checkedBlock 18 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check19 : checkedBlock 19 := by decide +kernel

private theorem table (i : Fin 20) : checkedBlock i := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19

theorem OMA.solution : OMA.R_OeisA232194_conjecture_6_R1.H1 := by
  intro n lower upper
  let i : Fin 20 := ⟨(n-6)/50, by omega⟩
  let start := 6 + 50*i.val
  obtain ⟨length, checked⟩ := table i
  have lo : start ≤ n := by dsimp [start, i]; omega
  have index : n - start < (witnesses i).length := by
    rw [length]
    dsimp [start, i]
    omega
  let w := (witnesses i)[n-start]
  have mem : (w,n) ∈ (witnesses i).zipIdx start :=
    List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo, by simp [w, index]⟩
  have check : valid n w := of_decide_eq_true (List.all_eq_true.mp checked _ mem)
  obtain ⟨hp, hbound, hprime, hresult⟩ := check
  exact ⟨n-w, w, hp, Nat.sub_add_cancel hbound, isPrimeB_sound _ hprime, isPrimeB_sound _ hresult⟩
