import OMAStatements.S_oeis_a227284
import Mathlib

open OMA.S_oeis_a227284

theorem cov2 (p d : ℕ) (hd : ¬ 2 ∣ d) : ∃ i < 2, 2 ∣ p + i * d := by
  have h1 := Nat.mod_lt p (show 2 > 0 by norm_num)
  have h2 := Nat.mod_lt d (show 2 > 0 by norm_num)
  interval_cases hp : p % 2 <;> interval_cases hq : d % 2 <;>
    first | omega | exact ⟨0, by norm_num, by omega⟩ | exact ⟨1, by norm_num, by omega⟩

theorem fac2 (p d : ℕ) (hp : ∀ i < 9, (p + i * d).Prime) : 2 ∣ d ∨ ∃ i < 2, p + i * d = 2 := by
  by_cases h : 2 ∣ d
  · exact Or.inl h
  obtain ⟨i, hi, hdv⟩ := cov2 p d h
  rcases (hp i (by omega)).eq_one_or_self_of_dvd 2 hdv with h' | h'
  · omega
  · exact Or.inr ⟨i, hi, h'.symm⟩

theorem cov3 (p d : ℕ) (hd : ¬ 3 ∣ d) : ∃ i < 3, 3 ∣ p + i * d := by
  have h1 := Nat.mod_lt p (show 3 > 0 by norm_num)
  have h2 := Nat.mod_lt d (show 3 > 0 by norm_num)
  interval_cases hp : p % 3 <;> interval_cases hq : d % 3 <;>
    first | omega | exact ⟨0, by norm_num, by omega⟩ | exact ⟨1, by norm_num, by omega⟩ | exact ⟨2, by norm_num, by omega⟩

theorem fac3 (p d : ℕ) (hp : ∀ i < 9, (p + i * d).Prime) : 3 ∣ d ∨ ∃ i < 3, p + i * d = 3 := by
  by_cases h : 3 ∣ d
  · exact Or.inl h
  obtain ⟨i, hi, hdv⟩ := cov3 p d h
  rcases (hp i (by omega)).eq_one_or_self_of_dvd 3 hdv with h' | h'
  · omega
  · exact Or.inr ⟨i, hi, h'.symm⟩

theorem cov5 (p d : ℕ) (hd : ¬ 5 ∣ d) : ∃ i < 5, 5 ∣ p + i * d := by
  have h1 := Nat.mod_lt p (show 5 > 0 by norm_num)
  have h2 := Nat.mod_lt d (show 5 > 0 by norm_num)
  interval_cases hp : p % 5 <;> interval_cases hq : d % 5 <;>
    first | omega | exact ⟨0, by norm_num, by omega⟩ | exact ⟨1, by norm_num, by omega⟩ | exact ⟨2, by norm_num, by omega⟩ | exact ⟨3, by norm_num, by omega⟩ | exact ⟨4, by norm_num, by omega⟩

theorem fac5 (p d : ℕ) (hp : ∀ i < 9, (p + i * d).Prime) : 5 ∣ d ∨ ∃ i < 5, p + i * d = 5 := by
  by_cases h : 5 ∣ d
  · exact Or.inl h
  obtain ⟨i, hi, hdv⟩ := cov5 p d h
  rcases (hp i (by omega)).eq_one_or_self_of_dvd 5 hdv with h' | h'
  · omega
  · exact Or.inr ⟨i, hi, h'.symm⟩

theorem cov7 (p d : ℕ) (hd : ¬ 7 ∣ d) : ∃ i < 7, 7 ∣ p + i * d := by
  have h1 := Nat.mod_lt p (show 7 > 0 by norm_num)
  have h2 := Nat.mod_lt d (show 7 > 0 by norm_num)
  interval_cases hp : p % 7 <;> interval_cases hq : d % 7 <;>
    first | omega | exact ⟨0, by norm_num, by omega⟩ | exact ⟨1, by norm_num, by omega⟩ | exact ⟨2, by norm_num, by omega⟩ | exact ⟨3, by norm_num, by omega⟩ | exact ⟨4, by norm_num, by omega⟩ | exact ⟨5, by norm_num, by omega⟩ | exact ⟨6, by norm_num, by omega⟩

theorem fac7 (p d : ℕ) (hp : ∀ i < 9, (p + i * d).Prime) : 7 ∣ d ∨ ∃ i < 7, p + i * d = 7 := by
  by_cases h : 7 ∣ d
  · exact Or.inl h
  obtain ⟨i, hi, hdv⟩ := cov7 p d h
  rcases (hp i (by omega)).eq_one_or_self_of_dvd 7 hdv with h' | h'
  · omega
  · exact Or.inr ⟨i, hi, h'.symm⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a227284.main := by
  refine ⟨⟨by norm_num, 199, fun i hi => by interval_cases i <;> norm_num⟩, ?_⟩
  rintro d ⟨hd, p, hp⟩
  by_contra hlt
  push Not at hlt
  have f2 := fac2 p d hp
  have f3 := fac3 p d hp
  have f5 := fac5 p d hp
  have f7 := fac7 p d hp
  have hb : ∀ q i : ℕ, i < q → p + i * d = q → p = q ∨ d ≤ q := fun q i hi h => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · left; omega
    · right; nlinarith
  have g2 : 2 ∣ d ∨ p = 2 ∨ d ≤ 2 := by
    rcases f2 with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr (hb 2 i hi h)
  have g3 : 3 ∣ d ∨ p = 3 ∨ d ≤ 3 := by
    rcases f3 with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr (hb 3 i hi h)
  have g5 : 5 ∣ d ∨ p = 5 ∨ d ≤ 5 := by
    rcases f5 with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr (hb 5 i hi h)
  have g7 : 7 ∣ d ∨ p = 7 ∨ d ≤ 7 := by
    rcases f7 with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr (hb 7 i hi h)
  have hp7 : p ≤ 9 := by
    rcases f2 with h2 | ⟨i2, hi2, e2⟩ <;> rcases f3 with h3 | ⟨i3, hi3, e3⟩ <;> rcases f5 with h5 | ⟨i5, hi5, e5⟩ <;> rcases f7 with h7 | ⟨i7, hi7, e7⟩ <;> omega
  rcases Nat.lt_or_ge 9 d with hdk | hdk
  · interval_cases d <;> (try omega) <;>
      (rcases (show p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 by omega) with rfl | rfl | rfl | rfl <;> (try omega) <;>
        first | (have h := hp 0 (by norm_num); norm_num at h; done) | (have h := hp 1 (by norm_num); norm_num at h; done) | (have h := hp 2 (by norm_num); norm_num at h; done) | (have h := hp 3 (by norm_num); norm_num at h; done) | (have h := hp 4 (by norm_num); norm_num at h; done) | (have h := hp 5 (by norm_num); norm_num at h; done) | (have h := hp 6 (by norm_num); norm_num at h; done) | (have h := hp 7 (by norm_num); norm_num at h; done) | (have h := hp 8 (by norm_num); norm_num at h; done))
  · interval_cases p <;> interval_cases d <;> first | omega | (have h := hp 0 (by norm_num); norm_num at h; done) | (have h := hp 1 (by norm_num); norm_num at h; done) | (have h := hp 2 (by norm_num); norm_num at h; done) | (have h := hp 3 (by norm_num); norm_num at h; done) | (have h := hp 4 (by norm_num); norm_num at h; done) | (have h := hp 5 (by norm_num); norm_num at h; done) | (have h := hp 6 (by norm_num); norm_num at h; done) | (have h := hp 7 (by norm_num); norm_num at h; done) | (have h := hp 8 (by norm_num); norm_num at h; done)
