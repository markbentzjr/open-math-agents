import OMAStatements.S_oeis_a227285
import Mathlib

open OMA.S_oeis_a227285

theorem cov2 (p d : ℕ) (hd : ¬ 2 ∣ d) : ∃ i < 2, 2 ∣ p + i * d := by
  have h1 := Nat.mod_lt p (show 2 > 0 by norm_num)
  have h2 := Nat.mod_lt d (show 2 > 0 by norm_num)
  interval_cases hp : p % 2 <;> interval_cases hq : d % 2 <;>
    first | omega | exact ⟨0, by norm_num, by omega⟩ | exact ⟨1, by norm_num, by omega⟩

theorem fac2 (p d : ℕ) (hp : ∀ i < 11, (p + i * d).Prime) : 2 ∣ d ∨ ∃ i < 2, p + i * d = 2 := by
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

theorem fac3 (p d : ℕ) (hp : ∀ i < 11, (p + i * d).Prime) : 3 ∣ d ∨ ∃ i < 3, p + i * d = 3 := by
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

theorem fac5 (p d : ℕ) (hp : ∀ i < 11, (p + i * d).Prime) : 5 ∣ d ∨ ∃ i < 5, p + i * d = 5 := by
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

theorem fac7 (p d : ℕ) (hp : ∀ i < 11, (p + i * d).Prime) : 7 ∣ d ∨ ∃ i < 7, p + i * d = 7 := by
  by_cases h : 7 ∣ d
  · exact Or.inl h
  obtain ⟨i, hi, hdv⟩ := cov7 p d h
  rcases (hp i (by omega)).eq_one_or_self_of_dvd 7 hdv with h' | h'
  · omega
  · exact Or.inr ⟨i, hi, h'.symm⟩

theorem cov11 (p d : ℕ) (hd : ¬ 11 ∣ d) : ∃ i < 11, 11 ∣ p + i * d := by
  have h1 := Nat.mod_lt p (show 11 > 0 by norm_num)
  have h2 := Nat.mod_lt d (show 11 > 0 by norm_num)
  interval_cases hp : p % 11 <;> interval_cases hq : d % 11 <;>
    first | omega | exact ⟨0, by norm_num, by omega⟩ | exact ⟨1, by norm_num, by omega⟩ | exact ⟨2, by norm_num, by omega⟩ | exact ⟨3, by norm_num, by omega⟩ | exact ⟨4, by norm_num, by omega⟩ | exact ⟨5, by norm_num, by omega⟩ | exact ⟨6, by norm_num, by omega⟩ | exact ⟨7, by norm_num, by omega⟩ | exact ⟨8, by norm_num, by omega⟩ | exact ⟨9, by norm_num, by omega⟩ | exact ⟨10, by norm_num, by omega⟩

theorem fac11 (p d : ℕ) (hp : ∀ i < 11, (p + i * d).Prime) : 11 ∣ d ∨ ∃ i < 11, p + i * d = 11 := by
  by_cases h : 11 ∣ d
  · exact Or.inl h
  obtain ⟨i, hi, hdv⟩ := cov11 p d h
  rcases (hp i (by omega)).eq_one_or_self_of_dvd 11 hdv with h' | h'
  · omega
  · exact Or.inr ⟨i, hi, h'.symm⟩

set_option maxHeartbeats 4000000 in
theorem wit : ∀ i < 11, (60858179 + i * 2310).Prime := by
  intro i hi
  interval_cases i <;> norm_num

set_option maxHeartbeats 4000000 in
theorem small (p d : ℕ) (hp : ∀ i < 11, (p + i * d).Prime) (hd : 0 < d) (hdk : d ≤ 11) (hpk : p ≤ 11) : False := by
  interval_cases p <;> interval_cases d <;> first | omega | (have h := hp 0 (by norm_num); norm_num at h; done) | (have h := hp 1 (by norm_num); norm_num at h; done) | (have h := hp 2 (by norm_num); norm_num at h; done) | (have h := hp 3 (by norm_num); norm_num at h; done) | (have h := hp 4 (by norm_num); norm_num at h; done) | (have h := hp 5 (by norm_num); norm_num at h; done) | (have h := hp 6 (by norm_num); norm_num at h; done) | (have h := hp 7 (by norm_num); norm_num at h; done) | (have h := hp 8 (by norm_num); norm_num at h; done) | (have h := hp 9 (by norm_num); norm_num at h; done) | (have h := hp 10 (by norm_num); norm_num at h; done)

set_option maxHeartbeats 4000000 in
theorem big (p d : ℕ) (hp : ∀ i < 11, (p + i * d).Prime) (hd : 0 < d) (hlt : d < 2310) (hdk : 11 < d) (e2 : 2 ∣ d ∨ p = 2) (e3 : 3 ∣ d ∨ p = 3) (e5 : 5 ∣ d ∨ p = 5) (e7 : 7 ∣ d ∨ p = 7) (e11 : 11 ∣ d ∨ p = 11) : False := by
  by_cases hp2 : p = 2
  · subst hp2
    have h3 : 3 ∣ d := e3.resolve_right (by norm_num)
    have h5 : 5 ∣ d := e5.resolve_right (by norm_num)
    have h7 : 7 ∣ d := e7.resolve_right (by norm_num)
    have h11 : 11 ∣ d := e11.resolve_right (by norm_num)
    obtain ⟨c, rfl⟩ : 3 * 5 * 7 * 11 ∣ d := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (3 * 5 * 7) 11) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (3 * 5) 7) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (3) 5) h3 h5) h7) h11)
    have hc : c < 2 := by omega
    interval_cases c <;> first | omega | (have h := hp 0 (by norm_num); norm_num at h; done) | (have h := hp 1 (by norm_num); norm_num at h; done) | (have h := hp 2 (by norm_num); norm_num at h; done) | (have h := hp 3 (by norm_num); norm_num at h; done) | (have h := hp 4 (by norm_num); norm_num at h; done) | (have h := hp 5 (by norm_num); norm_num at h; done) | (have h := hp 6 (by norm_num); norm_num at h; done) | (have h := hp 7 (by norm_num); norm_num at h; done) | (have h := hp 8 (by norm_num); norm_num at h; done) | (have h := hp 9 (by norm_num); norm_num at h; done) | (have h := hp 10 (by norm_num); norm_num at h; done)
  by_cases hp3 : p = 3
  · subst hp3
    have h2 : 2 ∣ d := e2.resolve_right (by norm_num)
    have h5 : 5 ∣ d := e5.resolve_right (by norm_num)
    have h7 : 7 ∣ d := e7.resolve_right (by norm_num)
    have h11 : 11 ∣ d := e11.resolve_right (by norm_num)
    obtain ⟨c, rfl⟩ : 2 * 5 * 7 * 11 ∣ d := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 5 * 7) 11) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 5) 7) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2) 5) h2 h5) h7) h11)
    have hc : c < 3 := by omega
    interval_cases c <;> first | omega | (have h := hp 0 (by norm_num); norm_num at h; done) | (have h := hp 1 (by norm_num); norm_num at h; done) | (have h := hp 2 (by norm_num); norm_num at h; done) | (have h := hp 3 (by norm_num); norm_num at h; done) | (have h := hp 4 (by norm_num); norm_num at h; done) | (have h := hp 5 (by norm_num); norm_num at h; done) | (have h := hp 6 (by norm_num); norm_num at h; done) | (have h := hp 7 (by norm_num); norm_num at h; done) | (have h := hp 8 (by norm_num); norm_num at h; done) | (have h := hp 9 (by norm_num); norm_num at h; done) | (have h := hp 10 (by norm_num); norm_num at h; done)
  by_cases hp5 : p = 5
  · subst hp5
    have h2 : 2 ∣ d := e2.resolve_right (by norm_num)
    have h3 : 3 ∣ d := e3.resolve_right (by norm_num)
    have h7 : 7 ∣ d := e7.resolve_right (by norm_num)
    have h11 : 11 ∣ d := e11.resolve_right (by norm_num)
    obtain ⟨c, rfl⟩ : 2 * 3 * 7 * 11 ∣ d := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 3 * 7) 11) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 3) 7) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2) 3) h2 h3) h7) h11)
    have hc : c < 5 := by omega
    interval_cases c <;> first | omega | (have h := hp 0 (by norm_num); norm_num at h; done) | (have h := hp 1 (by norm_num); norm_num at h; done) | (have h := hp 2 (by norm_num); norm_num at h; done) | (have h := hp 3 (by norm_num); norm_num at h; done) | (have h := hp 4 (by norm_num); norm_num at h; done) | (have h := hp 5 (by norm_num); norm_num at h; done) | (have h := hp 6 (by norm_num); norm_num at h; done) | (have h := hp 7 (by norm_num); norm_num at h; done) | (have h := hp 8 (by norm_num); norm_num at h; done) | (have h := hp 9 (by norm_num); norm_num at h; done) | (have h := hp 10 (by norm_num); norm_num at h; done)
  by_cases hp7 : p = 7
  · subst hp7
    have h2 : 2 ∣ d := e2.resolve_right (by norm_num)
    have h3 : 3 ∣ d := e3.resolve_right (by norm_num)
    have h5 : 5 ∣ d := e5.resolve_right (by norm_num)
    have h11 : 11 ∣ d := e11.resolve_right (by norm_num)
    obtain ⟨c, rfl⟩ : 2 * 3 * 5 * 11 ∣ d := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 3 * 5) 11) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 3) 5) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2) 3) h2 h3) h5) h11)
    have hc : c < 7 := by omega
    interval_cases c <;> first | omega | (have h := hp 0 (by norm_num); norm_num at h; done) | (have h := hp 1 (by norm_num); norm_num at h; done) | (have h := hp 2 (by norm_num); norm_num at h; done) | (have h := hp 3 (by norm_num); norm_num at h; done) | (have h := hp 4 (by norm_num); norm_num at h; done) | (have h := hp 5 (by norm_num); norm_num at h; done) | (have h := hp 6 (by norm_num); norm_num at h; done) | (have h := hp 7 (by norm_num); norm_num at h; done) | (have h := hp 8 (by norm_num); norm_num at h; done) | (have h := hp 9 (by norm_num); norm_num at h; done) | (have h := hp 10 (by norm_num); norm_num at h; done)
  by_cases hp11 : p = 11
  · subst hp11
    have h2 : 2 ∣ d := e2.resolve_right (by norm_num)
    have h3 : 3 ∣ d := e3.resolve_right (by norm_num)
    have h5 : 5 ∣ d := e5.resolve_right (by norm_num)
    have h7 : 7 ∣ d := e7.resolve_right (by norm_num)
    obtain ⟨c, rfl⟩ : 2 * 3 * 5 * 7 ∣ d := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 3 * 5) 7) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 3) 5) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2) 3) h2 h3) h5) h7)
    have hc : c < 11 := by omega
    interval_cases c <;> first | omega | (have h := hp 0 (by norm_num); norm_num at h; done) | (have h := hp 1 (by norm_num); norm_num at h; done) | (have h := hp 2 (by norm_num); norm_num at h; done) | (have h := hp 3 (by norm_num); norm_num at h; done) | (have h := hp 4 (by norm_num); norm_num at h; done) | (have h := hp 5 (by norm_num); norm_num at h; done) | (have h := hp 6 (by norm_num); norm_num at h; done) | (have h := hp 7 (by norm_num); norm_num at h; done) | (have h := hp 8 (by norm_num); norm_num at h; done) | (have h := hp 9 (by norm_num); norm_num at h; done) | (have h := hp 10 (by norm_num); norm_num at h; done)
  have h2 : 2 ∣ d := e2.resolve_right hp2
  have h3 : 3 ∣ d := e3.resolve_right hp3
  have h5 : 5 ∣ d := e5.resolve_right hp5
  have h7 : 7 ∣ d := e7.resolve_right hp7
  have h11 : 11 ∣ d := e11.resolve_right hp11
  have := Nat.le_of_dvd hd (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 3 * 5 * 7) 11) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 3 * 5) 7) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2 * 3) 5) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (2) 3) h2 h3) h5) h7) h11)
  omega

theorem fe (q p d : ℕ) (hq : q ≤ 11) (hdk : 11 < d) (f : q ∣ d ∨ ∃ i < q, p + i * d = q) : q ∣ d ∨ p = q := by
  rcases f with h | ⟨i, hi, h⟩
  · exact Or.inl h
  · right
    rcases i with _ | i
    · simpa using h
    · nlinarith

theorem fs (q p d : ℕ) (f : q ∣ d ∨ ∃ i < q, p + i * d = q) : q ∣ d ∨ p ≤ q := by
  rcases f with h | ⟨i, hi, h⟩
  · exact Or.inl h
  · right; omega

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227285.main := by
  refine ⟨⟨by norm_num, 60858179, wit⟩, ?_⟩
  rintro d ⟨hd, p, hp⟩
  by_contra hlt
  push Not at hlt
  have f2 := fac2 p d hp
  have f3 := fac3 p d hp
  have f5 := fac5 p d hp
  have f7 := fac7 p d hp
  have f11 := fac11 p d hp
  rcases Nat.lt_or_ge 11 d with hdk | hdk
  · exact big p d hp hd hlt hdk (fe 2 p d (by norm_num) hdk f2) (fe 3 p d (by norm_num) hdk f3) (fe 5 p d (by norm_num) hdk f5) (fe 7 p d (by norm_num) hdk f7) (fe 11 p d (by norm_num) hdk f11)
  · have hp7 : p ≤ 11 := by
      have a1 := fs 7 p d f7
      have a2 := fs 11 p d f11
      omega
    exact small p d hp hd hdk hp7
