import OMAStatements.S_oeis_a387351
import Mathlib.Tactic

open OMA.S_oeis_a387351

namespace NegativeGaps

private theorem phiBounds : 1618/1000 < phi ∧ phi < 1619/1000 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  unfold phi
  constructor <;> nlinarith

private theorem phiSq : phi^2 = phi+1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

/-- The possible second-column differences are distinguished by the phase of nφ. -/
private theorem test (n m : ℤ) (x : ℝ) (hx : x = (n:ℝ)*phi-m)
    (h0 : 0 ≤ x) (h1 : x < 1) : hit n ↔ phi/2 ≤ x := by
  obtain ⟨pl,pu⟩ := phiBounds
  have pos : 0 < 2-phi := by linarith
  have fm : ⌊(n:ℝ)*phi⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have key : ((m:ℝ)+n)*phi = 2*m+n + x*(2-phi) := by
    rw [hx]
    nlinarith only [congrArg (fun z : ℝ => (n:ℝ)*z) phiSq]
  have cut : (phi-1)/2*(2-phi) = phi-3/2 := by nlinarith only [phiSq]
  have prod0 := mul_nonneg h0 pos.le
  have prod1 := mul_lt_mul_of_pos_right h1 pos
  unfold hit difference
  dsimp only
  rw [fm]
  by_cases ha : x < phi/2
  · have fa : ⌊(n:ℝ)*(phi+1)-phi/2⌋ = m+n-1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [fa]
    by_cases hb : x < (phi-1)/2
    · have he := mul_lt_mul_of_pos_right hb pos
      rw [cut] at he
      have f : ⌊((m+n-1 : ℤ):ℝ)*phi+1/2⌋ = 2*m+n-2 := by
        apply Int.floor_eq_iff.mpr
        push_cast
        rw [sub_mul, key]
        constructor <;> linarith
      rw [f]
      constructor <;> intro h <;> first | omega | exfalso; linarith
    · have he := mul_le_mul_of_nonneg_right (le_of_not_gt hb) pos.le
      rw [cut] at he
      have f : ⌊((m+n-1 : ℤ):ℝ)*phi+1/2⌋ = 2*m+n-1 := by
        apply Int.floor_eq_iff.mpr
        push_cast
        rw [sub_mul, key]
        constructor <;> linarith
      rw [f]
      constructor <;> intro h <;> first | omega | exfalso; linarith
  · have fa : ⌊(n:ℝ)*(phi+1)-phi/2⌋ = m+n := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    have f : ⌊((m+n : ℤ):ℝ)*phi+1/2⌋ = 2*m+n := by
      apply Int.floor_eq_iff.mpr
      push_cast
      rw [key]
      constructor <;> linarith
    rw [fa, f]
    exact ⟨fun _ => le_of_not_gt ha, fun _ => by omega⟩

private theorem gapValues (n d : ℤ) (h : firstGap n d) : d=3 ∨ d=5 ∨ d=8 := by
  obtain ⟨start, hd, finish, first⟩ := h
  let m := ⌊(n:ℝ)*phi⌋
  let x := (n:ℝ)*phi-m
  have h0 : 0 ≤ x := sub_nonneg.mpr (Int.floor_le _)
  have h1 : x < 1 := Int.fract_lt_one _
  have large := (test n m x rfl h0 h1).mp start
  obtain ⟨pl,pu⟩ := phiBounds
  have step (i j : ℤ) (hlo : 0 ≤ x+i*phi-j) (hhi : x+i*phi-j < 1) :
      hit (n+i) ↔ phi/2 ≤ x+i*phi-j := by
    apply test (n+i) (m+j) _ _ hlo hhi
    push_cast
    dsimp [x]
    ring
  have skip1 : ¬hit (n+1) := by
    rw [step 1 2 (by norm_num; linarith) (by norm_num; linarith)]
    norm_num; linarith
  have skip2 : ¬hit (n+2) := by
    rw [step 2 4 (by norm_num; linarith) (by norm_num; linarith)]
    norm_num; linarith
  have skip4 : ¬hit (n+4) := by
    rw [step 4 7 (by norm_num; linarith) (by norm_num; linarith)]
    norm_num; linarith
  have skip6 : ¬hit (n+6) := by
    rw [step 6 10 (by norm_num; linarith) (by norm_num; linarith)]
    norm_num; linarith
  have skip7 : ¬hit (n+7) := by
    rw [step 7 12 (by norm_num; linarith) (by norm_num; linarith)]
    norm_num; linarith
  have soon : hit (n+3) ∨ hit (n+5) ∨ hit (n+8) := by
    by_cases c : phi/2 ≤ x+3*phi-5
    · left; exact (step 3 5 (by norm_num; linarith) (by norm_num; linarith)).2 (by simpa using c)
    · by_cases b : x+5*phi < 9
      · right; left; apply (step 5 8 (by norm_num; linarith) (by norm_num; linarith)).2
        norm_num; linarith
      · right; right; apply (step 8 13 (by norm_num; linarith) (by norm_num; linarith)).2
        norm_num; linarith
  have bound : d ≤ 8 := by
    by_contra! hl
    rcases soon with hh|hh|hh
    · exact first 3 (by decide) (by omega) hh
    · exact first 5 (by decide) (by omega) hh
    · exact first 8 (by decide) hl hh
  have : d ≠ 1 := by rintro rfl; contradiction
  have : d ≠ 2 := by rintro rfl; contradiction
  have : d ≠ 4 := by rintro rfl; contradiction
  have : d ≠ 6 := by rintro rfl; contradiction
  have : d ≠ 7 := by rintro rfl; contradiction
  omega

private theorem examples : firstGap 3 5 ∧ firstGap 8 8 ∧ firstGap 21 3 := by
  obtain ⟨pl,pu⟩ := phiBounds
  have h (n m : ℤ) (h0 : 0 ≤ n*phi-m) (h1 : n*phi-m < 1) :=
    test n m _ rfl h0 h1
  have h3 := h 3 4 (by norm_num; linarith) (by norm_num; linarith)
  have h4 := h 4 6 (by norm_num; linarith) (by norm_num; linarith)
  have h5 := h 5 8 (by norm_num; linarith) (by norm_num; linarith)
  have h6 := h 6 9 (by norm_num; linarith) (by norm_num; linarith)
  have h7 := h 7 11 (by norm_num; linarith) (by norm_num; linarith)
  have h8 := h 8 12 (by norm_num; linarith) (by norm_num; linarith)
  have h9 := h 9 14 (by norm_num; linarith) (by norm_num; linarith)
  have h10 := h 10 16 (by norm_num; linarith) (by norm_num; linarith)
  have h11 := h 11 17 (by norm_num; linarith) (by norm_num; linarith)
  have h12 := h 12 19 (by norm_num; linarith) (by norm_num; linarith)
  have h13 := h 13 21 (by norm_num; linarith) (by norm_num; linarith)
  have h14 := h 14 22 (by norm_num; linarith) (by norm_num; linarith)
  have h15 := h 15 24 (by norm_num; linarith) (by norm_num; linarith)
  have h16 := h 16 25 (by norm_num; linarith) (by norm_num; linarith)
  have h21 := h 21 33 (by norm_num; linarith) (by norm_num; linarith)
  have h22 := h 22 35 (by norm_num; linarith) (by norm_num; linarith)
  have h23 := h 23 37 (by norm_num; linarith) (by norm_num; linarith)
  have h24 := h 24 38 (by norm_num; linarith) (by norm_num; linarith)
  unfold firstGap
  refine ⟨⟨?_,by decide,?_,?_⟩,⟨?_,by decide,?_,?_⟩,⟨?_,by decide,?_,?_⟩⟩
  all_goals first | (intro e he hf; interval_cases e)
                  | skip
  all_goals (norm_num [h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h21,h22,h23,h24]; linarith)
end NegativeGaps

theorem OMA.solution : type_of% @OMA.S_oeis_a387351.main := by
  obtain ⟨h5,h8,h3⟩ := NegativeGaps.examples
  have eq : gaps = ({3,5,8} : Set ℤ) := by
    ext d
    constructor
    · rintro ⟨n, _, hd⟩
      simpa using NegativeGaps.gapValues n d hd
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl|rfl|rfl)
      exacts [⟨21,by decide,h3⟩,⟨3,by decide,h5⟩,⟨8,by decide,h8⟩]
  rw [eq]
  simp
