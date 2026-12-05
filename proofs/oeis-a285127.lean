import OMAStatements.S_oeis_a285127

namespace OMA.Proof285127
open OMA.S_oeis_a285127

def F (w : List ℕ) : List ℕ := w.flatMap sigma
def P : List ℕ := [0,0,0,0,1,0,0,0,0,0,1]

lemma P_start : P <+: iter 4 := by decide +kernel
lemma P_step : P <+: F (F P) := by decide +kernel

lemma iter_plus_two (n : ℕ) : iter (n+2) = F (F (iter n)) := by
  simp [iter, F, Function.iterate_succ_apply']

lemma stable (n : ℕ) : P <+: iter (2*n+4) := by
  induction n with
  | zero => simpa using P_start
  | succ n ih =>
    have h : P <+: F (F (iter (2*n+4))) := P_step.trans ((ih.flatMap sigma).flatMap sigma)
    have he : 2*(n+1)+4 = (2*n+4)+2 := by omega
    rw [he, iter_plus_two]
    exact h

lemma letter_small (i : ℕ) (hi : 1 ≤ i) (hi11 : i ≤ 11) :
    A285125 i = if i = 5 ∨ i = 11 then 1 else 0 := by
  by_cases h : i = 1
  · subst i; decide +kernel
  · have h2 : 2 ≤ i := by omega
    obtain ⟨n, hn⟩ : ∃ n, i = n+2 := ⟨i-2,by omega⟩
    have hp := stable n
    have he : 2*i = 2*n+4 := by omega
    rw [← he] at hp
    obtain ⟨tail, htail⟩ := hp
    unfold A285125
    rw [← htail]
    have hind : i - 1 < P.length := by simp [P]; omega
    rw [List.getD_append _ _ _ _ hind]
    interval_cases i <;> decide +kernel
lemma second_one : a 2 = 11 := by
  let Q : ℕ → Prop := fun i => 1 ≤ i ∧ A285125 i = 1
  have hp : Q 11 := by
    dsimp [Q]
    constructor
    · omega
    · simpa using letter_small 11 (by omega) (by omega)
  have hcount : Nat.count Q 11 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hfilter : (Finset.range 11).filter Q = {5} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Q]
      constructor
      · rintro ⟨hilt, hi, hone⟩
        have hletter := letter_small i hi (by omega)
        rw [hletter] at hone
        split_ifs at hone <;> omega
      · intro hi
        subst i
        have hletter := letter_small 5 (by omega) (by omega)
        norm_num at hletter ⊢
        exact hletter
    rw [hfilter]
    simp
  have h := Nat.nth_count hp
  rw [hcount] at h
  simpa [a, Q] using h

end OMA.Proof285127

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285127.main) := by
  rintro ⟨r, hlow, hhigh, hall⟩
  have h := (hall 2 (by norm_num)).1
  rw [OMA.Proof285127.second_one] at h
  norm_num at hhigh h
  linarith