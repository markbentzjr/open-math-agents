import OMAReductions.R_oeis_a117339_R1
import Mathlib

-- Step oeis-a117339.R1.H1: hypothesis H1 of reduction oeis-a117339.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a117339

theorem a117339_getLastD (l : List ℕ) (h : l ≠ []) : l.getLastD 1 = l.getLast h := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast]

theorem a117339_rs (s : ℕ) (hs : 2 ≤ s) :
    (s.Prime ∧ reduceSum s = s) ∨
    (¬ s.Prime ∧ ∃ p, p.Prime ∧ reduceSum s * p = s ∧ ∀ q, q.Prime → q ∣ s → q ≤ p) := by
  by_cases hp : s.Prime
  · left; exact ⟨hp, by simp [reduceSum, hp]⟩
  · right
    refine ⟨hp, ?_⟩
    have hs0 : s ≠ 0 := by omega
    have hne : s.primeFactorsList ≠ [] := by
      intro h
      rcases (Nat.primeFactorsList_eq_nil s).mp h with h | h <;> omega
    have hmem := List.getLast_mem hne
    have hpp := Nat.prime_of_mem_primeFactorsList hmem
    have hdvd := Nat.dvd_of_mem_primeFactorsList hmem
    refine ⟨s.primeFactorsList.getLast hne, hpp, ?_, ?_⟩
    · simp only [reduceSum, hp, if_false, a117339_getLastD _ hne]
      exact Nat.div_mul_cancel hdvd
    · intro q hq hqs
      have hqm : q ∈ s.primeFactorsList := (Nat.mem_primeFactorsList hs0).mpr ⟨hq, hqs⟩
      exact (Nat.primeFactorsList_sorted s).pairwise.rel_getLast hqm

def a117339_P (x y : ℕ) : Prop :=
  (x=y ∧ reduceSum (x+y)=x ∧ ∃ e : ℕ, 0 < e ∧ x=2^e) ∨ (0 < x ∧ x < y ∧ y.Prime)

theorem a117339_step (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    ((x + y).Prime ∧ reduceSum (x + y) = x + y) ∨ a117339_P x y ∨
    (0 < reduceSum (x + y) ∧ reduceSum (x + y) < max x y) := by
  rcases a117339_rs (x + y) (by omega) with h | ⟨hnp, p, hp, hmul, hmax⟩
  · left; exact h
  · right
    have hp2 := hp.two_le
    obtain ⟨z, hzdef⟩ : ∃ z, z = reduceSum (x + y) := ⟨_, rfl⟩
    rw [← hzdef] at hmul ⊢
    have hz : 0 < z := by
      rcases Nat.eq_zero_or_pos z with h | h
      · subst h; omega
      · exact h
    have h2 : 2 * z ≤ z * p := by nlinarith
    by_cases hlt : z < max x y
    · right; exact ⟨hz, hlt⟩
    · left
      have hm : max x y ≤ z := by omega
      have hxz : x ≤ z := le_trans (le_max_left _ _) hm
      have hyz : y ≤ z := le_trans (le_max_right _ _) hm
      have hxe : z = x := by omega
      have hye : x = y := by omega
      have hp2' : p = 2 := by
        have : z * p = z * 2 := by omega
        exact Nat.eq_of_mul_eq_mul_left hz this
      left
      refine ⟨hye, hzdef.symm.trans hxe, ?_⟩
      rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd x with ⟨e, he⟩ | ⟨q, hq, hqd, hodd⟩
      · refine ⟨e, ?_, he⟩
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · exfalso; apply hnp
          have hx1 : x = 1 := by rw [he, h0]; rfl
          have : x + y = 2 := by omega
          rw [this]; exact Nat.prime_two
        · exact h0
      · exfalso
        have hqs : q ∣ x + y := dvd_add hqd (hye ▸ hqd)
        have hle := hmax q hq hqs
        have hq2 : q = 2 := by have := hq.two_le; omega
        rw [hq2] at hodd
        exact absurd hodd (by decide)

theorem a117339_rs_pos (s : ℕ) (hs : 2 ≤ s) : 0 < reduceSum s := by
  rcases a117339_rs s hs with h | ⟨_, p, _, hmul, _⟩
  · rw [h.2]; omega
  · rcases Nat.eq_zero_or_pos (reduceSum s) with h | h
    · rw [h] at hmul; omega
    · exact h

theorem a117339_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : ∀ n, 0 < term a b n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more n h0 h1 =>
    show 0 < reduceSum (term a b n + term a b (n+1))
    exact a117339_rs_pos _ (by omega)

theorem a117339_desc (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∀ M j, term a b j ≤ M → term a b (j+1) ≤ M →
      ∃ i, j ≤ i ∧ i ≤ j + 2 * M ∧ a117339_P (term a b i) (term a b (i+1)) := by
  intro M
  induction M with
  | zero =>
    intro j h _
    have := a117339_pos a b ha hb j
    omega
  | succ M ih =>
    intro j h0 h1
    have p0 := a117339_pos a b ha hb j
    have p1 := a117339_pos a b ha hb (j+1)
    have e2 : term a b (j+2) = reduceSum (term a b j + term a b (j+1)) := rfl
    have e3 : term a b (j+3) = reduceSum (term a b (j+1) + term a b (j+2)) := rfl
    have p2 := a117339_pos a b ha hb (j+2)
    rcases a117339_step _ _ p0 p1 with h | h | h
    · refine ⟨j+1, by omega, by omega, Or.inr ⟨p1, ?_, ?_⟩⟩
      · show _ < term a b (j+2)
        rw [e2, h.2]; omega
      · show (term a b (j+2)).Prime
        rw [e2, h.2]; exact h.1
    · exact ⟨j, le_rfl, by omega, h⟩
    · rw [← e2] at h
      rcases a117339_step _ _ p1 p2 with g | g | g
      · refine ⟨j+2, by omega, by omega, Or.inr ⟨p2, ?_, ?_⟩⟩
        · show _ < term a b (j+3)
          rw [e3, g.2]; omega
        · show (term a b (j+3)).Prime
          rw [e3, g.2]; exact g.1
      · exact ⟨j+1, by omega, by omega, g⟩
      · rw [← e3] at g
        have hm : max (term a b j) (term a b (j+1)) ≤ M + 1 := max_le h0 h1
        have hm2 : max (term a b (j+1)) (term a b (j+2)) ≤ M + 1 := max_le h1 (by omega)
        have g3 : term a b (j+2+1) ≤ M := by
          show term a b (j+3) ≤ M
          omega
        obtain ⟨i, hi1, hi2, hP⟩ := ih (j+2) (by omega) g3
        exact ⟨i, by omega, by omega, hP⟩

theorem OMA.solution : OMA.R_oeis_a117339_R1.H1 := by
  intro a b ha hb
  obtain ⟨i, _, hi, hP⟩ := a117339_desc a b ha hb (max a b) 0 (le_max_left _ _) (le_max_right _ _)
  refine ⟨i, by omega, ?_⟩
  exact hP
