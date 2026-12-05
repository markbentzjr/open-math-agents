import OMAStatements.S_arxiv_2206_01557

open scoped BigOperators
open OMA.S_arxiv_2206_01557

private noncomputable def countWindow {A : Type*} [DecidableEq A]
    (v : ℕ → A) (x : A) (i p : ℕ) : ℕ :=
  ∑ t ∈ Finset.range p, if v (i + t) = x then 1 else 0

private theorem countStep {A : Type*} [DecidableEq A] (v : ℕ → A) (x : A) (i p : ℕ) :
    countWindow v x i p + (if v (i + p) = x then 1 else 0) =
      countWindow v x (i + 1) p + (if v i = x then 1 else 0) := by
  unfold countWindow
  rw [← Finset.sum_range_succ (fun t => if v (i + t) = x then 1 else 0)]
  rw [Finset.sum_range_succ']
  simp [Nat.add_assoc, Nat.add_comm 1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01557.main := by
  classical
  intro A μ w p n hp hperiod hbad hproper
  by_contra! hn
  have huniform (x : A) (j : ℕ) : countWindow μ x j p = countWindow μ x 0 p := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hs := countStep μ x j p
      rw [hperiod] at hs
      omega
  have hw (i : ℕ) (hi : i + p ≤ n) (x : A) :
      countWindow w x i p = countWindow μ x 0 p := by
    obtain ⟨j, hj⟩ := hproper i p hi hn
    rw [← huniform x j]
    unfold countWindow
    apply Finset.sum_congr rfl
    intro t ht
    rw [hj t (Finset.mem_range.mp ht)]
  have hwp (i : ℕ) (hi : i + p < n) : w (i + p) = w i := by
    have hs := countStep w (w i) i p
    rw [hw i (by omega), hw (i + 1) (by omega), if_pos rfl] at hs
    by_contra hne
    rw [if_neg hne] at hs
    omega
  obtain ⟨j, hj⟩ := hproper 0 p (by omega) hn
  apply hbad
  refine ⟨j, ?_⟩
  intro t ht
  simp only [Nat.zero_add] at hj ⊢
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hsmall : t < p
    · exact hj t hsmall
    · have he : t - p + p = t := by omega
      have hw' := hwp (t - p) (by omega)
      have hm := hperiod (j + (t - p))
      rw [Nat.add_assoc, he] at hm
      rw [he] at hw'
      rw [hw', hm]
      exact ih (t - p) (by omega) (by omega)
