import OMAStatements.S_mse_3398377
import Mathlib

open OMA.S_mse_3398377

private def pieces (k a h : ℕ) : List Rect :=
  [⟨0,0,k,h⟩, ⟨0,h,a,k-h⟩, ⟨a,h,a+1,k-h⟩]

private theorem valid_pieces (k a h : ℕ) (ha : 0 < a) (hh : 0 < h) (hk : h < k)
    (hka : k = 2*a+1) : IsMondrian k (pieces k a h) := by
  unfold IsMondrian pieces
  simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
    List.pairwise_cons, and_true]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro r hr
    rcases hr with rfl | rfl | rfl <;> simp <;> omega
  · constructor
    · intro r hr
      rcases hr with rfl | rfl
      · constructor
        · apply Finset.disjoint_left.mpr
          intro p hp hq
          simp only [Rect.cells, Finset.mem_product, Finset.mem_Ico] at hp hq
          omega
        · simp [Rect.Congruent]; omega
      · constructor
        · apply Finset.disjoint_left.mpr
          intro p hp hq
          simp only [Rect.cells, Finset.mem_product, Finset.mem_Ico] at hp hq
          omega
        · simp [Rect.Congruent]; omega
    · constructor
      · intro r hr
        rcases hr with rfl
        constructor
        · apply Finset.disjoint_left.mpr
          intro p hp hq
          simp only [Rect.cells, Finset.mem_product, Finset.mem_Ico] at hp hq
          omega
        · simp [Rect.Congruent]; omega
      · simp
  · intro p
    simp only [Finset.mem_product, Finset.mem_range, Rect.cells, Finset.mem_Ico]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    omega
private theorem upper (k a h d : ℕ) (ha : 0 < a) (hh : 0 < h) (hk : h < k)
    (hka : k = 2*a+1)
    (harea : ∀ r ∈ pieces k a h, ∀ s ∈ pieces k a h, r.area ≤ s.area + d) :
    mondrianDefect k ≤ d := by
  exact Nat.sInf_le ⟨pieces k a h, valid_pieces k a h ha hh hk hka, harea⟩

theorem OMA.solution : type_of% @OMA.S_mse_3398377.main := by
  intro k hk hk3
  have hc : ∃ n : ℕ, k = 6*n+1 ∨ k = 6*n+3 ∨ k = 6*n+5 := by
    obtain ⟨a,ha⟩ := hk
    refine ⟨k/6, ?_⟩
    have hm := Nat.mod_lt k (by decide : 0 < 6)
    omega
  obtain ⟨n, h | h | h⟩ := hc
  · have hn : 1 ≤ n := by omega
    subst k
    have hs : 6*n+1 - 2*n = 4*n+1 := by omega
    have hu : mondrianDefect (6*n+1) ≤ 5*n+1 := by
      apply upper (6*n+1) (3*n) (2*n) (5*n+1) <;> try omega
      intro r hr s hs'
      simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hr hs'
      rcases hr with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
        simp [Rect.area, hs] <;> nlinarith
    have hr : (mondrianDefect (6*n+1) : ℝ) ≤ (5*n+1 : ℕ) := by exact_mod_cast hu
    push_cast at hr ⊢
    nlinarith
  · subst k
    have hs : 6*n+3 - (2*n+1) = 4*n+2 := by omega
    have hu : mondrianDefect (6*n+3) ≤ 4*n+2 := by
      apply upper (6*n+3) (3*n+1) (2*n+1) (4*n+2) <;> try omega
      intro r hr s hs'
      simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hr hs'
      rcases hr with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
        simp [Rect.area, hs] <;> nlinarith
    have hr : (mondrianDefect (6*n+3) : ℝ) ≤ (4*n+2 : ℕ) := by exact_mod_cast hu
    push_cast at hr ⊢
    nlinarith
  · subst k
    have hs : 6*n+5 - (2*n+2) = 4*n+3 := by omega
    have hu : mondrianDefect (6*n+5) ≤ 5*n+4 := by
      apply upper (6*n+5) (3*n+2) (2*n+2) (5*n+4) <;> try omega
      intro r hr s hs'
      simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hr hs'
      rcases hr with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
        simp [Rect.area, hs] <;> nlinarith
    have hr : (mondrianDefect (6*n+5) : ℝ) ≤ (5*n+4 : ℕ) := by exact_mod_cast hu
    push_cast at hr ⊢
    nlinarith