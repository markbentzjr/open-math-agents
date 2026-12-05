import OMAStatements.S_oeis_a306366

-- Problem: A306366: T(K) where K is the Kolakoski sequence A000002.
-- Upstream: formal-conjectures statements/oeis-a306366.lean:0 (declaration OMA.S_oeis_a306366.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The run values K(p(j)) lie in {1, 2}, start with K(p(1)) = K(1) = 1 and alternate, so
K(p(j)) = 1 for odd j and 2 for even j. Hence the blocks of T(K) have lengths 1, 2, 1, 2, ...,
q(2m+1) = 3m+1 and q(2m+2) = 3m+2, so a(3m+1) = K(2m+1) and a(3m+2) = a(3m+3) = K(2m+2),
which is a(n) = K(ceiling(2n/3)). -/

theorem OMA.solution : type_of% @OMA.S_oeis_a306366.main := by
  intro K p q a hval hK1 hp1 hp hconst hdiff hq1 hq ha
  -- p(j) ≥ 1
  have hpge : ∀ j : ℕ, 1 ≤ p (j + 1) := by
    intro j
    induction j with
    | zero => simp [hp1]
    | succ j ih =>
      rw [hp (j + 1) (by omega)]
      omega
  -- run values alternate 1, 2, 1, 2, ...
  have hrv : ∀ m : ℕ, K (p (2 * m + 1)) = 1 ∧ K (p (2 * m + 2)) = 2 := by
    intro m
    induction m with
    | zero =>
      have h1 : K (p 1) = 1 := by rw [hp1, hK1]
      refine ⟨h1, ?_⟩
      have hd := hdiff 1 le_rfl
      have hv := hval (p (1 + 1)) (hpge 1)
      rw [h1] at hd
      show K (p (1 + 1)) = 2
      omega
    | succ m ih =>
      have hd1 := hdiff (2 * m + 2) (by omega)
      have hv1 := hval (p (2 * m + 2 + 1)) (hpge (2 * m + 2))
      rw [ih.2] at hd1
      have h3 : K (p (2 * (m + 1) + 1)) = 1 := by
        rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring]
        omega
      refine ⟨h3, ?_⟩
      have hd2 := hdiff (2 * (m + 1) + 1) (by omega)
      have hv2 := hval (p (2 * (m + 1) + 1 + 1)) (hpge (2 * (m + 1) + 1))
      rw [h3] at hd2
      rw [show 2 * (m + 1) + 2 = 2 * (m + 1) + 1 + 1 by ring]
      omega
  -- block starts of T(K)
  have hqv : ∀ m : ℕ, q (2 * m + 1) = 3 * m + 1 ∧ q (2 * m + 2) = 3 * m + 2 := by
    intro m
    induction m with
    | zero =>
      refine ⟨hq1, ?_⟩
      show q (1 + 1) = 2
      rw [hq 1 le_rfl, hq1, hp1, hK1]
    | succ m ih =>
      have e1 : q (2 * (m + 1) + 1) = 3 * (m + 1) + 1 := by
        rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring, hq (2 * m + 2) (by omega), ih.2,
          (hrv m).2]
        ring
      refine ⟨e1, ?_⟩
      rw [show 2 * (m + 1) + 2 = 2 * (m + 1) + 1 + 1 by ring, hq (2 * (m + 1) + 1) (by omega), e1,
        (hrv (m + 1)).1]
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m, m = (n - 1) / 3 := ⟨_, rfl⟩
  rcases (by omega : n = 3 * m + 1 ∨ n = 3 * m + 2 ∨ n = 3 * m + 3) with h | h
  · -- block 2m+1
    have hb := ha (2 * m + 1) (by omega) n (by rw [(hqv m).1]; omega)
      (by rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, (hqv m).2]; omega)
    rw [hb, show (2 * n + 2) / 3 = 2 * m + 1 by omega]
  · have hb := ha (2 * m + 2) (by omega) n (by rw [(hqv m).2]; omega)
      (by rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, (hqv (m + 1)).1]; omega)
    rw [hb, show (2 * n + 2) / 3 = 2 * m + 2 by omega]
