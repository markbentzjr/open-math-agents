import OMAStatements.S_oeis_a290169

open OMA.S_oeis_a290169

theorem div800 : divList 800 =
    [1, 2, 4, 5, 8, 10, 16, 20, 25, 32, 40, 50, 80, 100, 160, 200, 400, 800] := by
  have h : Nat.divisors 800 =
      [1, 2, 4, 5, 8, 10, 16, 20, 25, 32, 40, 50, 80, 100, 160, 200, 400, 800].toFinset := by
    simp only [Nat.divisors_ofNat]; decide
  unfold divList; rw [h]; exact (List.toFinset_sort _ (by decide)).2 (by decide)

theorem div4096 : divList 4096 = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] := by
  have h : Nat.divisors 4096 =
      [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096].toFinset := by
    simp only [Nat.divisors_ofNat]; decide
  unfold divList; rw [h]; exact (List.toFinset_sort _ (by decide)).2 (by decide)

theorem card4096 : (Nat.divisors 4096).card = 13 := by
  simp only [Nat.divisors_ofNat]; rfl

theorem card800 : (Nat.divisors 800).card = 18 := by
  simp only [Nat.divisors_ofNat]; rfl

theorem sigma4096 : ArithmeticFunction.sigma 1 4096 = 8191 := by
  simp only [ArithmeticFunction.sigma_one_apply, Nat.divisors_ofNat]; rfl

theorem sigma8191 : ArithmeticFunction.sigma 1 8191 = 8192 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors (by norm_num)]

theorem good800 : Good 13 800 := by
  refine ⟨by rw [card800]; norm_num, ?_, ?_⟩
  · rw [sumFirst, div800]; norm_num
  · rw [sumLast, div800]; norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290169.main) := by
  intro h
  obtain ⟨n, hn2, ⟨⟨hcard, -, -⟩, hleast⟩, heq⟩ :=
    h 4096 (by norm_num) (by rw [sigma4096, sigma8191])
  rw [card4096] at hcard
  interval_cases n
  all_goals first
    | exact absurd (hleast good800) (by norm_num)
    | simp [sumFirst, sumLast, div4096] at heq
