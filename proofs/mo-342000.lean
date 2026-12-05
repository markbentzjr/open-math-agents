import OMAStatements.S_mo_342000

def splitA : ℕ → ℕ
  | 3 => 1
  | 5 => 1
  | 7 => 1
  | 9 => 2
  | 11 => 1
  | 13 => 3
  | 15 => 1
  | 17 => 1
  | 19 => 2
  | 21 => 1
  | 23 => 3
  | 25 => 1
  | 27 => 1
  | 29 => 2
  | 31 => 5
  | 33 => 4
  | 35 => 2
  | 37 => 1
  | 39 => 2
  | 41 => 1
  | 43 => 3
  | 45 => 4
  | 47 => 2
  | 49 => 2
  | 51 => 5
  | 53 => 4
  | 55 => 1
  | 57 => 1
  | 59 => 2
  | 61 => 3
  | 63 => 5
  | 65 => 3
  | 67 => 1
  | 69 => 2
  | 71 => 6
  | 73 => 3
  | 75 => 1
  | 77 => 5
  | 79 => 4
  | 81 => 5
  | 83 => 4
  | 85 => 1
  | 87 => 2
  | 89 => 2
  | 91 => 1
  | 93 => 4
  | 95 => 1
  | 97 => 2
  | 99 => 2
  | _ => 1

def compB : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 1
  | 11 => 4
  | 12 => 7
  | 13 => 2
  | 14 => 1
  | 15 => 2
  | 16 => 1
  | 17 => 2
  | 18 => 5
  | 19 => 6
  | 20 => 1
  | 21 => 4
  | 22 => 5
  | 23 => 8
  | 24 => 1
  | 25 => 4
  | 26 => 1
  | 27 => 2
  | 28 => 5
  | 29 => 4
  | 30 => 11
  | 31 => 4
  | 32 => 3
  | 33 => 2
  | 34 => 5
  | 35 => 2
  | 36 => 1
  | 37 => 2
  | 38 => 3
  | 39 => 10
  | 40 => 1
  | 41 => 4
  | 42 => 5
  | 43 => 8
  | 44 => 9
  | 45 => 2
  | 46 => 5
  | 47 => 2
  | 48 => 13
  | 49 => 4
  | 50 => 7
  | _ => 1

lemma splitA_cert :
    ∀ n ∈ (Finset.Ico 3 100).filter Odd,
      0 < splitA n ∧ 0 < n - splitA n ∧ splitA n + (n - splitA n) = n ∧
        ((splitA n) ^ 2 + (n - splitA n) ^ 2).Prime := by
  intro n hn
  fin_cases hn <;> norm_num [splitA]

lemma compB_cert :
    ∀ a ∈ Finset.Icc 1 50, 0 < compB a ∧ (a ^ 2 + (compB a) ^ 2).Prime := by
  intro a ha
  fin_cases ha <;> norm_num [compB]

theorem OMA.solution : type_of% @OMA.S_mo_342000.main := by
  constructor
  · intro n h3 hn hodd
    have hm0 : n ∈ Finset.Ico 3 100 := Finset.mem_Ico.mpr ⟨h3, hn⟩
    have hm : n ∈ (Finset.Ico 3 100).filter Odd := Finset.mem_filter.mpr ⟨hm0, hodd⟩
    obtain ⟨ha0, hb0, hsum, hprime⟩ := splitA_cert n hm
    exact ⟨splitA n, n - splitA n, ha0, hb0, hsum, hprime⟩
  · intro a ha0 ha50
    have hm : a ∈ Finset.Icc 1 50 := Finset.mem_Icc.mpr ⟨ha0, ha50⟩
    obtain ⟨hb0, hprime⟩ := compB_cert a hm
    exact ⟨compB a, hb0, hprime⟩
