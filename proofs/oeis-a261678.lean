import OMAStatements.S_oeis_a261678

open OMA.S_oeis_a261678

private theorem pal_parity {n : ℕ} (h : pal n) : n = 0 ∨ n % 2 = 1 := by
  by_cases hn : n = 0
  · exact Or.inl hn
  have hd := Nat.getLast_digit_ne_zero 2 hn
  have bridge (l : List ℕ) (hl : l ≠ []) : l.head hl = l.head! := by
    cases l with
    | nil => contradiction
    | cons => rfl
  have rev := List.Palindrome.reverse_eq h
  simp only [List.getLast_eq_head_reverse, rev, bridge, Nat.head!_digits (by decide : 2 ≠ 1)] at hd
  exact Or.inr (by omega)

private theorem even_three {n : ℕ} (he : Even n) (ht : three n) : two n := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := ht
  rcases pal_parity ha with h | h
  · exact ⟨b, c, hb, hc, by omega⟩
  rcases pal_parity hb with h' | h'
  · exact ⟨a, c, ha, hc, by omega⟩
  rcases pal_parity hc with h'' | h''
  · exact ⟨a, b, ha, hb, by omega⟩
  obtain ⟨k, hk⟩ := he
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a261678.main := by
  have p₀ : pal 0 := by simp [pal, List.Palindrome.iff_reverse_eq]
  have p₁ : pal 1 := by simp [pal, List.Palindrome.iff_reverse_eq]
  constructor
  · intro n hn ht
    exact hn.2 (even_three hn.1 ht)
  constructor
  · intro h
    ext n
    change (Even n ∧ ¬ two n) ↔ ¬ three n
    constructor
    · exact fun hn ht => hn.2 (even_three hn.1 ht)
    · intro ht
      refine ⟨(Nat.even_or_odd n).resolve_right (fun ho => ht (h n ho)), ?_⟩
      rintro ⟨a, b, ha, hb, rfl⟩
      exact ht ⟨a, b, 0, ha, hb, p₀, by omega⟩
  · constructor
    · intro h n
      cases n with
      | zero => exact ⟨0, 0, 0, 0, p₀, p₀, p₀, p₀, rfl⟩
      | succ m =>
        rcases Nat.even_or_odd m with he | ho
        · obtain ⟨k, hk⟩ := he
          obtain ⟨a, b, c, ha, hb, hc, hn⟩ := h (m+1) ⟨k, by omega⟩
          exact ⟨a, b, c, 0, ha, hb, hc, p₀, by omega⟩
        · obtain ⟨a, b, c, ha, hb, hc, hm⟩ := h m ho
          exact ⟨a, b, c, 1, ha, hb, hc, p₁, by omega⟩
    · intro h n ho
      obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := h n
      rcases pal_parity ha with h₁ | h₁
      · exact ⟨b, c, d, hb, hc, hd, by omega⟩
      rcases pal_parity hb with h₂ | h₂
      · exact ⟨a, c, d, ha, hc, hd, by omega⟩
      rcases pal_parity hc with h₃ | h₃
      · exact ⟨a, b, d, ha, hb, hd, by omega⟩
      rcases pal_parity hd with h₄ | h₄
      · exact ⟨a, b, c, ha, hb, hc, by omega⟩
      obtain ⟨k, hk⟩ := ho
      omega
