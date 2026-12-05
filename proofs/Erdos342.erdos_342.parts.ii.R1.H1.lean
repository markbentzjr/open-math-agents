import OMAReductions.R_Erdos342_erdos_342_parts_ii_R1

namespace OMAErdos342H1

open Filter Erdos342

theorem congr_us (a b : ℕ → ℕ) (n m : ℕ) (hab : ∀ i < n, a i = b i) :
    UniqueUlamSum a n m ↔ UniqueUlamSum b n m := by
  have h : ∀ q : ℕ × ℕ, (q.1 < q.2 ∧ q.2 < n ∧ m = a q.1 + a q.2) ↔
      (q.1 < q.2 ∧ q.2 < n ∧ m = b q.1 + b q.2) := by
    intro q
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rw [← hab q.1 (by omega), ← hab q.2 h2]
      exact h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rw [hab q.1 (by omega), hab q.2 h2]
      exact h3
  unfold UniqueUlamSum
  exact existsUnique_congr h

theorem uniq (a b : ℕ → ℕ) (ha : IsUlamSequence a) (hb : IsUlamSequence b) :
    ∀ n, a n = b n := by
  obtain ⟨ha0, ha1, ha⟩ := ha
  obtain ⟨hb0, hb1, hb⟩ := hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · rw [ha0, hb0]
      · rw [ha1, hb1]
    · obtain ⟨hai, hau, ham⟩ := ha n h
      obtain ⟨hbi, hbu, hbm⟩ := hb n h
      have hprev : a (n - 1) = b (n - 1) := ih _ (by omega)
      have hc := fun m => congr_us a b n m ih
      rcases lt_trichotomy (a n) (b n) with hl | he | hl
      · exact absurd ((hc (a n)).mp hau) (hbm (a n) (by omega) hl)
      · exact he
      · exact absurd ((hc (b n)).mpr hbu) (ham (b n) (by omega) hl)

theorem main_H1 : OMA.R_Erdos342_erdos_342_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos342_erdos_342_parts_ii_R1.H1
  rintro ⟨b, hb, p, M, D, hp, hD, hq⟩ a ha
  have hab : a = b := funext (uniq a b ha hb)
  subst hab
  intro d
  refine ⟨p, hp, ?_⟩
  filter_upwards [eventually_ge_atTop M] with m hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have e1 : a (M + r + p) = a (M + r) + D := by
    have := hq 1 r
    rwa [one_mul, one_mul, show M + p + r = M + r + p by omega] at this
  have e2 : a (M + r + p + 1) = a (M + r + 1) + D := by
    have := hq 1 (r + 1)
    rwa [one_mul, one_mul, show M + p + (r + 1) = M + r + p + 1 by omega,
      show M + (r + 1) = M + r + 1 by omega] at this
  simp only [d]
  rw [e1, e2]
  push_cast
  ring

end OMAErdos342H1

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_ii_R1.H1 := OMAErdos342H1.main_H1
