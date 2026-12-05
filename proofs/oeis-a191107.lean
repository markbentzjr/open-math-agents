import OMAStatements.S_oeis_a191107

open OMA.S_oeis_a191107

def g (m : ℕ) : ℕ := Nat.ofDigits 3 (Nat.digits 2 m)

theorem OMA.solution : type_of% @OMA.S_oeis_a191107.main := by
  have gs : ∀ m r, r < 2 → 2 * m + r ≠ 0 → g (2 * m + r) = 3 * g m + r := fun m r hr h => by
    rw [g, Nat.digits_eq_cons_digits_div (by norm_num) h, Nat.ofDigits_cons, ← g,
      show (2 * m + r) / 2 = m by omega]; omega
  have ge : ∀ m, g (2 * m) = 3 * g m := fun m => by
    rcases m.eq_zero_or_pos with rfl | h
    · simp [g]
    · exact gs m 0 (by omega) (by omega)
  have go : ∀ m, g (2 * m + 1) = 3 * g m + 1 := fun m => gs m 1 (by omega) (by omega)
  have mono : StrictMono (fun m => 3 * g m + 1) := strictMono_nat_of_lt_succ fun m => by
    induction m using Nat.evenOddRec with
    | h0 => simp [g]
    | h_even n _ => rw [ge, go]; omega
    | h_odd n ih => rw [go, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, ge]; omega
  have mem : ∀ x, InA191107 x ↔ ∃ m, 3 * g m + 1 = x := fun x => ⟨fun h => by
      induction h with
      | base => exact ⟨0, by simp [g]⟩
      | step1 _ ih => obtain ⟨m, rfl⟩ := ih; exact ⟨2 * m, by rw [ge]; omega⟩
      | step2 _ ih => obtain ⟨m, rfl⟩ := ih; exact ⟨2 * m + 1, by rw [go]⟩,
    by rintro ⟨m, rfl⟩; induction m using Nat.evenOddRec with
      | h0 => simpa [g] using InA191107.base
      | h_even n ih => rw [ge]; convert ih.step1 using 1; omega
      | h_odd n ih => rw [go]; exact ih.step2⟩
  have nth : ∀ j, Nat.nth InA191107 j = 3 * g j + 1 := fun j => by
    rw [← Nat.nth_comp_of_strictMono mono (fun k hk => (mem k).1 hk) fun hf => absurd hf
      (Set.infinite_of_injective_forall_mem mono.injective fun i => (mem _).2 ⟨i, rfl⟩)]
    simp [fun i => (mem (3 * g i + 1)).2 ⟨i, rfl⟩]
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only [nth, A003278, g]; omega
  · have := ge (n - 1)
    simp only [nth, A003278, show 2 * n - 1 - 1 = 2 * (n - 1) by omega, g] at this ⊢; omega
