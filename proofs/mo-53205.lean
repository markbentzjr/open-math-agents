import OMAStatements.S_mo_53205
import Mathlib

namespace OMA.P53205

open OMA.S_mo_53205 Classical

/-- Partitions of `n` whose parts are all 1 or prime and at least `k`. -/
noncomputable def A (n k : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun p => ∀ i ∈ p.parts, (i = 1 ∨ i.Prime) ∧ k ≤ i)

theorem nextprime_spec (k : ℕ+) : (k : ℕ) < (nextprime k : ℕ) ∧ (nextprime k : ℕ).Prime ∧
    ∀ q, (k : ℕ) < q → q.Prime → (nextprime k : ℕ) ≤ q := by
  have hs := Nat.find_spec (Nat.exists_infinite_primes ((k : ℕ) + 1))
  refine ⟨hs.1, hs.2, fun q hq hqp => ?_⟩
  exact Nat.find_min' (Nat.exists_infinite_primes ((k : ℕ) + 1)) ⟨hq, hqp⟩

theorem parts_ne_zero {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition n) : ∃ i, i ∈ p.parts := by
  by_contra h
  push Not at h
  have h0 : p.parts = 0 := Multiset.eq_zero_of_forall_notMem h
  have := p.parts_sum
  rw [h0] at this
  simp at this
  omega

theorem A_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) : A n k = ∅ := by
  ext p
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h
  obtain ⟨i, hi⟩ := parts_ne_zero hn p
  have h1 := Nat.Partition.le_of_mem_parts hi
  have h2 := (h i hi).2
  omega

theorem A_eq {n : ℕ} (hn : 1 ≤ n) (hS : n = 1 ∨ n.Prime) : (A n n).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨Nat.Partition.indiscrete n, ?_⟩
  ext p
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    apply Nat.Partition.ext
    rw [Nat.Partition.indiscrete_parts (by omega)]
    have hr : p.parts = Multiset.replicate (Multiset.card p.parts) n :=
      Multiset.eq_replicate_card.2 fun x hx =>
        le_antisymm ((Multiset.le_sum_of_mem hx).trans_eq p.parts_sum) (h x hx).2
    have hc : Multiset.card p.parts * n = n := by
      have := p.parts_sum
      rw [hr, Multiset.sum_replicate, smul_eq_mul] at this
      simpa using this
    have hc1 : Multiset.card p.parts = 1 := by
      rcases Nat.lt_or_ge (Multiset.card p.parts) 2 with h2 | h2
      · rcases Nat.lt_or_ge (Multiset.card p.parts) 1 with h3 | h3
        · have : Multiset.card p.parts = 0 := by omega
          rw [this] at hc; omega
        · omega
      · nlinarith
    rw [hr, hc1, Multiset.replicate_one]
  · rintro rfl i hi
    rw [Nat.Partition.indiscrete_parts (by omega), Multiset.mem_singleton] at hi
    subst hi
    exact ⟨hS, le_refl _⟩

theorem split {n : ℕ} (k : ℕ+) (hkn : (k : ℕ) < n) (hS : (k : ℕ) = 1 ∨ (k : ℕ).Prime) :
    (A n k).card = (A n (nextprime k)).card + (A (n - k) k).card := by
  have hk1 := k.pos
  obtain ⟨hlt, hpr, hmin⟩ := nextprime_spec k
  rw [← Finset.card_filter_add_card_filter_not (s := A n k) (fun p : Nat.Partition n => (k : ℕ) ∈ p.parts),
    add_comm]
  congr 1
  · congr 1
    ext p
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hk⟩ i hi
      have hne : i ≠ k := fun e => hk (e ▸ hi)
      have hki : (k : ℕ) < i := lt_of_le_of_ne (h i hi).2 (Ne.symm hne)
      refine ⟨(h i hi).1, ?_⟩
      rcases (h i hi).1 with h1 | h1
      · omega
      · exact hmin i hki h1
    · intro h
      refine ⟨fun i hi => ⟨(h i hi).1, le_of_lt (lt_of_lt_of_le hlt (h i hi).2)⟩, fun hk => ?_⟩
      have := (h _ hk).2
      omega
  · symm
    apply Finset.card_bij (fun (q : Nat.Partition (n - k)) _ =>
      (⟨(k : ℕ) ::ₘ q.parts, fun {i} hi => by
          rcases Multiset.mem_cons.1 hi with h | h
          · omega
          · exact q.parts_pos h,
        by simp [q.parts_sum]; omega⟩ : Nat.Partition n))
    · intro q hq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨fun i hi => ?_, Multiset.mem_cons_self _ _⟩
      rcases Multiset.mem_cons.1 hi with h | h
      · subst h
        exact ⟨hS, le_refl _⟩
      · exact hq i h
    · intro a _ b _ hab
      apply Nat.Partition.ext
      have := congrArg Nat.Partition.parts hab
      simpa using this
    · intro p hp
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨⟨p.parts.erase k, fun hi => p.parts_pos (Multiset.erase_subset _ _ hi), ?_⟩, ?_, ?_⟩
      · have hs : (k : ℕ) + (p.parts.erase k).sum = n := by
          simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hp.2)
        omega
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun i hi => hp.1 i (Multiset.erase_subset _ _ hi)
      · apply Nat.Partition.ext
        exact Multiset.cons_erase hp.2

theorem key : ∀ N : ℕ, ∀ n : ℕ, ∀ k : ℕ+, 2 * n - (k : ℕ) = N → 1 ≤ n →
    ((k : ℕ) = 1 ∨ (k : ℕ).Prime) → f n k = (A n k).card := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n k hN hn hS
  rw [f]
  by_cases h1 : (n : ℤ) = 1 ∧ k = 1
  · rw [if_pos h1]
    obtain ⟨a, b⟩ := h1
    have hn1 : n = 1 := by exact_mod_cast a
    subst hn1; subst b
    exact (A_eq le_rfl (Or.inl rfl)).symm
  rw [if_neg h1]
  by_cases h2 : ((k : ℕ) : ℤ) > (n : ℤ) ∨ (n : ℤ) < 0
  · rw [dif_pos h2, A_gt hn (by omega)]
    rfl
  rw [dif_neg h2]
  by_cases h3 : ((k : ℕ) : ℤ) = (n : ℤ)
  · rw [dif_pos h3]
    have : (k : ℕ) = n := by exact_mod_cast h3
    rw [← this] at hn ⊢
    exact (A_eq hn hS).symm
  rw [dif_neg h3]
  have hkn : (k : ℕ) < n := by omega
  have hk1 := k.pos
  obtain ⟨hlt, hpr, _⟩ := nextprime_spec k
  rw [split k hkn hS]
  have hc : ((n : ℕ) : ℤ) - ((k : ℕ) : ℤ) = ((n - k : ℕ) : ℤ) := by push_cast [hkn.le]; ring
  rw [hc]
  congr 1
  · exact ih _ (by omega) n (nextprime k) rfl hn (Or.inr hpr)
  · exact ih _ (by omega) (n - k) k rfl (by omega) hS

end OMA.P53205

theorem OMA.solution : type_of% @OMA.S_mo_53205.main := by
  intro n hn
  rw [OMA.P53205.key _ n 1 rfl hn (Or.inl rfl), OMA.P53205.A]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, p.parts_pos hi⟩⟩
