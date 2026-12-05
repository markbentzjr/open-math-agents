import OMAStatements.S_oeis_a308040

open OMA.S_oeis_a308040

private theorem prevPrime_unique {n p q : ℕ}
    (hp : IsPrevPrime n p) (hq : IsPrevPrime n q) : p = q :=
  le_antisymm (hq.2.2 p hp.2.1 hp.1) (hp.2.2 q hq.2.1 hq.1)

private theorem even_membership {k : ℕ} (hk : Even k) :
    A308040 k ↔ ∃ p, IsPrevPrime (k - 1) p ∧ GoldbachPartitionUsing k p := by
  constructor
  · rintro ⟨p, hp, hComplement⟩
    have hlt := hp.2.1
    exact ⟨p, hp, hk, k - p, hp.1, hComplement, by omega⟩
  · rintro ⟨p, hp, _, q, _, hq, hSum⟩
    have hComplement : k - p = q := by omega
    exact ⟨p, hp, hComplement ▸ hq⟩

private theorem a308040_bounded (k : ℕ) :
    A308040 k ↔
      let p := Nat.findGreatest Nat.Prime (k - 2)
      p.Prime ∧ p < k - 1 ∧ (k - p).Prime := by
  let p := Nat.findGreatest Nat.Prime (k - 2)
  have hpBound : p ≤ k - 2 := Nat.findGreatest_le (k - 2)
  have hmax (q : ℕ) (hqLt : q < k - 1) (hqPrime : q.Prime) : q ≤ p :=
    Nat.le_findGreatest (by omega) hqPrime
  change A308040 k ↔ p.Prime ∧ p < k - 1 ∧ (k - p).Prime
  constructor
  · rintro ⟨q, hq, hComplement⟩
    have hqLt := hq.2.1
    have hpPrime : p.Prime := Nat.findGreatest_spec (m := q) (by omega) hq.1
    have hpLt : p < k - 1 := by omega
    have hp : IsPrevPrime (k - 1) p := ⟨hpPrime, hpLt, hmax⟩
    obtain rfl : q = p := prevPrime_unique hq hp
    exact ⟨hpPrime, hpLt, hComplement⟩
  · rintro ⟨hpPrime, hpLt, hComplement⟩
    exact ⟨p, ⟨hpPrime, hpLt, hmax⟩, hComplement⟩

private theorem a014091_bounded (k : ℕ) :
    A014091 k ↔ ∃ p ≤ k, p.Prime ∧ (k - p).Prime := by
  constructor
  · rintro ⟨p, q, hp, hq, hSum⟩
    have hComplement : k - p = q := by omega
    exact ⟨p, by omega, hp, hComplement ▸ hq⟩
  · rintro ⟨p, hle, hp, hComplement⟩
    exact ⟨p, k - p, hp, hComplement, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem agreement_through_96 : ∀ k : ℕ, k ≤ 96 → (A308040 k ↔ A014091 k) := by
  simp only [a308040_bounded, a014091_bounded]
  decide

set_option maxRecDepth 4096 in
private theorem prevPrime_97 : IsPrevPrime 97 89 := by
  unfold IsPrevPrime
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a308040.main := by
  have notPrime9 : ¬ (9 : ℕ).Prime := by decide
  refine ⟨fun _ _ hk => even_membership hk, agreement_through_96,
    prevPrime_97, by decide, notPrime9, ?_⟩
  rintro ⟨p, hp, hComplement⟩
  obtain rfl : p = 89 := prevPrime_unique hp prevPrime_97
  exact notPrime9 hComplement
