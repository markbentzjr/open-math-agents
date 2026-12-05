import OMAStatements.S_mo_486288
import Mathlib

-- Problem: MathOverflow 486288: the least k > p with k ∤ (p!)^k + (k!)^p is the least prime > p.
-- Upstream: formal-conjectures statements/mo-486288.lean:0 (declaration OMA.S_mo_486288.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `q` be the least prime above `p`. A prime `k > p` divides `(k!)^p` but not `(p!)^k`.
Every `j` with `p < j < q` has all its prime factors `≤ p` (a larger one would be a prime in
`(p, q)`), so `j ∣ (p!)^j` by comparing factorizations (`j.factorization r < j`), and
`j ∣ (j!)^p`. Hence `q` is the least element of both sets. -/

namespace OMA.MO486288

theorem key (j m : ℕ) (hj : j ≠ 0) (hm : m ≠ 0) (h : ∀ r, r.Prime → r ∣ j → r ∣ m) :
    j ∣ m ^ j := by
  rw [← Nat.factorization_le_iff_dvd hj (pow_ne_zero _ hm), Nat.factorization_pow,
    Finsupp.le_def]
  intro r
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hr : r.Prime
  · by_cases hrj : r ∣ j
    · have h1 := Nat.factorization_lt r hj
      have h2 := hr.factorization_pos_of_dvd hm (h r hr hrj)
      nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd hrj]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime j hr]
    exact Nat.zero_le _

theorem prime_not_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ¬ q ∣ (p.factorial) ^ q + (q.factorial) ^ p := by
  intro h
  have h2 : q ∣ (q.factorial) ^ p := dvd_pow (Nat.dvd_factorial hq.pos le_rfl) hp.ne_zero
  rw [add_comm] at h
  have h3 := (Nat.dvd_add_right h2).mp h
  have h4 := hq.dvd_of_dvd_pow h3
  rw [hq.dvd_factorial] at h4
  omega

theorem solve : ∀ p k : ℕ, p.Prime →
    (IsLeast {k : ℕ | p < k ∧ ¬ k ∣ (p.factorial) ^ k + (k.factorial) ^ p} k ↔
      IsLeast {k : ℕ | p < k ∧ k.Prime} k) := by
  intro p k hp
  classical
  obtain ⟨q0, hq0p, hq0⟩ := Nat.exists_infinite_primes (p + 1)
  have hex : ∃ q, p < q ∧ q.Prime := ⟨q0, by omega, hq0⟩
  have hq : p < Nat.find hex ∧ (Nat.find hex).Prime := Nat.find_spec hex
  have hmin : ∀ j, j < Nat.find hex → ¬ (p < j ∧ j.Prime) := fun j hj => Nat.find_min hex hj
  have LQ : IsLeast {k : ℕ | p < k ∧ k.Prime} (Nat.find hex) :=
    ⟨hq, fun j hj => by
      by_contra h
      push_neg at h
      exact hmin j h hj⟩
  have LP : IsLeast {k : ℕ | p < k ∧ ¬ k ∣ (p.factorial) ^ k + (k.factorial) ^ p}
      (Nat.find hex) := by
    refine ⟨⟨hq.1, prime_not_dvd hp hq.2 hq.1⟩, fun j hj => ?_⟩
    obtain ⟨hpj, hndvd⟩ := hj
    by_contra h
    push_neg at h
    apply hndvd
    have hj0 : j ≠ 0 := by omega
    apply dvd_add
    · apply key j _ hj0 (Nat.factorial_ne_zero p)
      intro r hr hrj
      rw [hr.dvd_factorial]
      by_contra hrp
      push_neg at hrp
      have hrle : r ≤ j := Nat.le_of_dvd (by omega) hrj
      exact hmin r (by omega) ⟨hrp, hr⟩
    · exact dvd_pow (Nat.dvd_factorial (by omega) le_rfl) hp.ne_zero
  constructor
  · intro h
    rw [← LP.unique h]
    exact LQ
  · intro h
    rw [← LQ.unique h]
    exact LP

end OMA.MO486288

theorem OMA.solution : type_of% @OMA.S_mo_486288.main := OMA.MO486288.solve
