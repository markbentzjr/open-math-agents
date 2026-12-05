import OMAStatements.S_oeis_a046363

namespace OMA.A046363Aux
open OMA.S_oeis_a046363

lemma pfl3 (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p * q * r).primeFactorsList.Perm [p, q, r] := by
  have h1 := Nat.perm_primeFactorsList_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have h2 := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hr] at h1
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at h2
  refine h1.trans ?_
  simpa using h2.append_right [r]

lemma mem_of_prime (P : ℕ) (hP : P.Prime) (h5 : 5 < P) (H : TernaryGoldbach) :
    ∃ m, (IsTerm m ∧ IsTriprime m) ∧ m.primeFactorsList.sum = P := by
  have hodd : Odd P := hP.odd_of_ne_two (by omega)
  obtain ⟨p, q, r, hp, hq, hr, hPe⟩ := H P hodd h5
  have hperm := pfl3 p q r hp hq hr
  have hsum : (p * q * r).primeFactorsList.sum = P := by
    rw [hperm.sum_eq, hPe]; simp [add_assoc]
  have hlen : (p * q * r).primeFactorsList.length = 3 := by
    rw [hperm.length_eq]; rfl
  refine ⟨p * q * r, ⟨⟨?_, ?_, ?_⟩, hlen⟩, hsum⟩
  · have := hp.two_le; have := hq.two_le; have := hr.two_le
    have : 2 * 1 * 1 ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  · intro hm
    rw [Nat.primeFactorsList_prime hm] at hlen
    simp at hlen
  · rw [hsum]; exact hP

end OMA.A046363Aux

open OMA.S_oeis_a046363 in
theorem OMA.solution : type_of% @OMA.S_oeis_a046363.main := by
  intro H hfin
  have himg := hfin.image (fun m : ℕ => m.primeFactorsList.sum)
  have hsub : {P : ℕ | P.Prime ∧ 5 < P} ⊆ (fun m : ℕ => m.primeFactorsList.sum) ''
      {m : ℕ | IsTerm m ∧ IsTriprime m} := by
    rintro P ⟨hP, h5⟩
    obtain ⟨m, hm, hs⟩ := OMA.A046363Aux.mem_of_prime P hP h5 H
    exact ⟨m, hm, hs⟩
  have hPfin := himg.subset hsub
  obtain ⟨B, hB⟩ := hPfin.bddAbove
  obtain ⟨P, hPB, hP⟩ := Nat.exists_infinite_primes (B + 6)
  have := hB (show P ∈ {P : ℕ | P.Prime ∧ 5 < P} from ⟨hP, by omega⟩)
  omega

-- The statement statements/oeis-a046363.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
