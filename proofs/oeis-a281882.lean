import OMAStatements.S_oeis_a281882
import Mathlib

/-!
# A281882: the only primes in the sequence are 2 and 3

For a prime `p`, `sigma p = p + 1`. For `p = 2, 3` the number of divisors of `p + 1` is `2, 3`.
For a prime `p ≥ 5` write `p + 1 = 2^e * o` with `o` odd; here `e ≥ 1`. The number of divisors
is `(e + 1) * d(o)`, and if it is prime then `d(o) = 1`, so `o = 1` and `p = 2^e - 1`. Then `e`
is prime, and `e + 1` is prime as well, which forces `e = 2` and `p = 3`.
-/

open OMA.S_oeis_a281882

theorem OMA.big281882 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ¬ ((p + 1).divisors.card).Prime := by
  intro hprime
  obtain ⟨e, o, ho, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show p + 1 ≠ 0 by omega)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hm
    rw [← hm] at ho
    exact (Nat.not_even_iff_odd.mpr ho) hodd.add_one
  have hcop : Nat.Coprime (2 ^ e) o := Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr ho)
  have hcard : (p + 1).divisors.card = (e + 1) * o.divisors.card := by
    rw [hm, Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow Nat.prime_two,
      Finset.card_map, Finset.card_range]
  rw [hcard] at hprime
  have ho1 : o.divisors.card = 1 := by
    rcases (Nat.prime_mul_iff.mp hprime) with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · omega
  have ho2 : o = 1 := by
    have hopos : 0 < o := ho.pos
    by_contra hne
    have hsub : ({1, o} : Finset ℕ) ⊆ o.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.one_mem_divisors.mpr hopos.ne'
      · exact Nat.mem_divisors_self _ hopos.ne'
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne), ho1] at hc
    omega
  rw [ho2, mul_one] at hm
  rw [ho1, mul_one] at hprime
  have hpe : p = 2 ^ e - 1 := by omega
  have hmers : (2 ^ e - 1).Prime := by
    rw [← hpe]
    exact hp
  have he1 : e ≠ 1 := by
    rintro rfl
    norm_num at hpe
    omega
  have hep := (Nat.prime_of_pow_sub_one_prime he1 hmers).2
  rcases Nat.Prime.eq_two_or_odd' hep with h2 | h2
  · subst h2
    norm_num at hpe
    omega
  · rcases Nat.Prime.eq_two_or_odd' hprime with h3 | h3
    · have : e = 1 := by omega
      exact he1 this
    · obtain ⟨a, ha⟩ := h2
      obtain ⟨b, hb⟩ := h3
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a281882.main := by
  intro p hp
  have hs : ArithmeticFunction.sigma 1 p = p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp]
  unfold IsTerm
  rw [hs]
  constructor
  · intro h
    by_contra hne
    have h5 : 5 ≤ p := by
      have h2 := hp.two_le
      rcases Nat.lt_or_ge p 5 with hlt | hge
      · exfalso
        interval_cases p
        · exact hne (Or.inl rfl)
        · exact hne (Or.inr rfl)
        · exact (by decide : ¬ Nat.Prime 4) hp
      · exact hge
    exact OMA.big281882 p hp h5 h
  · rintro (rfl | rfl) <;> decide
