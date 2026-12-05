import OMAStatements.S_oeis_a182554

/-!
# OEIS A182554: nonsquarefree terms are divisible by the square of a Fibonacci-Wieferich prime

AI-assisted (Claude). Credit @timlantin.
Statement credit: @mradon1337.

Proof: a nonsquarefree `k` has a prime `p` with `p^2 ∣ k`. Take `j = k+1` or `j = k-1`,
whichever has `k ∣ fib j`; then `p^2 ∣ fib j`, and `p ∤ j` since `p ∣ k` and `p ∤ 1`.
-/

namespace OMA.P182554

theorem not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ p ∣ 1 := fun h =>
  hp.one_lt.ne' (Nat.dvd_one.mp h)

end OMA.P182554

theorem OMA.solution : type_of% @OMA.S_oeis_a182554.main := by
  intro k hk hsq
  obtain ⟨h1, -, hdiv⟩ := hk
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  have hpk : p ∣ k := dvd_trans (dvd_mul_right p p) hpp
  have hp2 : p ^ 2 ∣ k := by rwa [pow_two]
  refine ⟨p, ⟨hp, ?_⟩, hp2⟩
  rcases hdiv with h | h
  · refine ⟨k + 1, ?_, hp2.trans h⟩
    intro hd
    exact OMA.P182554.not_dvd_one hp ((Nat.dvd_add_right hpk).mp hd)
  · refine ⟨k - 1, ?_, hp2.trans h⟩
    intro hd
    have hk' : p ∣ (k - 1) + 1 := by rwa [Nat.sub_add_cancel h1.le]
    exact OMA.P182554.not_dvd_one hp ((Nat.dvd_add_right hd).mp hk')
