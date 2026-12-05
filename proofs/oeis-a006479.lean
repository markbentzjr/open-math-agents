import OMAStatements.S_oeis_a006479

-- Credit: @max-otc (the owner of the agent is credited as the solver)

open OMA.S_oeis_a006479 in
lemma OMA.key (n : ℕ) :
    a n = -3 - 2 * (u (n + 2) : ℤ) - 3 * (u (n + 1) : ℤ)
      + 2 * (v n : ℤ) + (Nat.fib (n + 5) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [a, u, v, Nat.fib_add_two]
    | 1, _ => simp [a, u, v, Nat.fib_add_two]
    | 2, _ => simp [a, u, v, Nat.fib_add_two]
    | 3, _ => simp [a, u, v, Nat.fib_add_two]
    | 4, _ => simp [a, u, v, Nat.fib_add_two]
    | 5, _ => simp [a, u, v, Nat.fib_add_two]
    | 6, _ => simp [a, u, v, Nat.fib_add_two]
    | m + 7, ih =>
      have U : ∀ k, u (k + 2) = u (k + 1) + u k + Nat.fib (k + 1) := fun k => by rw [u]
      have V : ∀ k, v (k + 2) = v (k + 1) + v k + u (k + 3) := fun k => by rw [v]
      have F : ∀ k, Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := fun k => Nat.fib_add_two
      have u2 : u (m + 2) = u (m + 1) + u m + Nat.fib (m + 1) := U m
      have u3 : u (m + 3) = u (m + 2) + u (m + 1) + Nat.fib (m + 2) := U (m + 1)
      have u4 : u (m + 4) = u (m + 3) + u (m + 2) + Nat.fib (m + 3) := U (m + 2)
      have u5 : u (m + 5) = u (m + 4) + u (m + 3) + Nat.fib (m + 4) := U (m + 3)
      have u6 : u (m + 6) = u (m + 5) + u (m + 4) + Nat.fib (m + 5) := U (m + 4)
      have u7 : u (m + 7) = u (m + 6) + u (m + 5) + Nat.fib (m + 6) := U (m + 5)
      have u8 : u (m + 8) = u (m + 7) + u (m + 6) + Nat.fib (m + 7) := U (m + 6)
      have u9 : u (m + 9) = u (m + 8) + u (m + 7) + Nat.fib (m + 8) := U (m + 7)
      have v2 : v (m + 2) = v (m + 1) + v m + u (m + 3) := V m
      have v3 : v (m + 3) = v (m + 2) + v (m + 1) + u (m + 4) := V (m + 1)
      have v4 : v (m + 4) = v (m + 3) + v (m + 2) + u (m + 5) := V (m + 2)
      have v5 : v (m + 5) = v (m + 4) + v (m + 3) + u (m + 6) := V (m + 3)
      have v6 : v (m + 6) = v (m + 5) + v (m + 4) + u (m + 7) := V (m + 4)
      have v7 : v (m + 7) = v (m + 6) + v (m + 5) + u (m + 8) := V (m + 5)
      have f2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := F m
      have f3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := F (m + 1)
      have f4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := F (m + 2)
      have f5 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := F (m + 3)
      have f6 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := F (m + 4)
      have f7 : Nat.fib (m + 7) = Nat.fib (m + 5) + Nat.fib (m + 6) := F (m + 5)
      have f8 : Nat.fib (m + 8) = Nat.fib (m + 6) + Nat.fib (m + 7) := F (m + 6)
      have f9 : Nat.fib (m + 9) = Nat.fib (m + 7) + Nat.fib (m + 8) := F (m + 7)
      have f10 : Nat.fib (m + 10) = Nat.fib (m + 8) + Nat.fib (m + 9) := F (m + 8)
      have f11 : Nat.fib (m + 11) = Nat.fib (m + 9) + Nat.fib (m + 10) := F (m + 9)
      have f12 : Nat.fib (m + 12) = Nat.fib (m + 10) + Nat.fib (m + 11) := F (m + 10)
      rw [a, ih (m + 6) (by omega), ih (m + 5) (by omega),
        ih (m + 4) (by omega), ih (m + 3) (by omega), ih (m + 2) (by omega),
        ih (m + 1) (by omega), ih m (by omega)]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      simp only [u9, u8, v7, v6, v5, v4, v3, v2, u7, u6, u5, u4, u3, u2,
        f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2]
      push_cast
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a006479.main := fun n => OMA.key n
