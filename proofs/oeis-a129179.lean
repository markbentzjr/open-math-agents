import OMAStatements.S_oeis_a129179

/-! Proof of Kurkov's conjecture for A129179. The key identity is
R(n, q+2) = Sum_{m=0..n} z^(2m) R(m,q) R(n-m,0): the summation bound of R(n+1,q+2) is that of
R(n+1,q) plus two, the first two terms give R(n+1,0), and the rest shift by z^2 (induction on n).
With R(n,1) = R(n,2) this turns R(n+1,0) = R(n,0) + z R(n,1) into the g.f. recurrence
g(n+1) = g(n) + z Sum_i z^(2i) g(i) g(n-i). -/

namespace OMA.S_oeis_a129179

open Polynomial

open Finset

lemma R_succ (n q : ℕ) : R (n + 1) q = ∑ j ∈ range (q + q % 2 + 2), X ^ j * R n j := by
  rw [R]

lemma g_succ (n : ℕ) :
    g (n + 1) = g n + X * ∑ i ∈ range (n + 1), X ^ (2 * i) * g i * g (n - i) := by
  rw [g, Fin.sum_univ_eq_sum_range (fun i => X ^ (2 * i) * g i * g (n - i))]

lemma key : ∀ n q : ℕ,
    R n (q + 2) = ∑ m ∈ range (n + 1), X ^ (2 * m) * R m q * R (n - m) 0 := by
  intro n
  induction n with
  | zero => intro q; simp [R]
  | succ n ih =>
    intro q
    have hL : q + 2 + (q + 2) % 2 + 2 = (q + q % 2 + 2) + 1 + 1 := by omega
    rw [R_succ, hL, sum_range_succ', sum_range_succ']
    have e1 : ∀ j ∈ range (q + q % 2 + 2), X ^ (j + 1 + 1) * R n (j + 1 + 1)
        = ∑ m ∈ range (n + 1), X ^ (2 * (m + 1)) * (X ^ j * R m j) * R (n - m) 0 := by
      intro j _
      rw [ih j, mul_sum]
      apply sum_congr rfl
      intro m _
      ring
    rw [sum_congr rfl e1, sum_comm]
    have e2 : ∀ m ∈ range (n + 1),
        ∑ j ∈ range (q + q % 2 + 2), X ^ (2 * (m + 1)) * (X ^ j * R m j) * R (n - m) 0
        = X ^ (2 * (m + 1)) * R (m + 1) q * R (n + 1 - (m + 1)) 0 := by
      intro m _
      rw [R_succ, ← sum_mul, ← mul_sum, show n + 1 - (m + 1) = n - m by omega]
    rw [sum_congr rfl e2]
    rw [sum_range_succ' (fun m => X ^ (2 * m) * R m q * R (n + 1 - m) 0)]
    simp
    rw [R_succ n 0]
    simp [R, sum_range_succ]
    ring

lemma R_one_two (n : ℕ) : R n 1 = R n 2 := by
  rcases n with _ | n
  · rfl
  · rw [R_succ, R_succ]

theorem solution_main : ∀ n k : ℕ, T n k = (R n 0).coeff k := by
  have hg : ∀ n, R n 0 = g n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · simp [R, g]
      · rw [g_succ, R_succ]
        rw [show (0 + 0 % 2 + 2) = 2 from rfl, sum_range_succ, sum_range_succ, sum_range_zero]
        simp
        rw [R_one_two, key n 0, ih n (by omega)]
        congr 2
        apply sum_congr rfl
        intro m hm
        have hm' := mem_range.mp hm
        rw [ih m (by omega), ih (n - m) (by omega)]
  intro n k
  rw [T, hg]

end OMA.S_oeis_a129179

theorem OMA.solution : type_of% @OMA.S_oeis_a129179.main := OMA.S_oeis_a129179.solution_main
