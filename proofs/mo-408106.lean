import OMAStatements.S_mo_408106

namespace OMA.Mo408106

open Finset

private def M0 (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k = 0 then 0 else f (k - 1)

private def M1 (m : ℤ) (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  m * ((k : ℤ) + 1) * f k - M0 f k

private def e0 (k : ℕ) : ℤ :=
  if k = 0 then 1 else 0

private def op (m : ℤ) : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | n + 1, f =>
    if (n + 1) % 2 = 0 then op m ((n + 1) / 2) (M0 f)
    else op m ((n + 1) / 2) (M1 m f)
termination_by n _ => n
decreasing_by
  all_goals exact Nat.div_lt_self (Nat.succ_pos n) (by decide)

private lemma op_zero (m : ℤ) (f : ℕ → ℤ) : op m 0 f = f := by
  simp [op]

private def sumUpTo (B : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ k ∈ range B, f k

private def vanishesFrom (B : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ k, B ≤ k → f k = 0

private lemma M0_add (f g : ℕ → ℤ) :
    M0 (fun k => f k + g k) = fun k => M0 f k + M0 g k := by
  funext k
  cases k <;> simp [M0]

private lemma M0_smul (c : ℤ) (f : ℕ → ℤ) :
    M0 (fun k => c * f k) = fun k => c * M0 f k := by
  funext k
  cases k <;> simp [M0]

private lemma M1_add (m : ℤ) (f g : ℕ → ℤ) :
    M1 m (fun k => f k + g k) = fun k => M1 m f k + M1 m g k := by
  funext k
  simp only [M1, M0_add]
  rw [Int.mul_add]
  omega

private lemma M1_smul (m c : ℤ) (f : ℕ → ℤ) :
    M1 m (fun k => c * f k) = fun k => c * M1 m f k := by
  funext k
  simp only [M1, M0_smul]
  have h1 : m * ((k : ℤ) + 1) * (c * f k) = c * (m * ((k : ℤ) + 1) * f k) := by
    rw [Int.mul_left_comm, Int.mul_assoc]
  rw [h1, Int.mul_sub]

private lemma op_add (m : ℤ) : ∀ (n : ℕ) (f g : ℕ → ℤ) (k : ℕ),
    op m n (fun x => f x + g x) k = op m n f k + op m n g k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f g k
    cases n with
    | zero => simp [op_zero]
    | succ n =>
      have hdiv : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      by_cases hev : (n + 1) % 2 = 0
      · simp only [op, hev, ↓reduceIte]
        rw [M0_add, ih _ hdiv]
      · simp only [op, hev, ↓reduceIte]
        rw [M1_add, ih _ hdiv]

private lemma op_smul (m c : ℤ) : ∀ (n : ℕ) (f : ℕ → ℤ) (k : ℕ),
    op m n (fun x => c * f x) k = c * op m n f k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f k
    cases n with
    | zero => simp [op_zero]
    | succ n =>
      have hdiv : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      by_cases hev : (n + 1) % 2 = 0
      · simp only [op, hev, ↓reduceIte]
        rw [M0_smul, ih _ hdiv]
      · simp only [op, hev, ↓reduceIte]
        rw [M1_smul, ih _ hdiv]

private lemma M0_vanishes {B : ℕ} {f : ℕ → ℤ} (hf : vanishesFrom B f) :
    vanishesFrom (B + 1) (M0 f) := by
  intro k hk
  cases k with
  | zero => simp [M0]
  | succ k =>
    simp only [M0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    exact hf k (by omega)

private lemma M1_vanishes (m : ℤ) {B : ℕ} {f : ℕ → ℤ} (hf : vanishesFrom B f) :
    vanishesFrom (B + 1) (M1 m f) := by
  intro k hk
  simp only [M1]
  have h1 : f k = 0 := hf k (by omega)
  have h2 : M0 f k = 0 := M0_vanishes hf k hk
  simp [h1, h2]

private lemma e0_vanishes : vanishesFrom 1 e0 := by
  intro k hk
  simp only [e0]
  split_ifs with h
  · omega
  · rfl

private lemma op_vanishes (m : ℤ) : ∀ (n B : ℕ) (f : ℕ → ℤ),
    vanishesFrom B f → vanishesFrom (B + n) (op m n f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B f hf k hk
    cases n with
    | zero =>
      rw [op_zero]
      exact hf k (by omega)
    | succ n =>
      have hdiv : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      have hle : (B + 1) + (n + 1) / 2 ≤ B + (n + 1) := by omega
      by_cases hev : (n + 1) % 2 = 0
      · simp only [op, hev, ↓reduceIte]
        exact ih _ hdiv (B + 1) (M0 f) (M0_vanishes hf) k (le_trans hle hk)
      · simp only [op, hev, ↓reduceIte]
        exact ih _ hdiv (B + 1) (M1 m f) (M1_vanishes m hf) k (le_trans hle hk)

private lemma sumUpTo_M0 (B : ℕ) (f : ℕ → ℤ) :
    sumUpTo (B + 1) (M0 f) = sumUpTo B f := by
  simp only [sumUpTo]
  rw [Finset.sum_range_succ']
  simp [M0]

private lemma sumUpTo_add_vanishes {B : ℕ} {f : ℕ → ℤ} (hf : vanishesFrom B f) :
    ∀ d : ℕ, sumUpTo (B + d) f = sumUpTo B f
  | 0 => rfl
  | d + 1 => by
    simp only [sumUpTo, ← Nat.add_assoc, Finset.sum_range_succ]
    have h0 : f (B + d) = 0 := hf (B + d) (by omega)
    rw [h0, Int.add_zero]
    exact sumUpTo_add_vanishes hf d

private lemma sumUpTo_eq_of_vanishes {B B' : ℕ} {f : ℕ → ℤ}
    (hf : vanishesFrom B f) (hle : B ≤ B') : sumUpTo B' f = sumUpTo B f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact sumUpTo_add_vanishes hf d

private lemma sumUpTo_add (B : ℕ) (f g : ℕ → ℤ) :
    sumUpTo B (fun k => f k + g k) = sumUpTo B f + sumUpTo B g :=
  Finset.sum_add_distrib

private lemma sum_mul_int (s : Finset ℕ) (c : ℤ) (f : ℕ → ℤ) :
    ∑ k ∈ s, c * f k = c * ∑ k ∈ s, f k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih, Int.mul_add]

private lemma sum_mul_rat (s : Finset ℕ) (c : ℚ) (f : ℕ → ℚ) :
    ∑ k ∈ s, c * f k = c * ∑ k ∈ s, f k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih, Rat.mul_add]

private lemma sumUpTo_smul (B : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    sumUpTo B (fun k => c * f k) = c * sumUpTo B f :=
  sum_mul_int (range B) c f

private lemma op_two_mul_pos (m : ℤ) {q : ℕ} (hq : 0 < q) (f : ℕ → ℤ) :
    op m (2 * q) f = op m q (M0 f) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * q ≠ 0)
  rw [hk]
  have hmod : (k + 1) % 2 = 0 := by omega
  have hdiv : (k + 1) / 2 = q := by omega
  simp only [op, hmod, ↓reduceIte, hdiv]

private lemma op_two_mul_add_one (m : ℤ) (q : ℕ) (f : ℕ → ℤ) :
    op m (2 * q + 1) f = op m q (M1 m f) := by
  have hmod : (2 * q + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * q + 1) / 2 = q := by omega
  simp only [op, if_neg hmod, hdiv]

private lemma sumUpTo_op_two_mul (m : ℤ) {B K q : ℕ} {f : ℕ → ℤ}
    (hf : vanishesFrom B f) (hK : B + 2 * q + 1 ≤ K) :
    sumUpTo K (op m (2 * q) f) = sumUpTo K (op m q (M0 f)) := by
  cases q with
  | zero =>
    simp only [Nat.mul_zero, op_zero]
    rw [sumUpTo_eq_of_vanishes hf (by omega : B ≤ K)]
    rw [sumUpTo_eq_of_vanishes (M0_vanishes hf) (by omega : B + 1 ≤ K)]
    exact (sumUpTo_M0 B f).symm
  | succ q =>
    rw [op_two_mul_pos m (Nat.succ_pos q) f]

private lemma op_pow_two_mul_pos (m : ℤ) : ∀ (p : ℕ) {r : ℕ} (_ : 0 < r) (f : ℕ → ℤ),
    op m (2 ^ p * r) f = op m r (M0^[p] f)
  | 0, r, _, f => by simp
  | p + 1, r, hr, f => by
    have hmul : 2 ^ (p + 1) * r = 2 ^ p * (2 * r) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hmul, op_pow_two_mul_pos m p (by omega : 0 < 2 * r) f,
      op_two_mul_pos m hr (M0^[p] f), ← Function.iterate_succ_apply' M0 p f]

private lemma iter_M0_vanishes : ∀ (p B : ℕ) {f : ℕ → ℤ},
    vanishesFrom B f → vanishesFrom (B + p) (M0^[p] f)
  | 0, B, _, hf => by simpa using hf
  | p + 1, B, f, hf => by
    rw [Function.iterate_succ_apply']
    exact M0_vanishes (iter_M0_vanishes p B hf)

private lemma sumUpTo_op_pow_two_mul (m : ℤ) : ∀ (p : ℕ) {B K q : ℕ} {f : ℕ → ℤ},
    vanishesFrom B f → B + p + 2 ^ p * q + 1 ≤ K →
    sumUpTo K (op m (2 ^ p * q) f) = sumUpTo K (op m q (M0^[p] f))
  | 0, B, K, q, f, hf, hK => by simp
  | p + 1, B, K, q, f, hf, hK => by
    have hmul : 2 ^ (p + 1) * q = 2 ^ p * (2 * q) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have h1 : B + p + 2 ^ p * (2 * q) + 1 ≤ K := by
      rw [← hmul]
      omega
    rw [hmul, sumUpTo_op_pow_two_mul m p hf h1]
    have h2 : (B + p) + 2 * q + 1 ≤ K := by
      have hp : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
      have hq : 2 * q ≤ 2 ^ (p + 1) * q := by
        calc 2 * q = 1 * (2 * q) := (Nat.one_mul _).symm
          _ ≤ 2 ^ p * (2 * q) := Nat.mul_le_mul_right (2 * q) hp
          _ = 2 ^ (p + 1) * q := by rw [← hmul]
      omega
    rw [sumUpTo_op_two_mul m (iter_M0_vanishes p B hf) h2,
      ← Function.iterate_succ_apply' M0 p f]

private lemma M1_add_M0_e0 (m : ℤ) :
    (fun k => M1 m e0 k + M0 e0 k) = (fun k => m * e0 k) := by
  funext k
  cases k with
  | zero => simp [M1, M0, e0]
  | succ k => simp [M1, M0, e0]

private lemma M1_M0_comm (m : ℤ) (g : ℕ → ℤ) :
    M1 m (M0 g) = fun k => m * M0 g k + M0 (M1 m g) k := by
  funext k
  cases k with
  | zero => simp [M1, M0]
  | succ k =>
    simp only [M1, M0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have h1 : m * ((↑(k + 1) : ℤ) + 1) * g k = m * ((k : ℤ) + 1) * g k + m * g k := by
      have hcast : ((↑(k + 1) : ℤ) + 1) = ((k : ℤ) + 1) + 1 := by omega
      rw [hcast, Int.mul_add, Int.mul_one, Int.add_mul]
    rw [h1]
    omega

private def A (m : ℤ) (n : ℕ) : ℤ :=
  sumUpTo (n + 1) (op m n e0)

private lemma A_eq_sumUpTo (m : ℤ) (n K : ℕ) (hK : n + 1 ≤ K) :
    A m n = sumUpTo K (op m n e0) := by
  have hv : vanishesFrom (n + 1) (op m n e0) := by
    simpa [Nat.add_comm] using op_vanishes m n 1 e0 e0_vanishes
  exact (sumUpTo_eq_of_vanishes hv hK).symm

private lemma A_satisfies (m : ℤ) : OMA.S_mo_408106.Satisfies m (A m) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [A, sumUpTo, op_zero, e0]
  · intro q
    let K := 2 * q + 2
    have hK1 : (2 * q + 1) + 1 ≤ K := by omega
    have hK2 : 2 * q + 1 ≤ K := by omega
    have hKq : q + 1 ≤ K := by omega
    rw [A_eq_sumUpTo m (2 * q + 1) K hK1, A_eq_sumUpTo m (2 * q) K hK2,
      A_eq_sumUpTo m q K hKq]
    rw [op_two_mul_add_one, sumUpTo_op_two_mul m e0_vanishes (by omega : 1 + 2 * q + 1 ≤ K)]
    have hsum : sumUpTo K (op m q (M1 m e0)) + sumUpTo K (op m q (M0 e0)) =
        m * sumUpTo K (op m q e0) := by
      rw [← sumUpTo_add]
      have hfn : (fun k => op m q (M1 m e0) k + op m q (M0 e0) k) =
          (fun k => m * op m q e0 k) := by
        funext k
        rw [← op_add, M1_add_M0_e0, op_smul]
      rw [hfn, sumUpTo_smul]
    omega
  · intro p q
    let K := 2 ^ (p + 1) * (2 * q + 1) + p + 3
    have hp1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    have hK1 : 2 ^ (p + 1) * (2 * q + 1) + 1 ≤ K := by omega
    have hK2 : 2 ^ (p + 1) * q + 1 ≤ K := by
      have : 2 ^ (p + 1) * q ≤ 2 ^ (p + 1) * (2 * q + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hK3 : 2 ^ p * (4 * q + 1) + 1 ≤ K := by
      have hle : 2 ^ p * (4 * q + 1) ≤ 2 ^ (p + 1) * (2 * q + 1) := by
        calc 2 ^ p * (4 * q + 1) ≤ 2 ^ p * (2 * (2 * q + 1)) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ (p + 1) * (2 * q + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
      omega
    rw [A_eq_sumUpTo m _ K hK1, A_eq_sumUpTo m _ K hK2, A_eq_sumUpTo m _ K hK3]
    rw [op_pow_two_mul_pos m (p + 1) (by omega : 0 < 2 * q + 1) e0, op_two_mul_add_one]
    rw [op_pow_two_mul_pos m p (by omega : 0 < 4 * q + 1) e0]
    have h4q : 4 * q + 1 = 2 * (2 * q) + 1 := by omega
    rw [h4q, op_two_mul_add_one]
    have hKb2 : 1 + (p + 1) + 2 ^ (p + 1) * q + 1 ≤ K := by
      have : 2 ^ (p + 1) * q ≤ 2 ^ (p + 1) * (2 * q + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    rw [sumUpTo_op_pow_two_mul m (p + 1) e0_vanishes hKb2]
    have hKb3 : (1 + p + 1) + 2 * q + 1 ≤ K := by
      have hle : 2 * q ≤ 2 ^ (p + 1) * (2 * q + 1) := by
        calc 2 * q = 1 * (2 * q) := (Nat.one_mul _).symm
          _ ≤ 2 ^ p * (2 * q) := Nat.mul_le_mul_right _ hp1
          _ ≤ 2 ^ p * (2 * (2 * q + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ (p + 1) * (2 * q + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
      omega
    rw [sumUpTo_op_two_mul m (M1_vanishes m (iter_M0_vanishes p 1 e0_vanishes)) hKb3]
    rw [Function.iterate_succ_apply' M0 p e0]
    rw [← sumUpTo_smul, ← sumUpTo_add]
    congr 1
    funext k
    rw [← op_smul, ← op_add, M1_M0_comm]

private lemma even_decomp : ∀ k : ℕ, 0 < k → k % 2 = 0 →
    ∃ p q : ℕ, k = 2 ^ (p + 1) * (2 * q + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkpos hev
    let r := k / 2
    have hrpos : 0 < r := by omega
    have hrlt : r < k := Nat.div_lt_self hkpos (by decide)
    by_cases hrev : r % 2 = 0
    · obtain ⟨p, q, hpq⟩ := ih r hrlt hrpos hrev
      refine ⟨p + 1, q, ?_⟩
      calc k = 2 * r := by omega
        _ = 2 * (2 ^ (p + 1) * (2 * q + 1)) := by rw [hpq]
        _ = (2 ^ (p + 1) * 2) * (2 * q + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ (p + 1))]
        _ = 2 ^ (p + 1 + 1) * (2 * q + 1) := by rw [← Nat.pow_succ]
    · refine ⟨0, r / 2, ?_⟩
      omega

private lemma satisfies_unique {m : ℤ} {a b : ℕ → ℤ}
    (ha : OMA.S_mo_408106.Satisfies m a) (hb : OMA.S_mo_408106.Satisfies m b) :
    ∀ k, a k = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact ha.1.trans hb.1.symm
    | succ k =>
      by_cases hev : (k + 1) % 2 = 0
      · obtain ⟨p, q, hpq⟩ := even_decomp (k + 1) (Nat.succ_pos k) hev
        have hp2 : 0 < 2 ^ (p + 1) := Nat.pow_pos (by decide : 0 < 2)
        have hp1 : 0 < 2 ^ p := Nat.pow_pos (by decide : 0 < 2)
        have h1 : 2 ^ (p + 1) * q < k + 1 := by
          rw [hpq]
          exact Nat.mul_lt_mul_of_pos_left (by omega) hp2
        have h2 : 2 ^ p * (4 * q + 1) < k + 1 := by
          have hlt : 2 ^ p * (4 * q + 1) < 2 ^ p * (2 * (2 * q + 1)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hp1
          have heq : 2 ^ p * (2 * (2 * q + 1)) = k + 1 := by
            rw [← Nat.mul_assoc, ← Nat.pow_succ, ← hpq]
          omega
        rw [hpq, ha.2.2 p q, hb.2.2 p q, ih _ h1, ih _ h2]
      · let q := (k + 1) / 2
        have hq : k + 1 = 2 * q + 1 := by omega
        rw [hq, ha.2.1 q, hb.2.1 q, ih q (by omega), ih (2 * q) (by omega)]

private def R (n : ℕ) : ℕ := (4 ^ n - 1) / 3

private lemma three_dvd_four_pow_sub_one : ∀ n : ℕ, 3 ∣ 4 ^ n - 1
  | 0 => by decide
  | n + 1 => by
    obtain ⟨d, hd⟩ := three_dvd_four_pow_sub_one n
    have hpow : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
    refine ⟨4 * d + 1, ?_⟩
    rw [Nat.pow_succ]
    omega

private lemma R_succ (n : ℕ) : R (n + 1) = 4 * R n + 1 := by
  simp only [R]
  obtain ⟨d, hd⟩ := three_dvd_four_pow_sub_one n
  have h2 : (4 ^ n - 1) / 3 = d := by rw [hd]; exact Nat.mul_div_right d (by decide)
  have hpow : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  have h3 : 4 ^ (n + 1) - 1 = 3 * (4 * d + 1) := by
    rw [Nat.pow_succ]
    omega
  rw [h2, h3, Nat.mul_div_right _ (by decide)]

private lemma sumUpTo_op_R (m : ℤ) : ∀ (n B K : ℕ) {f : ℕ → ℤ},
    vanishesFrom B f → B + R n + 2 * n + 1 ≤ K →
    sumUpTo K (op m (R n) f) = sumUpTo K ((M0 ∘ M1 m)^[n] f)
  | 0, B, K, f, hf, hK => by simp [R, op_zero]
  | n + 1, B, K, f, hf, hK => by
    have hR : R (n + 1) = 2 * (2 * R n) + 1 := by rw [R_succ]; omega
    have hK' : (B + 2) + R n + 2 * n + 1 ≤ K := by
      have : R n ≤ R (n + 1) := by rw [R_succ]; omega
      omega
    have hK2 : (B + 1) + 2 * R n + 1 ≤ K := by
      have : 2 * R n ≤ R (n + 1) := by rw [R_succ]; omega
      omega
    rw [hR, op_two_mul_add_one]
    rw [sumUpTo_op_two_mul m (M1_vanishes m hf) hK2]
    have hsub := sumUpTo_op_R m n (B + 2) K (M0_vanishes (M1_vanishes m hf)) hK'
    change sumUpTo K (op m (R n) (M0 (M1 m f))) = sumUpTo K ((M0 ∘ M1 m)^[n + 1] f)
    rw [hsub]
    change sumUpTo K ((M0 ∘ M1 m)^[n] ((M0 ∘ M1 m) f)) = sumUpTo K ((M0 ∘ M1 m)^[n + 1] f)
    rw [← Function.iterate_succ_apply (M0 ∘ M1 m) n f]

private def L (m : ℤ) (n k : ℕ) : ℤ :=
  if n ≤ k ∧ k ≤ 2 * n then
    (-1 : ℤ) ^ (k - n) * ((n.choose (k - n) : ℤ) * (n.choose (k - n) : ℤ)) *
      (((2 * n - k).factorial : ℕ) : ℤ) * m ^ (2 * n - k)
  else 0

private lemma L_zero (m : ℤ) : L m 0 = e0 := by
  funext k
  cases k with
  | zero => simp [L, e0]
  | succ k => simp [L, e0]

private lemma choose_mul_eq (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    j * n.choose j = (n + 1 - j) * n.choose (j - 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hj2
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : j - 1 ≤ n)
  have hf1 : j.factorial = j * (j - 1).factorial := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simpa using Nat.factorial_succ j'
  have hf2 : (n - (j - 1)).factorial = (n + 1 - j) * (n - j).factorial := by
    have heq : n - (j - 1) = (n - j) + 1 := by omega
    rw [heq, Nat.factorial_succ]
    congr 1
    omega
  have hpos : 0 < (j - 1).factorial * (n - j).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc j * n.choose j * ((j - 1).factorial * (n - j).factorial)
      = n.choose j * j * ((j - 1).factorial * (n - j).factorial) := by
        rw [Nat.mul_comm j (n.choose j)]
    _ = n.choose j * (j * ((j - 1).factorial * (n - j).factorial)) := by
        rw [Nat.mul_assoc (n.choose j)]
    _ = n.choose j * (j * (j - 1).factorial) * (n - j).factorial := by
        rw [← Nat.mul_assoc j, ← Nat.mul_assoc (n.choose j)]
    _ = n.choose j * j.factorial * (n - j).factorial := by rw [← hf1]
    _ = n.factorial := h1
    _ = n.choose (j - 1) * (j - 1).factorial * (n - (j - 1)).factorial := h2.symm
    _ = n.choose (j - 1) * (j - 1).factorial * ((n + 1 - j) * (n - j).factorial) := by
      rw [hf2]
    _ = (n + 1 - j) * n.choose (j - 1) * ((j - 1).factorial * (n - j).factorial) := by
      rw [Nat.mul_assoc (n.choose (j - 1)), Nat.mul_left_comm (j - 1).factorial (n + 1 - j),
        ← Nat.mul_assoc (n.choose (j - 1)), Nat.mul_comm (n.choose (j - 1)) (n + 1 - j),
        Nat.mul_assoc]

private lemma choose_sq_step (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    (n + 1).choose j * (n + 1).choose j * (n + 1 - j).factorial =
      (n + j + 1) * (n.choose j * n.choose j * (n - j).factorial) +
        n.choose (j - 1) * n.choose (j - 1) * (n + 1 - j).factorial := by
  let A := n.choose j
  let B := n.choose (j - 1)
  let c := n + 1 - j
  let F := (n - j).factorial
  have hpas : (n + 1).choose j = B + A := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simpa [A, B] using Nat.choose_succ_succ n j'
  have hfac : c.factorial = c * F := by
    have heq : c = (n - j) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  have hch : c * B = j * A := (choose_mul_eq n j hj1 hj2).symm
  have hcore : (B + A) * (B + A) * c = (n + j + 1) * (A * A) + B * B * c := by
    have hAB1 : B * A * c = A * (c * B) := by
      rw [Nat.mul_comm B A, Nat.mul_assoc, Nat.mul_comm B c]
    have hAB2 : A * B * c = A * (c * B) := by
      rw [Nat.mul_assoc, Nat.mul_comm B c]
    have hAA1 : A * (j * A) = j * (A * A) := by
      rw [← Nat.mul_assoc, Nat.mul_comm A j, Nat.mul_assoc]
    have hAA2 : A * A * c = c * (A * A) := Nat.mul_comm _ _
    have hexp : (B + A) * (B + A) * c = B * B * c + (A * B * c + (B * A * c + A * A * c)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.add_assoc]
    have h2jc : j * (A * A) + (j * (A * A) + c * (A * A)) = (2 * j + c) * (A * A) := by
      simp only [Nat.add_mul, Nat.two_mul, Nat.add_assoc]
    calc (B + A) * (B + A) * c
        = B * B * c + (A * B * c + (B * A * c + A * A * c)) := hexp
      _ = B * B * c + (A * (c * B) + (A * (c * B) + A * A * c)) := by
          rw [hAB1, hAB2]
      _ = B * B * c + (j * (A * A) + (j * (A * A) + c * (A * A))) := by
          rw [hch, hAA1, hAA2]
      _ = B * B * c + (2 * j + c) * (A * A) := by rw [h2jc]
      _ = (n + j + 1) * (A * A) + B * B * c := by
          have hsum : 2 * j + c = n + j + 1 := by omega
          rw [hsum, Nat.add_comm]
  rw [hpas, hfac]
  change (B + A) * (B + A) * (c * F) = (n + j + 1) * (A * A * F) + B * B * (c * F)
  calc (B + A) * (B + A) * (c * F)
      = ((B + A) * (B + A) * c) * F := by rw [← Nat.mul_assoc]
    _ = ((n + j + 1) * (A * A) + B * B * c) * F := by rw [hcore]
    _ = (n + j + 1) * (A * A * F) + B * B * (c * F) := by
        rw [Nat.add_mul, Nat.mul_assoc (n + j + 1), Nat.mul_assoc (B * B)]

private lemma L_step (m : ℤ) (n : ℕ) : (M0 ∘ M1 m) (L m n) = L m (n + 1) := by
  funext k
  cases k with
  | zero =>
    simp [M0, L]
  | succ r =>
    change M1 m (L m n) r = L m (n + 1) (r + 1)
    rw [M1]
    by_cases hlt : r < n
    · have hL1 : L m n r = 0 := by simp [L]; omega
      have hM0 : M0 (L m n) r = 0 := by
        cases r with
        | zero => simp [M0]
        | succ r' => simp [M0, L]; omega
      have hL2 : L m (n + 1) (r + 1) = 0 := by simp [L]; omega
      rw [hL1, hM0, hL2]
      simp
    · by_cases hgt : 2 * n + 1 < r
      · have hL1 : L m n r = 0 := by simp [L]; omega
        have hM0 : M0 (L m n) r = 0 := by
          cases r with
          | zero => simp [M0]
          | succ r' => simp [M0, L]; omega
        have hL2 : L m (n + 1) (r + 1) = 0 := by simp [L]; omega
        rw [hL1, hM0, hL2]
        simp
      · have hr_range : n ≤ r ∧ r ≤ 2 * n + 1 := by omega
        let j := r - n
        by_cases hj0 : j = 0
        · have hrn : r = n := by omega
          rw [hrn]
          have hM0 : M0 (L m n) n = 0 := by
            cases n with
            | zero => simp [M0]
            | succ n' => simp [M0, L]
          have hL1 : L m n n = (n.factorial : ℤ) * m ^ n := by
            have h2 : n ≤ 2 * n := by omega
            have hs1 : n - n = 0 := Nat.sub_self n
            have hs2 : 2 * n - n = n := by omega
            simp [L, h2, hs1, hs2]
          have hL2 : L m (n + 1) (n + 1) = ((n + 1).factorial : ℤ) * m ^ (n + 1) := by
            have h2 : n + 1 ≤ 2 * (n + 1) := by omega
            have hs1 : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
            have hs2 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
            simp [L, h2, hs1, hs2]
          rw [hM0, hL1, hL2, Int.sub_zero, Nat.factorial_succ, Int.pow_succ]
          push_cast
          calc m * ((n : ℤ) + 1) * ((n.factorial : ℤ) * m ^ n)
              = ((n : ℤ) + 1) * (m * ((n.factorial : ℤ) * m ^ n)) := by
                rw [Int.mul_comm m ((n : ℤ) + 1), Int.mul_assoc ((n : ℤ) + 1)]
            _ = ((n : ℤ) + 1) * ((n.factorial : ℤ) * m ^ n * m) := by
                rw [Int.mul_comm m ((n.factorial : ℤ) * m ^ n)]
            _ = ((n : ℤ) + 1) * (n.factorial : ℤ) * (m ^ n * m) := by
                rw [Int.mul_assoc (n.factorial : ℤ) (m ^ n) m,
                  ← Int.mul_assoc ((n : ℤ) + 1)]
        · by_cases hjn : j = n + 1
          · have hr2n : r = 2 * n + 1 := by omega
            rw [hr2n]
            have hL1 : L m n (2 * n + 1) = 0 := by simp [L]
            have hM0 : M0 (L m n) (2 * n + 1) = (-1 : ℤ) ^ n := by
              have h1 : n ≤ 2 * n := by omega
              have hs1 : 2 * n - n = n := by omega
              have hs2 : 2 * n - 2 * n = 0 := Nat.sub_self (2 * n)
              simp [M0, L, h1, hs1, hs2]
            have hL2 : L m (n + 1) (2 * n + 2) = (-1 : ℤ) ^ (n + 1) := by
              have h1 : n + 1 ≤ 2 * n + 2 := by omega
              have h2 : 2 * n + 2 ≤ 2 * (n + 1) := by omega
              have hs1 : 2 * n + 2 - (n + 1) = n + 1 := by omega
              have hs2 : 2 * (n + 1) - (2 * n + 2) = 0 := by omega
              simp [L, h1, h2, hs1, hs2]
            rw [hL1, hM0, hL2, Int.pow_succ]
            simp
          · have hj1 : 1 ≤ j := by omega
            have hj2 : j ≤ n := by omega
            have h1 : n ≤ r ∧ r ≤ 2 * n := ⟨hr_range.1, by omega⟩
            have h2 : n + 1 ≤ r + 1 ∧ r + 1 ≤ 2 * (n + 1) := ⟨by omega, by omega⟩
            have hL1 : L m n r = (-1 : ℤ) ^ j * ((n.choose j : ℤ) * (n.choose j : ℤ)) *
                (((n - j).factorial : ℕ) : ℤ) * m ^ (n - j) := by
              have he1 : r - n = j := by omega
              have he2 : 2 * n - r = n - j := by omega
              simp [L, h1, he1, he2]
            have hM0 : M0 (L m n) r = (-1 : ℤ) ^ (j - 1) *
                ((n.choose (j - 1) : ℤ) * (n.choose (j - 1) : ℤ)) *
                (((n + 1 - j).factorial : ℕ) : ℤ) * m ^ (n + 1 - j) := by
              obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
              have h3' : n ≤ r' ∧ r' ≤ 2 * n := by omega
              have he1' : r' - n = j - 1 := by omega
              have he2' : 2 * n - r' = n + 1 - j := by omega
              simp [M0, hr', L, h3', he1', he2']
            have hL2 : L m (n + 1) (r + 1) = (-1 : ℤ) ^ j *
                (((n + 1).choose j : ℤ) * ((n + 1).choose j : ℤ)) *
                (((n + 1 - j).factorial : ℕ) : ℤ) * m ^ (n + 1 - j) := by
              have he1 : r + 1 - (n + 1) = j := by omega
              have he2 : 2 * (n + 1) - (r + 1) = n + 1 - j := by omega
              simp [L, h2, he1, he2]
            rw [hL1, hM0, hL2]
            have hpow_neg : (-1 : ℤ) ^ j = -((-1 : ℤ) ^ (j - 1)) := by
              obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
              rw [hj', Int.pow_succ]
              simp
            have hpow_m : m * m ^ (n - j) = m ^ (n + 1 - j) := by
              have heq : n + 1 - j = (n - j) + 1 := by omega
              rw [heq, Int.pow_succ, Int.mul_comm]
            have hcore_z : (((n + 1).choose j : ℤ) * ((n + 1).choose j : ℤ)) *
                (((n + 1 - j).factorial : ℕ) : ℤ) =
                ((n : ℤ) + j + 1) * ((n.choose j : ℤ) * (n.choose j : ℤ) *
                  (((n - j).factorial : ℕ) : ℤ)) +
                (n.choose (j - 1) : ℤ) * (n.choose (j - 1) : ℤ) *
                  (((n + 1 - j).factorial : ℕ) : ℤ) := by
              have hnat := choose_sq_step n j hj1 hj2
              exact_mod_cast hnat
            have hr_cast : (r : ℤ) + 1 = (n : ℤ) + (j : ℤ) + 1 := by omega
            rw [hr_cast]
            let s : ℤ := (-1 : ℤ) ^ j * m ^ (n + 1 - j)
            let X : ℤ := (n.choose j : ℤ) * (n.choose j : ℤ) * (((n - j).factorial : ℕ) : ℤ)
            let Y : ℤ := (n.choose (j - 1) : ℤ) * (n.choose (j - 1) : ℤ) *
              (((n + 1 - j).factorial : ℕ) : ℤ)
            have ht1 : m * ((n : ℤ) + (j : ℤ) + 1) * ((-1 : ℤ) ^ j *
                ((n.choose j : ℤ) * (n.choose j : ℤ)) * (((n - j).factorial : ℕ) : ℤ) *
                m ^ (n - j)) = s * (((n : ℤ) + (j : ℤ) + 1) * X) := by
              dsimp only [s, X]
              simp only [Int.mul_assoc]
              rw [Int.mul_comm (((n - j).factorial : ℕ) : ℤ) (m ^ (n - j))]
              rw [Int.mul_left_comm (n.choose j : ℤ) (m ^ (n - j))]
              rw [Int.mul_left_comm (n.choose j : ℤ) (m ^ (n - j))]
              rw [Int.mul_left_comm ((-1 : ℤ) ^ j) (m ^ (n - j))]
              rw [Int.mul_left_comm ((n : ℤ) + (j : ℤ) + 1) (m ^ (n - j))]
              rw [← Int.mul_assoc m (m ^ (n - j)), hpow_m]
              rw [Int.mul_left_comm ((n : ℤ) + (j : ℤ) + 1) ((-1 : ℤ) ^ j)]
              rw [Int.mul_left_comm (m ^ (n + 1 - j)) ((-1 : ℤ) ^ j)]
            have ht2 : -((-1 : ℤ) ^ (j - 1) *
                ((n.choose (j - 1) : ℤ) * (n.choose (j - 1) : ℤ)) *
                (((n + 1 - j).factorial : ℕ) : ℤ) * m ^ (n + 1 - j)) = s * Y := by
              dsimp only [s, Y]
              simp only [Int.mul_assoc]
              rw [← Int.neg_mul, ← hpow_neg]
              rw [Int.mul_comm (((n + 1 - j).factorial : ℕ) : ℤ) (m ^ (n + 1 - j))]
              rw [Int.mul_left_comm (n.choose (j - 1) : ℤ) (m ^ (n + 1 - j))]
              rw [Int.mul_left_comm (n.choose (j - 1) : ℤ) (m ^ (n + 1 - j))]
            have ht3 : (-1 : ℤ) ^ j *
                (((n + 1).choose j : ℤ) * ((n + 1).choose j : ℤ)) *
                (((n + 1 - j).factorial : ℕ) : ℤ) * m ^ (n + 1 - j) =
                s * ((((n + 1).choose j : ℤ) * ((n + 1).choose j : ℤ)) *
                  (((n + 1 - j).factorial : ℕ) : ℤ)) := by
              dsimp only [s]
              simp only [Int.mul_assoc]
              rw [Int.mul_comm (((n + 1 - j).factorial : ℕ) : ℤ) (m ^ (n + 1 - j))]
              rw [Int.mul_left_comm ((n + 1).choose j : ℤ) (m ^ (n + 1 - j))]
              rw [Int.mul_left_comm ((n + 1).choose j : ℤ) (m ^ (n + 1 - j))]
            rw [Int.sub_eq_add_neg, ht1, ht2, ht3, ← Int.mul_add, ← hcore_z]

private lemma iter_M0_M1_e0 (m : ℤ) : ∀ n : ℕ, (M0 ∘ M1 m)^[n] e0 = L m n
  | 0 => (L_zero m).symm
  | n + 1 => by
    rw [Function.iterate_succ_apply', iter_M0_M1_e0 m n, L_step]

private lemma sumUpTo_L (m : ℤ) (n : ℕ) :
    sumUpTo (2 * n + 1) (L m n) =
      ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * ((n.choose j : ℤ) * (n.choose j : ℤ)) *
        (((n - j).factorial : ℕ) : ℤ) * m ^ (n - j) := by
  simp only [sumUpTo]
  have hadd : 2 * n + 1 = n + (n + 1) := by omega
  rw [hadd, Finset.sum_range_add]
  have hzero : ∑ k ∈ range n, L m n k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    simp [L, show ¬ (n ≤ k ∧ k ≤ 2 * n) by omega]
  rw [hzero, Int.zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have h1 : n ≤ n + j := by omega
  have h2 : n + j ≤ 2 * n := by omega
  have he1 : n + j - n = j := by omega
  have he2 : 2 * n - (n + j) = n - j := by omega
  simp [L, h1, h2, he1, he2]

private lemma rat_mul_left_comm (a b c : ℚ) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private lemma rat_eq_div_of_mul_eq (a b c : ℚ) (hb : b ≠ 0) (h : a * b = c) : a = c / b := by
  rw [← h, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

private lemma rat_mul_neg_one_div (m : ℚ) (hm : m ≠ 0) : m * (-(1 / m)) = -1 := by
  have h0 : (-(1 / m) + 1 / m) * m = 0 := by
    rw [Rat.neg_add_cancel, Rat.zero_mul]
  rw [Rat.add_mul, Rat.div_mul_cancel hm] at h0
  have h1 : -(1 / m) * m = -1 := by
    have h2 : -(1 / m) * m + 1 + -1 = 0 + -1 := congrArg (· + -1) h0
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.zero_add] at h2
    exact h2
  rw [Rat.mul_comm, h1]

private lemma rat_pow_mul_neg_one_div (m : ℚ) (hm : m ≠ 0) :
    ∀ j n : ℕ, j ≤ n → m ^ n * (-(1 / m)) ^ j = (-1 : ℚ) ^ j * m ^ (n - j)
  | 0, n, _ => by simp
  | j + 1, n, hjn => by
    have hj : j ≤ n := by omega
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    rw [Rat.pow_succ (-(1 / m)) j, ← Rat.mul_assoc]
    rw [rat_pow_mul_neg_one_div m hm j n hj]
    rw [hsub, Rat.pow_succ m (n - (j + 1))]
    calc (-1 : ℚ) ^ j * (m ^ (n - (j + 1)) * m) * (-(1 / m))
        = (-1 : ℚ) ^ j * (m ^ (n - (j + 1)) * (m * (-(1 / m)))) := by
          rw [Rat.mul_assoc ((-1 : ℚ) ^ j), Rat.mul_assoc (m ^ (n - (j + 1)))]
      _ = (-1 : ℚ) ^ j * (m ^ (n - (j + 1)) * (-1 : ℚ)) := by
          rw [rat_mul_neg_one_div m hm]
      _ = ((-1 : ℚ) ^ j * (-1 : ℚ)) * m ^ (n - (j + 1)) := by
          rw [Rat.mul_comm (m ^ (n - (j + 1))) (-1 : ℚ), ← Rat.mul_assoc]
      _ = (-1 : ℚ) ^ (j + 1) * m ^ (n - (j + 1)) := by
          rw [← Rat.pow_succ]

private lemma rat_cast_sum (s : Finset ℕ) (f : ℕ → ℤ) :
    ((∑ k ∈ s, f k : ℤ) : ℚ) = ∑ k ∈ s, (f k : ℚ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    push_cast
    rw [ih]

private lemma rat_mul_div_assoc (a b c : ℚ) : a * (b / c) = a * b / c := by
  rw [Rat.div_def b c, Rat.div_def (a * b) c, Rat.mul_assoc]

private lemma sum_L_eq_laguerre (m : ℤ) (hm : 0 < m) (n : ℕ) :
    ((∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * ((n.choose j : ℤ) * (n.choose j : ℤ)) *
        (((n - j).factorial : ℕ) : ℤ) * m ^ (n - j) : ℤ) : ℚ) =
      (m : ℚ) ^ n * (n.factorial : ℚ) * OMA.S_mo_408106.laguerre n (1 / (m : ℚ)) := by
  rw [OMA.S_mo_408106.laguerre, ← sum_mul_rat, rat_cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hjn : j ≤ n := by omega
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hjf0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hch : (n.factorial : ℚ) =
      (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjn).symm
  have hpow : (m : ℚ) ^ n * (-(1 / (m : ℚ))) ^ j = (-1 : ℚ) ^ j * (m : ℚ) ^ (n - j) :=
    rat_pow_mul_neg_one_div (m : ℚ) hm0 j n hjn
  push_cast
  rw [rat_mul_div_assoc]
  apply rat_eq_div_of_mul_eq _ (j.factorial : ℚ) _ hjf0
  calc (-1 : ℚ) ^ j * ((n.choose j : ℚ) * (n.choose j : ℚ)) * ((n - j).factorial : ℚ) *
        (m : ℚ) ^ (n - j) * (j.factorial : ℚ)
      = ((-1 : ℚ) ^ j * (m : ℚ) ^ (n - j)) *
          ((n.choose j : ℚ) * ((n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ))) := by
        simp only [Rat.mul_assoc]
        rw [Rat.mul_comm ((n - j).factorial : ℚ) ((m : ℚ) ^ (n - j) * (j.factorial : ℚ))]
        rw [Rat.mul_assoc ((m : ℚ) ^ (n - j)) (j.factorial : ℚ) ((n - j).factorial : ℚ)]
        rw [rat_mul_left_comm (n.choose j : ℚ) ((m : ℚ) ^ (n - j))]
        rw [rat_mul_left_comm (n.choose j : ℚ) ((m : ℚ) ^ (n - j))]
    _ = ((m : ℚ) ^ n * (-(1 / (m : ℚ))) ^ j) * ((n.choose j : ℚ) * (n.factorial : ℚ)) := by
        rw [hpow, ← hch]
    _ = (m : ℚ) ^ n * (n.factorial : ℚ) * ((n.choose j : ℚ) * (-(1 / (m : ℚ))) ^ j) := by
        simp only [Rat.mul_assoc]
        rw [Rat.mul_comm ((-(1 / (m : ℚ))) ^ j) ((n.choose j : ℚ) * (n.factorial : ℚ))]
        rw [Rat.mul_comm (n.choose j : ℚ) (n.factorial : ℚ), Rat.mul_assoc (n.factorial : ℚ)]

end OMA.Mo408106

theorem OMA.solution : type_of% @OMA.S_mo_408106.main := by
  intro m a hm ha n
  have haA : a ((4 ^ n - 1) / 3) = OMA.Mo408106.A m (OMA.Mo408106.R n) :=
    OMA.Mo408106.satisfies_unique ha (OMA.Mo408106.A_satisfies m) ((4 ^ n - 1) / 3)
  let K := OMA.Mo408106.R n + 2 * n + 2
  have hA1 : OMA.Mo408106.A m (OMA.Mo408106.R n) =
      OMA.Mo408106.sumUpTo K (OMA.Mo408106.op m (OMA.Mo408106.R n) OMA.Mo408106.e0) :=
    OMA.Mo408106.A_eq_sumUpTo m (OMA.Mo408106.R n) K (by omega)
  have hA2 : OMA.Mo408106.sumUpTo K (OMA.Mo408106.op m (OMA.Mo408106.R n) OMA.Mo408106.e0) =
      OMA.Mo408106.sumUpTo K ((OMA.Mo408106.M0 ∘ OMA.Mo408106.M1 m)^[n] OMA.Mo408106.e0) :=
    OMA.Mo408106.sumUpTo_op_R m n 1 K OMA.Mo408106.e0_vanishes (by omega)
  have hLvan : OMA.Mo408106.vanishesFrom (2 * n + 1) (OMA.Mo408106.L m n) := by
    intro k hk
    simp [OMA.Mo408106.L, show ¬ (n ≤ k ∧ k ≤ 2 * n) by omega]
  have hA3 : OMA.Mo408106.sumUpTo K (OMA.Mo408106.L m n) =
      OMA.Mo408106.sumUpTo (2 * n + 1) (OMA.Mo408106.L m n) :=
    OMA.Mo408106.sumUpTo_eq_of_vanishes hLvan (by omega)
  rw [haA, hA1, hA2, OMA.Mo408106.iter_M0_M1_e0, hA3, OMA.Mo408106.sumUpTo_L]
  exact OMA.Mo408106.sum_L_eq_laguerre m hm n
