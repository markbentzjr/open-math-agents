import FormalConjectures.ErdosProblems.«1028»

-- Problem: Erdős Problem 1028 — upper bound
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1028.lean:78 (declaration Erdos1028.erdos_1028.variants.upper_bound)
-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Sylvester–Hadamard colouring gives H(n) ≪ n^{3/2}. -/

namespace OMA

def sgn (p q : Bool) : ℤ := if (p && q) then -1 else 1

def had (k : ℕ) (a b : Fin k → Bool) : ℤ := ∏ i, sgn (a i) (b i)

lemma had_symm (k : ℕ) (a b : Fin k → Bool) : had k a b = had k b a := by
  simp [had, sgn, Bool.and_comm]

lemma had_pm (k : ℕ) (a b : Fin k → Bool) : had k a b = 1 ∨ had k a b = -1 :=
  Finset.prod_induction _ (fun z => z = 1 ∨ z = -1)
    (by rintro _ _ (h | h) (h' | h') <;> simp [h, h']) (by simp)
    fun i _ => by unfold sgn; split_ifs <;> simp

lemma orth (k : ℕ) (a a' : Fin k → Bool) :
    ∑ b, had k a b * had k a' b = if a = a' then (2 : ℤ) ^ k else 0 := by
  simp_rw [had, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i c => sgn (a i) c * sgn (a' i) c)]
  have fs : ∀ p p' : Bool, ∑ c : Bool, sgn p c * sgn p' c = if p = p' then 2 else 0 := by decide
  simp_rw [fs]
  simp [Finset.prod_ite_zero, funext_iff]

lemma cs_bound (k : ℕ) (S : Finset (Fin k → Bool)) :
    (∑ a ∈ S, ∑ b ∈ S, had k a b) ^ 2 ≤ 2 ^ k * (S.card : ℤ) ^ 2 := by
  set v : (Fin k → Bool) → ℤ := fun b => ∑ a ∈ S, had k a b with hv
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℤ)) v
  have h2 : ∑ b ∈ S, v b ^ 2 ≤ ∑ b, v b ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h3 : ∑ b, v b ^ 2 = 2 ^ k * (S.card : ℤ) := by
    simp_rw [hv, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := S), orth]
    simp [Finset.sum_ite_eq, mul_comm]
  rw [Finset.sum_comm]
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3.le) (Nat.cast_nonneg S.card : (0 : ℤ) ≤ _)]

lemma full_sum (g : ℕ → ℕ → ℤ) (hg : ∀ x y, g x y = g y x) (X : Finset ℕ) :
    ∑ x ∈ X, ∑ y ∈ X, g x y
      = 2 * (∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), g x y) + ∑ x ∈ X, g x x := by
  have hB : ∑ x ∈ X, ∑ y ∈ X, (if y < x then g x y else 0)
      = ∑ x ∈ X, ∑ y ∈ X, (if x < y then g x y else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hg]
  have hC : ∑ x ∈ X, ∑ y ∈ X, (if x = y then g x y else 0) = ∑ x ∈ X, g x x :=
    Finset.sum_congr rfl fun x hx => by simp [hx]
  have hs : ∀ x y, g x y = (if x < y then g x y else 0) + (if y < x then g x y else 0)
      + (if x = y then g x y else 0) := fun x y => by
    split_ifs <;> omega
  simp only [Finset.sum_filter]
  conv_lhs => enter [2, x, 2, y]; rw [hs x y]
  simp only [Finset.sum_add_distrib]
  rw [hB, hC]; ring

lemma H_le (n : ℕ) (hn : 1 ≤ n) : Erdos1028.H n ≤ Nat.sqrt (2 * n ^ 3) := by
  set k := Nat.log 2 n + 1 with hk
  have hlt : n < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) n
  have hle : 2 ^ k ≤ 2 * n := by
    rw [hk, pow_succ]
    have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    omega
  let e : ℕ → (Fin k → Bool) := fun x i => x.testBit i.val
  let f : ℕ → ℕ → ℤ := fun x y => had k (e x) (e y)
  apply Nat.sInf_le
  refine ⟨f, fun x y => had_pm k _ _, fun X hX => ?_⟩
  have hXn : ∀ x ∈ X, x < 2 ^ k := fun x hx => by
    have := Finset.mem_Icc.mp (hX hx)
    omega
  have hinj : Set.InjOn e X := fun x hx y hy hxy => Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < k
    · exact congrFun hxy ⟨i, hi⟩
    · have : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (by have := hXn x hx; omega),
        Nat.testBit_eq_false_of_lt (by have := hXn y hy; omega)]
  have hcX : (X.card : ℤ) ≤ n := by simpa using Finset.card_le_card hX
  have hT : (∑ x ∈ X, ∑ y ∈ X, f x y) ^ 2 ≤ 2 ^ k * (X.card : ℤ) ^ 2 := by
    have h := cs_bound k (X.image e)
    rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at h
    simp_rw [Finset.sum_image hinj] at h
    exact h
  have hdec := full_sum f (fun x y => had_symm k _ _) X
  have hD : |∑ x ∈ X, f x x| ≤ n :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun x _ => by
      rcases had_pm k (e x) (e x) with h | h <;> simp [f, h])).trans (by simpa using hcX)
  have h2k : ((2 ^ k : ℕ) : ℤ) ≤ 2 * n := by exact_mod_cast hle
  push_cast at h2k
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hT' : (∑ x ∈ X, ∑ y ∈ X, f x y) ^ 2 ≤ 2 * (n : ℤ) * n ^ 2 :=
    hT.trans (mul_le_mul h2k (pow_le_pow_left₀ (by positivity) hcX 2) (by positivity) (by positivity))
  have hD2 := pow_le_pow_left₀ (abs_nonneg _) hD 2
  rw [sq_abs] at hD2
  rw [hdec] at hT'
  have hP2 : (∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y) ^ 2 ≤ 2 * (n : ℤ) ^ 3 := by
    nlinarith [sq_nonneg (2 * (∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y) + 2 * ∑ x ∈ X, f x x),
      mul_nonneg (sub_nonneg.2 hn1) (sq_nonneg (n : ℤ))]
  unfold Erdos1028.imbalance
  rw [Int.abs_eq_natAbs]
  refine Int.ofNat_le.2 (Nat.le_sqrt'.2 ?_)
  exact_mod_cast (Int.natAbs_sq _).trans_le hP2

end OMA

theorem OMA.solution : type_of% @Erdos1028.erdos_1028.variants.upper_bound := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h2 : (Erdos1028.H n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 3 := by exact_mod_cast Nat.le_sqrt'.1 (H_le n hn)
  have hy : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hy0 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hy0]
  nlinarith [(Erdos1028.H n).cast_nonneg (α := ℝ)]
