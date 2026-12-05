import FormalConjectures.ErdosProblems.«539»
open Finset Filter Erdos539

theorem OMA.solution : type_of% @Erdos539.erdos_539.variants.isBigO_sq_cube_root := by
  have gcd_p : ∀ (p a b : ℕ), Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := fun p a b => by
    rcases le_total a b with h | h
    · rw [min_eq_left h]; exact Nat.gcd_eq_left (pow_dvd_pow p h)
    · rw [min_eq_right h]; exact Nat.gcd_eq_right (pow_dvd_pow p h)
  have cof : ∀ x y x' y' : ℕ, (2 ^ x * 3 ^ y) / Nat.gcd (2 ^ x * 3 ^ y) (2 ^ x' * 3 ^ y') = 2 ^ (x - x') * 3 ^ (y - y') := fun x y x' y' => by
    have cop (a b : ℕ) : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by norm_num)
    have hg : Nat.gcd (2 ^ x * 3 ^ y) (2 ^ x' * 3 ^ y') = 2 ^ min x x' * 3 ^ min y y' := by
      rw [Nat.Coprime.gcd_mul _ (cop x' y'), Nat.Coprime.gcd_mul_right_cancel _ (cop x' y).symm,
        mul_comm (2 ^ x), Nat.Coprime.gcd_mul_right_cancel _ (cop x y'), gcd_p, gcd_p]
    rw [hg]; apply Nat.div_eq_of_eq_mul_left (by positivity)
    conv_lhs => rw [show x = (x - x') + min x x' by omega, show y = (y - y') + min y y' by omega]
    rw [pow_add, pow_add]; ring
  refine Asymptotics.IsBigO.of_bound 15 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have t1 : 1 ≤ t := Real.one_le_rpow hn' (by norm_num)
  have t3 : t ^ 3 = n := by rw [show t = (n : ℝ) ^ ((1 : ℝ) / 3) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have t2 : t ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [show t = (n : ℝ) ^ ((1 : ℝ) / 3) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set w := ⌈t⌉₊
  have hw1 : t ≤ w := Nat.le_ceil t
  have hw2 : (w : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnw : n ≤ w ^ 3 := by exact_mod_cast (t3 ▸ pow_le_pow_left₀ (by linarith) hw1 3 : (n : ℝ) ≤ (w : ℝ) ^ 3)
  set m := w ^ 2
  let f : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * 3 ^ (m - p.1 + p.2)
  let D := range (m + 1) ×ˢ range w
  have hinj : Set.InjOn f D := by
    rintro ⟨x, j⟩ hx ⟨x', j'⟩ hx' he
    simp only [D, coe_product, Set.mem_prod, mem_coe, mem_range] at hx hx'
    have h2 := congrArg (·.factorization 2) he; have h3 := congrArg (·.factorization 3) he
    simp [f, Nat.factorization_mul, Nat.prime_two, Nat.prime_three] at h2 h3
    simp only [Prod.mk.injEq]; omega
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq (show n ≤ #(D.image f) by
    rw [card_image_of_injOn hinj]; simp only [D, card_product, card_range]; dsimp [m]; nlinarith)
  let T : Finset (ℕ × ℕ) := (range (m + 1) ×ˢ {0}) ∪ (range w ×ˢ range w) ∪ ({0} ×ˢ range (m + w))
  have hsub : ((A ×ˢ A).image fun p : ℕ × ℕ => p.1 / p.1.gcd p.2) ⊆ T.image fun p => 2 ^ p.1 * 3 ^ p.2 := by
    intro c hc; simp only [mem_image, mem_product, Prod.exists] at hc
    obtain ⟨a, b, ⟨ha, hb⟩, rfl⟩ := hc
    have ha' := hAsub ha; have hb' := hAsub hb
    simp only [D, f, mem_image, mem_product, mem_range, Prod.exists] at ha' hb'
    obtain ⟨x, j, ⟨hx, hj⟩, rfl⟩ := ha'; obtain ⟨x', j', ⟨hx', hj'⟩, rfl⟩ := hb'
    rw [cof]; simp only [T, mem_image, mem_union, mem_product, mem_range, mem_singleton, Prod.exists]
    exact ⟨x - x', (m - x + j) - (m - x' + j'), by omega, rfl⟩
  have hle : #((A ×ˢ A).image fun p : ℕ × ℕ => p.1 / p.1.gcd p.2) ≤ 3 * w ^ 2 + w + 1 := by
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    have u1 := card_union_le ((range (m + 1) ×ˢ {0}) ∪ (range w ×ˢ range w)) ({0} ×ˢ range (m + w))
    have u2 := card_union_le (range (m + 1) ×ˢ ({0} : Finset ℕ)) (range w ×ˢ range w)
    simp only [card_product, card_range, card_singleton] at u1 u2; dsimp [T, m] at u1 u2 ⊢; nlinarith
  have hk : cofactorThreshold n ≤ 3 * w ^ 2 + w + 1 :=
    csSup_le ⟨0, fun _ _ => Nat.zero_le _⟩ fun k hk => (hk A hAcard).trans hle
  have hk' : (cofactorThreshold n : ℝ) ≤ 3 * (w : ℝ) ^ 2 + w + 1 := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← t2]
  nlinarith
