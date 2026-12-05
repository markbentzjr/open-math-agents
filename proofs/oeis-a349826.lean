import OMAStatements.S_oeis_a349826

namespace OMA.S_oeis_a349826_Proof

open OMA.S_oeis_a349826

private abbrev Good (n : ℕ) : Prop :=
  n.Prime ∨ n ∈ ({0, 27, 30, 28, 33} : Finset ℕ)

private abbrev Reach (n : ℕ) : Prop :=
  ∃ k : ℕ, Good (f^[k] n)

private lemma pow_le_prod {b : ℕ} : ∀ L : List ℕ, (∀ x ∈ L, b ≤ x) → b ^ L.length ≤ L.prod
  | [], _ => by simp
  | a :: t, h => by
    have ha : b ≤ a := h a (List.mem_cons_self ..)
    have ht : b ^ t.length ≤ t.prod := pow_le_prod t (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul ha ht

private lemma pow_mul_sum_le {b : ℕ} :
    ∀ L : List ℕ, (∀ x ∈ L, b ≤ x) → L ≠ [] → b ^ (L.length - 1) * L.sum ≤ L.length * L.prod
  | [], _, hne => absurd rfl hne
  | [a], _, _ => by simp
  | a :: c :: t, h, _ => by
    let L' := c :: t
    have ha : b ≤ a := h a (List.mem_cons_self ..)
    have hL' : ∀ x ∈ L', b ≤ x := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hprod : b ^ L'.length ≤ L'.prod := pow_le_prod L' hL'
    have hih : b ^ (L'.length - 1) * L'.sum ≤ L'.length * L'.prod :=
      pow_mul_sum_le L' hL' (List.cons_ne_nil c t)
    have hlen : L'.length ≥ 1 := by simp [L']
    have hpow : b ^ L'.length = b * b ^ (L'.length - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hlen, pow_succ']
    change b ^ L'.length * (a + L'.sum) ≤ (L'.length + 1) * (a * L'.prod)
    have h1 : b ^ L'.length * a ≤ a * L'.prod := by
      calc b ^ L'.length * a = a * b ^ L'.length := Nat.mul_comm _ _
      _ ≤ a * L'.prod := Nat.mul_le_mul_left a hprod
    have h2 : b ^ L'.length * L'.sum ≤ L'.length * (a * L'.prod) := by
      calc b ^ L'.length * L'.sum
          = b * (b ^ (L'.length - 1) * L'.sum) := by rw [hpow, mul_assoc]
      _ ≤ a * (L'.length * L'.prod) := Nat.mul_le_mul ha hih
      _ = L'.length * (a * L'.prod) := by ring
    calc b ^ L'.length * (a + L'.sum)
        = b ^ L'.length * a + b ^ L'.length * L'.sum := Nat.mul_add _ _ _
    _ ≤ a * L'.prod + L'.length * (a * L'.prod) := Nat.add_le_add h1 h2
    _ = (L'.length + 1) * (a * L'.prod) := by ring

private lemma sq_lt_two_pow_pred : ∀ m : ℕ, 7 ≤ m → m * m < 2 ^ (m - 1)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, hm => by omega
  | 3, hm => by omega
  | 4, hm => by omega
  | 5, hm => by omega
  | 6, hm => by omega
  | 7, _ => by norm_num
  | m + 8, _ => by
    have ih := sq_lt_two_pow_pred (m + 7) (by omega)
    have hpow : 2 ^ (m + 8 - 1) = 2 * 2 ^ (m + 7 - 1) := by
      show 2 ^ (m + 7) = 2 * 2 ^ (m + 6)
      rw [pow_succ']
    rw [hpow]
    nlinarith

private lemma bound_ge_seven (L : List ℕ) (hL : ∀ x ∈ L, 2 ≤ x) (hlen : 7 ≤ L.length) :
    L.length * L.sum < L.prod := by
  have hne : L ≠ [] := by intro h; simp [h] at hlen
  have h1 : 2 ^ (L.length - 1) * L.sum ≤ L.length * L.prod := pow_mul_sum_le L hL hne
  have h2 : L.length * L.length < 2 ^ (L.length - 1) := sq_lt_two_pow_pred L.length hlen
  have hprod_pos : 0 < L.prod := by
    have hp := pow_le_prod L hL
    have hpow : 0 < 2 ^ L.length := by positivity
    omega
  have h3 : 2 ^ (L.length - 1) * (L.length * L.sum) < 2 ^ (L.length - 1) * L.prod := by
    calc 2 ^ (L.length - 1) * (L.length * L.sum)
        = L.length * (2 ^ (L.length - 1) * L.sum) := by ring
    _ ≤ L.length * (L.length * L.prod) := Nat.mul_le_mul_left L.length h1
    _ = (L.length * L.length) * L.prod := by ring
    _ < 2 ^ (L.length - 1) * L.prod := Nat.mul_lt_mul_of_pos_right h2 hprod_pos
  exact Nat.lt_of_mul_lt_mul_left h3

private lemma bound_two {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hprod : 64 < a * b) :
    2 * (a + b) < a * b := by
  by_cases ha3 : a = 3
  · subst ha3; omega
  · by_cases ha4 : a = 4
    · subst ha4; omega
    · nlinarith

private lemma bound_three {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hprod : 64 < a * b * c) : 3 * (a + b + c) < a * b * c := by
  by_cases ha2 : a = 2
  · subst ha2
    by_cases hb2 : b = 2
    · subst hb2; omega
    · by_cases hb3 : b = 3
      · subst hb3; omega
      · nlinarith
  · by_cases hb3 : b = 3
    · have ha3 : a = 3 := by omega
      subst ha3; subst hb3; omega
    · have h12 : 12 ≤ a * b := by
        calc 12 = 3 * 4 := rfl
        _ ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
      nlinarith

private lemma bound_four {a b c d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hprod : 64 < a * b * c * d) : 4 * (a + b + c + d) < a * b * c * d := by
  by_cases hc2 : c = 2
  · have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    subst ha2; subst hb2; subst hc2; omega
  · by_cases hc3 : c = 3
    · subst hc3
      by_cases hb2 : b = 2
      · have ha2 : a = 2 := by omega
        subst ha2; subst hb2; omega
      · have hb3 : b = 3 := by omega
        subst hb3
        by_cases ha2 : a = 2
        · subst ha2; omega
        · have ha3 : a = 3 := by omega
          subst ha3; omega
    · have hc4 : 4 ≤ c := by omega
      by_cases ha2 : a = 2
      · subst ha2
        have h16 : 16 ≤ 2 * b * c := by
          calc 16 = 2 * 2 * 4 := rfl
          _ ≤ 2 * b * c := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) hc4
        have hlt : 2 + b + c + d < 4 * d := by omega
        nlinarith
      · have h36 : 36 ≤ a * b * c := by
          calc 36 = 3 * 3 * 4 := rfl
          _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hc4
        nlinarith

private lemma bound_five {a b c d e : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hprod : 64 < a * b * c * d * e) :
    5 * (a + b + c + d + e) < a * b * c * d * e := by
  by_cases hd2 : d = 2
  · have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    have hc2 : c = 2 := by omega
    subst ha2; subst hb2; subst hc2; subst hd2; omega
  · by_cases ha2 : a = 2
    · subst ha2
      by_cases hd3 : d = 3
      · subst hd3
        have h24 : 24 ≤ 2 * b * c * 3 := by
          calc 24 = 2 * 2 * 2 * 3 := rfl
          _ ≤ 2 * b * c * 3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) le_rfl
        nlinarith
      · have h32 : 32 ≤ 2 * b * c * d := by
          calc 32 = 2 * 2 * 2 * 4 := rfl
          _ ≤ 2 * b * c * d := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
        nlinarith
    · have h81 : 81 ≤ a * b * c * d := by
        calc 81 = 3 * 3 * 3 * 3 := rfl
        _ ≤ a * b * c * d := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      nlinarith

private lemma bound_six {a b c d e g : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (heg : e ≤ g) (hprod : 64 < a * b * c * d * e * g) :
    6 * (a + b + c + d + e + g) < a * b * c * d * e * g := by
  by_cases he2 : e = 2
  · have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    have hc2 : c = 2 := by omega
    have hd2 : d = 2 := by omega
    subst ha2; subst hb2; subst hc2; subst hd2; subst he2; omega
  · have h48 : 48 ≤ a * b * c * d * e := by
      calc 48 = 2 * 2 * 2 * 2 * 3 := rfl
      _ ≤ a * b * c * d * e :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega))
          (by omega)
    nlinarith

private lemma f_lt_of_gt_64 {n : ℕ} (hn : 64 < n) (hnp : ¬ n.Prime)
    (hn2p : ¬ ∃ p : ℕ, p.Prime ∧ n = 2 * p) : f n < n := by
  have hn0 : n ≠ 0 := by omega
  set L := Nat.primeFactorsList n
  have hprod : L.prod = n := Nat.prod_primeFactorsList hn0
  have hge2 : ∀ x ∈ L, 2 ≤ x := fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le
  have hprime : ∀ x ∈ L, x.Prime := fun x hx => Nat.prime_of_mem_primeFactorsList hx
  have hsort : L.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted n).pairwise
  change L.length * L.sum < n
  rw [← hprod] at hn ⊢
  match L with
  | [] => simp at hn
  | [a] =>
    exfalso
    rw [List.prod_singleton] at hprod
    have ha : a.Prime := hprime a (by simp)
    rw [hprod] at ha
    exact hnp ha
  | [a, b] =>
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
      and_true] at hsort
    have ha : a.Prime := hprime a (by simp)
    have hb : b.Prime := hprime b (by simp)
    have ha_ne2 : a ≠ 2 := by
      intro h2
      apply hn2p
      refine ⟨b, hb, ?_⟩
      rw [← hprod, h2]; simp
    have ha3 : 3 ≤ a := by have := ha.two_le; omega
    simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, add_zero, mul_one] at hn ⊢
    exact bound_two ha3 hsort.1 hn
  | [a, b, c] =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
      List.Pairwise.nil, and_true] at hsort
    have ha : 2 ≤ a := hge2 a (by simp)
    simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, add_zero, mul_one] at hn ⊢
    have h1 := bound_three ha hsort.1.1 hsort.2.1.1 (by linarith [hn])
    linarith
  | [a, b, c, d] =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
      List.Pairwise.nil, and_true] at hsort
    have ha : 2 ≤ a := hge2 a (by simp)
    simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, add_zero, mul_one] at hn ⊢
    have h1 := bound_four ha hsort.1.1 hsort.2.1.1 hsort.2.2.1.1 (by linarith [hn])
    linarith
  | [a, b, c, d, e] =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
      List.Pairwise.nil, and_true] at hsort
    have ha : 2 ≤ a := hge2 a (by simp)
    simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, add_zero, mul_one] at hn ⊢
    have h1 := bound_five ha hsort.1.1 hsort.2.1.1 hsort.2.2.1.1 hsort.2.2.2.1.1 (by linarith [hn])
    linarith
  | [a, b, c, d, e, g] =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
      List.Pairwise.nil, and_true] at hsort
    have ha : 2 ≤ a := hge2 a (by simp)
    simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, add_zero, mul_one] at hn ⊢
    have h1 := bound_six ha hsort.1.1 hsort.2.1.1 hsort.2.2.1.1 hsort.2.2.2.1.1 hsort.2.2.2.2.1.1
      (by linarith [hn])
    linarith
  | a :: b :: c :: d :: e :: g :: h :: t =>
    exact bound_ge_seven (a :: b :: c :: d :: e :: g :: h :: t) hge2 (by simp)

private lemma mul_succ_le_three_pow : ∀ k : ℕ, 4 ≤ k → k * (k + 1) ≤ 3 ^ (k - 1)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, hk => by omega
  | 4, _ => by norm_num
  | k + 5, _ => by
    have ih := mul_succ_le_three_pow (k + 4) (by omega)
    have hpow : 3 ^ (k + 5 - 1) = 3 * 3 ^ (k + 4 - 1) := by
      show 3 ^ (k + 4) = 3 * 3 ^ (k + 3)
      rw [pow_succ']
    rw [hpow]
    nlinarith

private lemma two_mul_add_ten_lt_three_pow : ∀ k : ℕ, 3 ≤ k → 2 * k + 10 < 3 ^ k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, _ => by norm_num
  | k + 4, _ => by
    have ih := two_mul_add_ten_lt_three_pow (k + 3) (by omega)
    rw [pow_succ']
    omega

private lemma odd_composite_bound (L : List ℕ) (hL : ∀ x ∈ L, 3 ≤ x)
    (hlen : 2 ≤ L.length) (hprod : 35 ≤ L.prod) :
    (L.length + 1) * (2 + L.sum) + 8 < 2 * L.prod := by
  by_cases h2 : L.length = 2
  · match L with
    | [a, b] =>
      have ha : 3 ≤ a := hL a (by simp)
      have hb : 3 ≤ b := hL b (by simp)
      simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
        List.prod_cons, List.prod_nil, add_zero, mul_one] at hprod ⊢
      by_cases ha5 : a ≤ 5
      · interval_cases a <;> omega
      · by_cases hb5 : b ≤ 5
        · interval_cases b <;> omega
        · nlinarith
    | [] | [_] | _ :: _ :: _ :: _ => simp at h2
  · by_cases h3 : L.length = 3
    · have hne : L ≠ [] := by intro h; simp [h] at h3
      have hsum := pow_mul_sum_le L hL hne
      rw [h3] at hsum ⊢
      norm_num at hsum
      omega
    · have hk4 : 4 ≤ L.length := by omega
      have hne : L ≠ [] := by intro h; simp [h] at hk4
      have hsum := pow_mul_sum_le L hL hne
      have hpow_le : 3 ^ L.length ≤ L.prod := pow_le_prod L hL
      have h1 : L.length * (L.length + 1) ≤ 3 ^ (L.length - 1) :=
        mul_succ_le_three_pow L.length hk4
      have h2 : 2 * L.length + 10 < 3 ^ L.length :=
        two_mul_add_ten_lt_three_pow L.length (by omega)
      have h3pow_pos : 0 < 3 ^ (L.length - 1) := by positivity
      have hstep :
          3 ^ (L.length - 1) * ((L.length + 1) * (2 + L.sum) + 8) <
            3 ^ (L.length - 1) * (2 * L.prod) := by
        have ha :
            3 ^ (L.length - 1) * ((L.length + 1) * L.sum) ≤
              3 ^ (L.length - 1) * L.prod := by
          calc 3 ^ (L.length - 1) * ((L.length + 1) * L.sum)
              = (L.length + 1) * (3 ^ (L.length - 1) * L.sum) := by ring
          _ ≤ (L.length + 1) * (L.length * L.prod) := Nat.mul_le_mul_left _ hsum
          _ = (L.length * (L.length + 1)) * L.prod := by ring
          _ ≤ 3 ^ (L.length - 1) * L.prod := Nat.mul_le_mul_right _ h1
        have hb : 3 ^ (L.length - 1) * (2 * L.length + 10) < 3 ^ (L.length - 1) * L.prod :=
          Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 hpow_le) h3pow_pos
        linarith
      exact Nat.lt_of_mul_lt_mul_left hstep

private lemma f_two_mul_eq {m : ℕ} (hm : m ≠ 0) :
    f (2 * m) = ((Nat.primeFactorsList m).length + 1) * (2 + (Nat.primeFactorsList m).sum) := by
  have hperm := Nat.perm_primeFactorsList_mul (by norm_num : (2 : ℕ) ≠ 0) hm
  have h2 : Nat.primeFactorsList 2 = [2] := Nat.primeFactorsList_prime Nat.prime_two
  unfold f
  rw [hperm.length_eq, hperm.sum_eq, List.length_append, List.sum_append, h2]
  simp only [List.length_singleton, List.sum_singleton]
  ring

private lemma f_two_mul_prime {p : ℕ} (hp : p.Prime) : f (2 * p) = 2 * (p + 2) := by
  rw [f_two_mul_eq hp.ne_zero, Nat.primeFactorsList_prime hp]
  simp only [List.length_singleton, List.sum_singleton]
  ring

private lemma f_two_mul_odd_comp {q : ℕ} (hq35 : 35 ≤ q) (hodd : q % 2 = 1) (hnp : ¬ q.Prime) :
    f (2 * q) + 8 < 2 * q := by
  have hq0 : q ≠ 0 := by omega
  rw [f_two_mul_eq hq0]
  set L := Nat.primeFactorsList q
  have hprod : L.prod = q := Nat.prod_primeFactorsList hq0
  have hprime : ∀ x ∈ L, x.Prime := fun x hx => Nat.prime_of_mem_primeFactorsList hx
  have hge3 : ∀ x ∈ L, 3 ≤ x := by
    intro x hx
    have hxp : x.Prime := hprime x hx
    have hdvd : x ∣ q := Nat.dvd_of_mem_primeFactorsList hx
    have hne2 : x ≠ 2 := by
      intro h2
      subst h2
      omega
    have := hxp.two_le
    omega
  have hlen : 2 ≤ L.length := by
    by_contra hlt
    match L with
    | [] => simp at hprod; omega
    | [a] =>
      have ha : a.Prime := hprime a (by simp)
      rw [List.prod_singleton] at hprod
      rw [hprod] at ha
      exact hnp ha
    | _ :: _ :: _ => simp at hlt
  have h := odd_composite_bound L hge3 hlen (by rw [hprod]; exact hq35)
  rw [hprod] at h
  exact h

private lemma f_eq_of_factors {n : ℕ} (L : List ℕ) (hprod : L.prod = n)
    (hprime : ∀ p ∈ L, p.Prime) : f n = L.length * L.sum := by
  have hperm : L.Perm (Nat.primeFactorsList n) :=
    Nat.primeFactorsList_unique hprod hprime
  unfold f
  rw [← hperm.length_eq, ← hperm.sum_eq]

private lemma reach_step {n m : ℕ} (h : f n = m) (hm : Reach m) : Reach n := by
  rcases hm with ⟨k, hk⟩
  exact ⟨k + 1, by simpa [Function.iterate_succ_apply, h] using hk⟩

private lemma reach_of_factors {n m : ℕ} (L : List ℕ) (hprod : L.prod = n)
    (hprime : ∀ p ∈ L, p.Prime) (hval : L.length * L.sum = m) (hm : Reach m) : Reach n :=
  reach_step (by rw [f_eq_of_factors L hprod hprime, hval]) hm

private lemma reach_le_64 {n : ℕ} (hn : n ≤ 64) : Reach n := by
  have r0 : Reach 0 := ⟨0, Or.inr (by decide)⟩
  have r27 : Reach 27 := ⟨0, Or.inr (by decide)⟩
  have r28 : Reach 28 := ⟨0, Or.inr (by decide)⟩
  have r30 : Reach 30 := ⟨0, Or.inr (by decide)⟩
  have r33 : Reach 33 := ⟨0, Or.inr (by decide)⟩
  have r1 : Reach 1 := reach_step (by unfold f; simp) r0
  have r20 : Reach 20 := reach_of_factors [2, 2, 5] rfl (by norm_num) rfl r27
  have r26 : Reach 26 := reach_of_factors [2, 13] rfl (by norm_num) rfl r30
  have r45 : Reach 45 := reach_of_factors [3, 3, 5] rfl (by norm_num) rfl r33
  have r49 : Reach 49 := reach_of_factors [7, 7] rfl (by norm_num) rfl r28
  have r21 : Reach 21 := reach_of_factors [3, 7] rfl (by norm_num) rfl r20
  have r22 : Reach 22 := reach_of_factors [2, 11] rfl (by norm_num) rfl r26
  have r25 : Reach 25 := reach_of_factors [5, 5] rfl (by norm_num) rfl r20
  have r44 : Reach 44 := reach_of_factors [2, 2, 11] rfl (by norm_num) rfl r45
  have r12 : Reach 12 := reach_of_factors [2, 2, 3] rfl (by norm_num) rfl r21
  have r40 : Reach 40 := reach_of_factors [2, 2, 2, 5] rfl (by norm_num) rfl r44
  have r54 : Reach 54 := reach_of_factors [2, 3, 3, 3] rfl (by norm_num) rfl r44
  have r57 : Reach 57 := reach_of_factors [3, 19] rfl (by norm_num) rfl r44
  have r9 : Reach 9 := reach_of_factors [3, 3] rfl (by norm_num) rfl r12
  have r36 : Reach 36 := reach_of_factors [2, 2, 3, 3] rfl (by norm_num) rfl r40
  have r51 : Reach 51 := reach_of_factors [3, 17] rfl (by norm_num) rfl r40
  have r24 : Reach 24 := reach_of_factors [2, 2, 2, 3] rfl (by norm_num) rfl r36
  have r42 : Reach 42 := reach_of_factors [2, 3, 7] rfl (by norm_num) rfl r36
  have r50 : Reach 50 := reach_of_factors [2, 5, 5] rfl (by norm_num) rfl r36
  have r52 : Reach 52 := reach_of_factors [2, 2, 13] rfl (by norm_num) rfl r51
  have r18 : Reach 18 := reach_of_factors [2, 3, 3] rfl (by norm_num) rfl r24
  have r32 : Reach 32 := reach_of_factors [2, 2, 2, 2, 2] rfl (by norm_num) rfl r50
  have r35 : Reach 35 := reach_of_factors [5, 7] rfl (by norm_num) rfl r24
  have r38 : Reach 38 := reach_of_factors [2, 19] rfl (by norm_num) rfl r42
  have r46 : Reach 46 := reach_of_factors [2, 23] rfl (by norm_num) rfl r50
  have r56 : Reach 56 := reach_of_factors [2, 2, 2, 7] rfl (by norm_num) rfl r52
  have r8 : Reach 8 := reach_of_factors [2, 2, 2] rfl (by norm_num) rfl r18
  have r14 : Reach 14 := reach_of_factors [2, 7] rfl (by norm_num) rfl r18
  have r16 : Reach 16 := reach_of_factors [2, 2, 2, 2] rfl (by norm_num) rfl r32
  have r34 : Reach 34 := reach_of_factors [2, 17] rfl (by norm_num) rfl r38
  have r39 : Reach 39 := reach_of_factors [3, 13] rfl (by norm_num) rfl r32
  have r55 : Reach 55 := reach_of_factors [5, 11] rfl (by norm_num) rfl r32
  have r4 : Reach 4 := reach_of_factors [2, 2] rfl (by norm_num) rfl r8
  have r10 : Reach 10 := reach_of_factors [2, 5] rfl (by norm_num) rfl r14
  have r15 : Reach 15 := reach_of_factors [3, 5] rfl (by norm_num) rfl r16
  have r48 : Reach 48 := reach_of_factors [2, 2, 2, 2, 3] rfl (by norm_num) rfl r55
  have r63 : Reach 63 := reach_of_factors [3, 3, 7] rfl (by norm_num) rfl r39
  have r6 : Reach 6 := reach_of_factors [2, 3] rfl (by norm_num) rfl r10
  have r60 : Reach 60 := reach_of_factors [2, 2, 3, 5] rfl (by norm_num) rfl r48
  have r66 : Reach 66 := reach_of_factors [2, 3, 11] rfl (by norm_num) rfl r48
  have r62 : Reach 62 := reach_of_factors [2, 31] rfl (by norm_num) rfl r66
  have r72 : Reach 72 := reach_of_factors [2, 2, 2, 3, 3] rfl (by norm_num) rfl r60
  have r58 : Reach 58 := reach_of_factors [2, 29] rfl (by norm_num) rfl r62
  have r64 : Reach 64 := reach_of_factors [2, 2, 2, 2, 2, 2] rfl (by norm_num) rfl r72
  interval_cases n
  all_goals first | assumption | exact ⟨0, Or.inl (by norm_num)⟩

private lemma main_aux : ∀ n : ℕ, ∃ k : ℕ, Good (f^[k] n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h64 : n ≤ 64
    · exact reach_le_64 h64
    · have hgt64 : 64 < n := by omega
      by_cases hp : n.Prime
      · exact ⟨0, Or.inl hp⟩
      · by_cases h2p : ∃ p : ℕ, p.Prime ∧ n = 2 * p
        · rcases h2p with ⟨p, hpp, rfl⟩
          have hp33 : 33 ≤ p := by omega
          have hp_odd : p % 2 = 1 := by
            have := hpp.eq_two_or_odd
            omega
          by_cases hqp : (p + 2).Prime
          · have hnot3 : ¬ (p + 4).Prime := by
              have h3p : ¬ 3 ∣ p := by
                intro hd
                have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hd
                omega
              have h3q : ¬ 3 ∣ (p + 2) := by
                intro hd
                have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp hd
                omega
              have h3pm : p % 3 ≠ 0 := fun h => h3p (Nat.dvd_of_mod_eq_zero h)
              have h3qm : (p + 2) % 3 ≠ 0 := fun h => h3q (Nat.dvd_of_mod_eq_zero h)
              have h3mod : (p + 4) % 3 = 0 := by
                have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
                rcases hcases with h | h | h <;> omega
              have h3r : 3 ∣ (p + 4) := Nat.dvd_of_mod_eq_zero h3mod
              intro hrp
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp h3r
              omega
            have hf1 : f (2 * p) = 2 * (p + 2) := f_two_mul_prime hpp
            have hf2 : f (2 * (p + 2)) = 2 * (p + 4) := f_two_mul_prime hqp
            have hf3_lt : f (2 * (p + 4)) < 2 * p := by
              have h := f_two_mul_odd_comp (q := p + 4) (by omega) (by omega) hnot3
              omega
            obtain ⟨k, hk⟩ := ih (f (2 * (p + 4))) hf3_lt
            refine ⟨k + 3, ?_⟩
            rw [Function.iterate_add_apply]
            simpa [Function.iterate_succ_apply', hf1, hf2] using hk
          · have hf1 : f (2 * p) = 2 * (p + 2) := f_two_mul_prime hpp
            have hf2_lt : f (2 * (p + 2)) < 2 * p := by
              have h := f_two_mul_odd_comp (q := p + 2) (by omega) (by omega) hqp
              omega
            obtain ⟨k, hk⟩ := ih (f (2 * (p + 2))) hf2_lt
            refine ⟨k + 2, ?_⟩
            rw [Function.iterate_add_apply]
            simpa [Function.iterate_succ_apply', hf1] using hk
        · have hlt : f n < n := f_lt_of_gt_64 hgt64 hp h2p
          obtain ⟨k, hk⟩ := ih (f n) hlt
          exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

end OMA.S_oeis_a349826_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a349826.main :=
  OMA.S_oeis_a349826_Proof.main_aux
