import OMAStatements.S_oeis_a307616
import Mathlib

namespace OMA.A307616Disproof

open OMA.S_oeis_a307616

/-- Explicit list of `1` and all prime powers `≤ 77`. -/
private def ppList77 : List ℕ :=
  [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32,
   37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73]

private lemma prime_pow_of_prime {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    isPrimePowerOrOne (p ^ e) :=
  Or.inr ⟨p, e, hp.prime, by omega, rfl⟩

private lemma isPPOrOne_of_mem_ppList77 {x : ℕ} (hx : x ∈ ppList77) :
    isPrimePowerOrOne x := by
  simp only [ppList77, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact prime_pow_of_prime (p := 2) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 3) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 2) (e := 2) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 5) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 7) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 2) (e := 3) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 3) (e := 2) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 11) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 13) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 2) (e := 4) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 17) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 19) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 23) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 5) (e := 2) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 3) (e := 3) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 29) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 31) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 2) (e := 5) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 37) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 41) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 43) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 47) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 7) (e := 2) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 53) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 59) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 61) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 2) (e := 6) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 67) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 71) (e := 1) (by norm_num) (by omega)
  · exact prime_pow_of_prime (p := 73) (e := 1) (by norm_num) (by omega)

/-- `gcd (a * b) k = gcd a k * gcd b k` whenever `Nat.Coprime a b`. -/
private lemma gcd_mul_of_coprime {a b k : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd (a * b) k = Nat.gcd a k * Nat.gcd b k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := (Nat.coprime_zero_left b).mp hcop
    subst hb1; simp
  apply Nat.dvd_antisymm
  · set g := Nat.gcd (a * b) k
    set g1 := Nat.gcd g a
    have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right g (Nat.pos_of_ne_zero ha0)
    have hg1_ne : g1 ≠ 0 := ne_of_gt hg1_pos
    obtain ⟨r, hr⟩ := Nat.gcd_dvd_left g a
    have hr' : g = g1 * r := hr
    have hg1_dvd_a : g1 ∣ a := Nat.gcd_dvd_right g a
    have hg1_dvd_k : g1 ∣ k := (Nat.gcd_dvd_left g a).trans (Nat.gcd_dvd_right (a * b) k)
    have hg1_dvd_gak : g1 ∣ Nat.gcd a k := Nat.dvd_gcd hg1_dvd_a hg1_dvd_k
    have hr_dvd_k : r ∣ k := (dvd_mul_left r g1).trans (hr' ▸ Nat.gcd_dvd_right (a * b) k)
    have hr_dvd_b : r ∣ b := by
      have hg_dvd_ab : g ∣ a * b := Nat.gcd_dvd_left (a * b) k
      obtain ⟨q, hq⟩ := hg1_dvd_a
      have hcop_rq : Nat.Coprime r q := by
        have hgcd : Nat.gcd (g1 * r) (g1 * q) = g1 := by rw [← hr', ← hq]
        rw [Nat.gcd_mul_left] at hgcd
        exact Nat.eq_of_mul_eq_mul_left hg1_pos (hgcd.trans (mul_one g1).symm)
      have hr_dvd_qb : r ∣ q * b := by
        rcases hg_dvd_ab with ⟨t, ht⟩
        rw [hr', hq] at ht
        have hmul : g1 * (q * b) = g1 * (r * t) := by linarith
        exact ⟨t, mul_left_cancel₀ hg1_ne hmul⟩
      exact hcop_rq.dvd_of_dvd_mul_left hr_dvd_qb
    have hr_dvd_gbk : r ∣ Nat.gcd b k := Nat.dvd_gcd hr_dvd_b hr_dvd_k
    rw [hr']
    exact mul_dvd_mul hg1_dvd_gak hr_dvd_gbk
  · have hcop_g : Nat.Coprime (Nat.gcd a k) (Nat.gcd b k) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_left a k)).coprime_dvd_right (Nat.gcd_dvd_left b k)
    exact Nat.dvd_gcd (mul_dvd_mul (Nat.gcd_dvd_left a k) (Nat.gcd_dvd_left b k))
      (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a k) (Nat.gcd_dvd_right b k))

/-- Necessary condition for `validA307616 n k`: if `a * b ≤ n` with `2 ≤ a, b` and `Nat.Coprime a b`,
then `a ∣ k ∨ b ∣ k`. -/
private lemma dvd_or_dvd_of_valid {n k a b : ℕ} (hv : validA307616 n k)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (hle : a * b ≤ n) :
    a ∣ k ∨ b ∣ k := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hna, hnb⟩
  have h1 : 1 ≤ a * b := by nlinarith
  have hpp := hv.2 (a * b) h1 hle
  have hga_lt : Nat.gcd a k < a := by
    have hle' := Nat.gcd_le_left k (by omega : 0 < a)
    by_contra hge
    have heq : Nat.gcd a k = a := by omega
    exact hna (heq ▸ Nat.gcd_dvd_right a k)
  have hgb_lt : Nat.gcd b k < b := by
    have hle' := Nat.gcd_le_left k (by omega : 0 < b)
    by_contra hge
    have heq : Nat.gcd b k = b := by omega
    exact hnb (heq ▸ Nat.gcd_dvd_right b k)
  have hga_pos : 0 < Nat.gcd a k := Nat.gcd_pos_of_pos_left k (by omega)
  have hgb_pos : 0 < Nat.gcd b k := Nat.gcd_pos_of_pos_left k (by omega)
  obtain ⟨qa, hqa⟩ := Nat.gcd_dvd_left a k
  obtain ⟨qb, hqb⟩ := Nat.gcd_dvd_left b k
  have hdiv_a_eq : a / Nat.gcd a k = qa := Nat.div_eq_of_eq_mul_right hga_pos hqa
  have hdiv_b_eq : b / Nat.gcd b k = qb := Nat.div_eq_of_eq_mul_right hgb_pos hqb
  have hqa2 : 2 ≤ qa := by
    by_contra hlt
    have : qa = 0 ∨ qa = 1 := by omega
    rcases this with rfl | rfl <;> nlinarith
  have hqb2 : 2 ≤ qb := by
    by_contra hlt
    have : qb = 0 ∨ qb = 1 := by omega
    rcases this with rfl | rfl <;> nlinarith
  have hprod_eq : a * b / Nat.gcd (a * b) k = qa * qb := by
    rw [gcd_mul_of_coprime hcop]
    apply Nat.div_eq_of_eq_mul_right (Nat.mul_pos hga_pos hgb_pos)
    calc a * b = (Nat.gcd a k * qa) * (Nat.gcd b k * qb) := by rw [← hqa, ← hqb]
      _ = Nat.gcd a k * Nat.gcd b k * (qa * qb) := by ring
  have hcop_q : Nat.Coprime qa qb :=
    (hcop.coprime_dvd_left ⟨Nat.gcd a k, by rw [mul_comm, ← hqa]⟩).coprime_dvd_right
      ⟨Nat.gcd b k, by rw [mul_comm, ← hqb]⟩
  rw [hprod_eq] at hpp
  rcases hpp with h1' | hpp'
  · nlinarith
  · rw [isPrimePow_nat_iff] at hpp'
    rcases hpp' with ⟨p, e, hp, he, hpe⟩
    have hp1 : p ∣ qa := by
      have hqa_dvd : qa ∣ p ^ e := ⟨qb, hpe⟩
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hqa_dvd
      cases r with
      | zero => rw [pow_zero] at hr; omega
      | succ r' => rw [hr]; exact dvd_pow_self p (by omega)
    have hp2 : p ∣ qb := by
      have hqb_dvd : qb ∣ p ^ e := ⟨qa, by rw [mul_comm, ← hpe]⟩
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hqb_dvd
      cases r with
      | zero => rw [pow_zero] at hr; omega
      | succ r' => rw [hr]; exact dvd_pow_self p (by omega)
    have hp_dvd1 : p ∣ 1 := by
      have h := Nat.dvd_gcd hp1 hp2
      rwa [hcop_q.gcd_eq_one] at h
    exact hp.not_dvd_one hp_dvd1

/-- Helper: `a ∣ k` implies `a ≤ k` when `1 ≤ k`. -/
private lemma le_of_dvd_pos {a k : ℕ} (hk : 1 ≤ k) (h : a ∣ k) : a ≤ k :=
  Nat.le_of_dvd (by omega) h

private lemma dvd_mul3 {a b c k : ℕ} (ha : a ∣ k) (hb : b ∣ k) (hc : c ∣ k)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) :
    a * b * c ∣ k :=
  (hab.mul_dvd_of_dvd_of_dvd ha hb).trans (dvd_refl _) |> fun _ =>
    (hac.mul_left hbc).mul_dvd_of_dvd_of_dvd (hab.mul_dvd_of_dvd_of_dvd ha hb) hc

private lemma dvd_mul4 {a b c d k : ℕ} (ha : a ∣ k) (hb : b ∣ k) (hc : c ∣ k) (hd : d ∣ k)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (had : Nat.Coprime a d) (hbd : Nat.Coprime b d) (hcd : Nat.Coprime c d) :
    a * b * c * d ∣ k :=
  ((had.mul_left hbd).mul_left hcd).mul_dvd_of_dvd_of_dvd (dvd_mul3 ha hb hc hab hac hbc) hd

/-- Pure elementary lower bound: `validA307616 76 k → 360 ≤ k` (and if `¬(8∣k ∧ 3∣k ∧ 5∣k)` then `1260 ≤ k`). -/
private lemma valid76_structure {k : ℕ} (hv : validA307616 76 k) :
    (8 ∣ k ∧ 3 ∣ k ∧ 5 ∣ k ∧ (9 ∣ k ∨ 7 ∣ k)) ∨ 1260 ≤ k := by
  have hk1 : 1 ≤ k := hv.1
  by_cases h4 : 4 ∣ k
  · by_cases h3 : 3 ∣ k
    · by_cases h5 : 5 ∣ k
      · by_cases h8 : 8 ∣ k
        · left
          refine ⟨h8, h3, h5, dvd_or_dvd_of_valid hv (by omega) (by omega) (by norm_num) (by omega)⟩
        · right
          have h7 : 7 ∣ k := (dvd_or_dvd_of_valid hv (a := 8) (b := 7) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h8
          have h9 : 9 ∣ k := (dvd_or_dvd_of_valid hv (a := 8) (b := 9) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h8
          have hdvd : 4 * 9 * 5 * 7 ∣ k :=
            dvd_mul4 h4 h9 h5 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          exact le_trans (by norm_num) (le_of_dvd_pos hk1 hdvd)
      · right
        have h8 : 8 ∣ k := (dvd_or_dvd_of_valid hv (a := 5) (b := 8) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h5
        have h9 : 9 ∣ k := (dvd_or_dvd_of_valid hv (a := 5) (b := 9) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h5
        have h7 : 7 ∣ k := (dvd_or_dvd_of_valid hv (a := 5) (b := 7) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h5
        have h11 : 11 ∣ k := (dvd_or_dvd_of_valid hv (a := 5) (b := 11) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h5
        have hdvd : 8 * 9 * 7 * 11 ∣ k :=
          dvd_mul4 h8 h9 h7 h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        exact le_trans (by norm_num) (le_of_dvd_pos hk1 hdvd)
    · right
      have h11 : 11 ∣ k := (dvd_or_dvd_of_valid hv (a := 3) (b := 11) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h3
      have h13 : 13 ∣ k := (dvd_or_dvd_of_valid hv (a := 3) (b := 13) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h3
      have h17 : 17 ∣ k := (dvd_or_dvd_of_valid hv (a := 3) (b := 17) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h3
      have hdvd : 11 * 13 * 17 ∣ k :=
        dvd_mul3 h11 h13 h17 (by norm_num) (by norm_num) (by norm_num)
      exact le_trans (by norm_num) (le_of_dvd_pos hk1 hdvd)
  · right
    have h11 : 11 ∣ k := (dvd_or_dvd_of_valid hv (a := 4) (b := 11) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h4
    have h13 : 13 ∣ k := (dvd_or_dvd_of_valid hv (a := 4) (b := 13) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h4
    have h17 : 17 ∣ k := (dvd_or_dvd_of_valid hv (a := 4) (b := 17) (by omega) (by omega) (by norm_num) (by omega)).resolve_left h4
    have hdvd : 11 * 13 * 17 ∣ k :=
      dvd_mul3 h11 h13 h17 (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (by norm_num) (le_of_dvd_pos hk1 hdvd)

private lemma valid76_ge_360 {k : ℕ} (hv : validA307616 76 k) : 360 ≤ k := by
  rcases valid76_structure hv with ⟨h8, h3, h5, h9 | h7⟩ | hge
  · have hdvd : 8 * 9 * 5 ∣ k :=
      dvd_mul3 h8 h9 h5 (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (by norm_num) (le_of_dvd_pos hv.1 hdvd)
  · have hdvd : 8 * 3 * 5 * 7 ∣ k :=
      dvd_mul4 h8 h3 h5 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (by norm_num) (le_of_dvd_pos hv.1 hdvd)
  · omega

private lemma valid77_ge_840 {k : ℕ} (hv : validA307616 77 k) : 840 ≤ k := by
  have hv76 : validA307616 76 k := ⟨hv.1, fun i hi1 hi76 => hv.2 i hi1 (by omega)⟩
  rcases valid76_structure hv76 with ⟨h8, h3, h5, _⟩ | hge
  · rcases dvd_or_dvd_of_valid hv (a := 7) (b := 11) (by omega) (by omega) (by norm_num) (by omega) with h7 | h11
    · have hdvd : 8 * 3 * 5 * 7 ∣ k :=
        dvd_mul4 h8 h3 h5 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact le_trans (by norm_num) (le_of_dvd_pos hv.1 hdvd)
    · have hdvd : 8 * 3 * 5 * 11 ∣ k :=
        dvd_mul4 h8 h3 h5 h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact le_trans (by norm_num) (le_of_dvd_pos hv.1 hdvd)
  · omega

private lemma valid_76_360 : validA307616 76 360 := by
  refine ⟨by omega, fun i hi1 hi76 => ?_⟩
  have hchk : ∀ j : Fin 77, 1 ≤ j.1 → (j.1 / Nat.gcd j.1 360) ∈ ppList77 := by decide
  exact isPPOrOne_of_mem_ppList77 (hchk ⟨i, by omega⟩ hi1)

private lemma valid_77_840 : validA307616 77 840 := by
  refine ⟨by omega, fun i hi1 hi77 => ?_⟩
  have hchk : ∀ j : Fin 78, 1 ≤ j.1 → (j.1 / Nat.gcd j.1 840) ∈ ppList77 := by decide
  exact isPPOrOne_of_mem_ppList77 (hchk ⟨i, by omega⟩ hi1)

private lemma a307616_76 : a307616 76 = 360 := by
  classical
  unfold a307616
  apply le_antisymm
  · exact Nat.find_min' _ valid_76_360
  · exact valid76_ge_360 (Nat.find_spec _)

private lemma a307616_77 : a307616 77 = 840 := by
  classical
  unfold a307616
  apply le_antisymm
  · exact Nat.find_min' _ valid_77_840
  · exact valid77_ge_840 (Nat.find_spec _)

theorem refute :
    ¬ (∀ n : ℕ, 20 ≤ n →
        a307616 n = a307616 (n - 1) * a284600 (a307616 (n - 1) / Nat.gcd (a307616 (n - 1)) n)) := by
  intro h
  have h77 := h 77 (by omega)
  rw [show (77 - 1 : ℕ) = 76 by rfl, a307616_76, a307616_77] at h77
  have hdvd : 360 ∣ 840 := ⟨_, h77⟩
  norm_num at hdvd

end OMA.A307616Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a307616.main) :=
  OMA.A307616Disproof.refute
