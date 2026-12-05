import OMAStatements.S_oeis_a336186
import Mathlib

open OMA.S_oeis_a336186

namespace OMA.S_oeis_a336186.Proof

private lemma two_mul_board (r c : ℕ) :
    2 * board r c = (r + c) * (r + c + 1) + 2 * r + 2 := by
  unfold board
  have heven : 2 ∣ (r + c) * (r + c + 1) := by
    rcases Nat.even_or_odd (r + c) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (r + c + 1), by rw [hk]; ring⟩
    · exact ⟨(r + c) * (k + 1), by nlinarith⟩
  have hmul : 2 * ((r + c) * (r + c + 1) / 2) = (r + c) * (r + c + 1) :=
    Nat.mul_div_cancel' heven
  omega

private lemma sum_id_Z (m : ℕ) :
    2 * (∑ c ∈ Finset.range m, (c : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith

private lemma sum_sq_Z (m : ℕ) :
    6 * (∑ c ∈ Finset.range m, (c : ℤ) ^ 2) =
      (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith

private lemma twelve_mul_squareSum (m : ℕ) :
    12 * squareSum m = 7 * m ^ 4 + 5 * m ^ 2 := by
  induction m with
  | zero => simp [squareSum]
  | succ n ih =>
    have hsplit : squareSum (n + 1) =
        squareSum n + (∑ c ∈ Finset.range n, board n c) +
        (∑ r ∈ Finset.range n, board r n) + board n n := by
      unfold squareSum
      rw [Finset.sum_range_succ]
      have hinner :
          (∑ r ∈ Finset.range n, ∑ c ∈ Finset.range (n + 1), board r c) =
          (∑ r ∈ Finset.range n, ∑ c ∈ Finset.range n, board r c) +
          ∑ r ∈ Finset.range n, board r n := by
        simp_rw [Finset.sum_range_succ]
        rw [Finset.sum_add_distrib]
      rw [hinner, Finset.sum_range_succ]
      ring
    have hZ : (12 : ℤ) * (squareSum (n + 1) : ℤ) =
        7 * ((n + 1 : ℕ) : ℤ) ^ 4 + 5 * ((n + 1 : ℕ) : ℤ) ^ 2 := by
      have ihZ : (12 : ℤ) * (squareSum n : ℤ) = 7 * (n : ℤ) ^ 4 + 5 * (n : ℤ) ^ 2 := by
        exact_mod_cast ih
      have hsplitZ : (squareSum (n + 1) : ℤ) =
          (squareSum n : ℤ) + (∑ c ∈ Finset.range n, (board n c : ℤ)) +
          (∑ r ∈ Finset.range n, (board r n : ℤ)) + (board n n : ℤ) := by
        exact_mod_cast hsplit
      have hpair : ∀ c ∈ Finset.range n,
          (2 : ℤ) * ((board n c : ℤ) + (board c n : ℤ)) =
          2 * (n : ℤ) ^ 2 + 4 * (n : ℤ) * (c : ℤ) + 2 * (c : ℤ) ^ 2 +
            4 * (n : ℤ) + 4 * (c : ℤ) + 4 := by
        intro c _
        have h1 : (2 : ℤ) * (board n c : ℤ) =
            ((n : ℤ) + (c : ℤ)) * ((n : ℤ) + (c : ℤ) + 1) + 2 * (n : ℤ) + 2 := by
          exact_mod_cast two_mul_board n c
        have h2 : (2 : ℤ) * (board c n : ℤ) =
            ((c : ℤ) + (n : ℤ)) * ((c : ℤ) + (n : ℤ) + 1) + 2 * (c : ℤ) + 2 := by
          exact_mod_cast two_mul_board c n
        linarith
      have hdiag : (2 : ℤ) * (board n n : ℤ) = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) + 2 := by
        have h := two_mul_board n n
        have hZ' : (2 : ℤ) * (board n n : ℤ) =
            ((n : ℤ) + (n : ℤ)) * ((n : ℤ) + (n : ℤ) + 1) + 2 * (n : ℤ) + 2 := by
          exact_mod_cast h
        linarith
      have hsum_pair :
          (2 : ℤ) * ((∑ c ∈ Finset.range n, (board n c : ℤ)) +
            (∑ r ∈ Finset.range n, (board r n : ℤ))) =
          ∑ c ∈ Finset.range n,
            (2 * (n : ℤ) ^ 2 + 4 * (n : ℤ) * (c : ℤ) + 2 * (c : ℤ) ^ 2 +
              4 * (n : ℤ) + 4 * (c : ℤ) + 4) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl hpair
      have hsum_eval :
          (6 : ℤ) * (∑ c ∈ Finset.range n,
            (2 * (n : ℤ) ^ 2 + 4 * (n : ℤ) * (c : ℤ) + 2 * (c : ℤ) ^ 2 +
              4 * (n : ℤ) + 4 * (c : ℤ) + 4)) =
          6 * (2 * (n : ℤ) ^ 2 + 4 * (n : ℤ) + 4) * (n : ℤ) +
          3 * (4 * (n : ℤ) + 4) * (2 * ∑ c ∈ Finset.range n, (c : ℤ)) +
          2 * (6 * ∑ c ∈ Finset.range n, (c : ℤ) ^ 2) := by
        have hrew : ∀ c ∈ Finset.range n,
            (2 * (n : ℤ) ^ 2 + 4 * (n : ℤ) * (c : ℤ) + 2 * (c : ℤ) ^ 2 +
              4 * (n : ℤ) + 4 * (c : ℤ) + 4) =
            (2 * (n : ℤ) ^ 2 + 4 * (n : ℤ) + 4) +
            (4 * (n : ℤ) + 4) * (c : ℤ) + 2 * (c : ℤ) ^ 2 := fun c _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rw [sum_id_Z n, sum_sq_Z n] at hsum_eval
      push_cast
      linarith
    exact_mod_cast hZ

private lemma isSquare_squareSum_iff {m : ℕ} (hm : 1 ≤ m) :
    IsSquare (squareSum m) ↔ ∃ y : ℕ, y ^ 2 = 21 * m ^ 2 + 15 := by
  constructor
  · rintro ⟨k, hk⟩
    have h12 : 12 * (k * k) = 7 * m ^ 4 + 5 * m ^ 2 := by
      rw [← hk]; exact twelve_mul_squareSum m
    have h36 : (6 * k) ^ 2 = m ^ 2 * (21 * m ^ 2 + 15) := by
      nlinarith
    have hdvd2 : m ^ 2 ∣ (6 * k) ^ 2 := ⟨21 * m ^ 2 + 15, h36⟩
    have hdvd : m ∣ 6 * k := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd2
    obtain ⟨y, hy⟩ := hdvd
    refine ⟨y, ?_⟩
    have hmul : m ^ 2 * y ^ 2 = m ^ 2 * (21 * m ^ 2 + 15) := by
      calc m ^ 2 * y ^ 2 = (m * y) ^ 2 := by ring
        _ = (6 * k) ^ 2 := by rw [hy]
        _ = m ^ 2 * (21 * m ^ 2 + 15) := h36
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < m ^ 2) hmul
  · rintro ⟨y, hy⟩
    have h3 : 3 ∣ y := by
      have hmod : y ^ 2 % 3 = 0 := by omega
      have hmul : (y * y) % 3 = ((y % 3) * (y % 3)) % 3 := Nat.mul_mod y y 3
      have hsq : y ^ 2 = y * y := sq y
      have hy3 : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
      rcases hy3 with h | h | h
      · exact Nat.dvd_of_mod_eq_zero h
      · rw [h] at hmul; omega
      · rw [h] at hmul; omega
    have h2 : 2 ∣ m * y := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * y, by ring⟩
      · have hy_even : 2 ∣ y := by
          have hsq : y ^ 2 = y * y := sq y
          have hmul : (y * y) % 2 = ((y % 2) * (y % 2)) % 2 := Nat.mul_mod y y 2
          have hmod0 : (y * y) % 2 = 0 := by
            have hev : 21 * (2 * t + 1) ^ 2 + 15 = 2 * (42 * t ^ 2 + 42 * t + 18) := by ring
            rw [← hsq, hy, hev]; omega
          have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
          rcases hy2 with h | h
          · exact Nat.dvd_of_mod_eq_zero h
          · rw [h] at hmul; omega
        obtain ⟨u, hu⟩ := hy_even
        exact ⟨(2 * t + 1) * u, by rw [hu]; ring⟩
    have h6 : 6 ∣ m * y := by
      have h3' : 3 ∣ m * y := dvd_mul_of_dvd_right h3 m
      exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3'
    obtain ⟨k, hk⟩ := h6
    refine ⟨k, ?_⟩
    have h12 := twelve_mul_squareSum m
    have h36 : 36 * (k * k) = 36 * squareSum m := by
      calc 36 * (k * k) = (6 * k) ^ 2 := by ring
        _ = (m * y) ^ 2 := by rw [hk]
        _ = m ^ 2 * y ^ 2 := by ring
        _ = m ^ 2 * (21 * m ^ 2 + 15) := by rw [hy]
        _ = 3 * (7 * m ^ 4 + 5 * m ^ 2) := by ring
        _ = 3 * (12 * squareSum m) := by rw [← h12]
        _ = 36 * squareSum m := by ring
    exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 36) h36).symm

/-- Pell orbit sequence generating all positive solutions `(y_k, m_k)` to `y^2 - 21 * m^2 = 15`. -/
private def solPair : ℕ → ℕ × ℕ
  | 0 => (6, 1)
  | 1 => (78, 17)
  | k + 2 =>
    let p := solPair k
    (55 * p.1 + 252 * p.2, 12 * p.1 + 55 * p.2)

private lemma solPair_eq (k : ℕ) :
    (solPair k).1 ^ 2 = 21 * (solPair k).2 ^ 2 + 15 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | r + 2 =>
      have hr := ih r (by omega)
      simp only [solPair]
      nlinarith

private lemma solPair_pos (k : ℕ) : 1 ≤ (solPair k).2 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | r + 2 =>
      have hr := ih r (by omega)
      simp only [solPair]
      omega

private lemma solPair_strictMono :
    ∀ k : ℕ, (solPair k).1 < (solPair (k + 1)).1 ∧ (solPair k).2 < (solPair (k + 1)).2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | r + 2 =>
      have hr := ih r (by omega)
      simp only [solPair]
      constructor <;> omega

private lemma solPair_snd_strictMono : StrictMono (fun k => (solPair k).2) :=
  strictMono_nat_of_lt_succ fun k => (solPair_strictMono k).2

private lemma solPair_rec (k : ℕ) :
    ((solPair (k + 4)).2 : ℤ) = 110 * ((solPair (k + 2)).2 : ℤ) - ((solPair k).2 : ℤ) := by
  have h1 : solPair (k + 2) =
      (55 * (solPair k).1 + 252 * (solPair k).2, 12 * (solPair k).1 + 55 * (solPair k).2) := rfl
  have h2 : solPair (k + 4) =
      (55 * (solPair (k + 2)).1 + 252 * (solPair (k + 2)).2,
       12 * (solPair (k + 2)).1 + 55 * (solPair (k + 2)).2) := rfl
  rw [h2, h1]
  push_cast
  ring

private lemma small_solutions (m : ℕ) (hm1 : 1 ≤ m) (hm46 : m ≤ 46)
    (hsol : ∃ y : ℕ, y ^ 2 = 21 * m ^ 2 + 15) : m = 1 ∨ m = 17 := by
  have hcheck : ∀ n ∈ Finset.Icc 1 46,
      (∃ y ∈ Finset.Icc (45 * n / 10) (46 * n / 10 + 4), y ^ 2 = 21 * n ^ 2 + 15) →
      n = 1 ∨ n = 17 := by
    decide
  obtain ⟨y, hy⟩ := hsol
  have hlo : 45 * m / 10 ≤ y := by
    have h1 : 10 * (45 * m / 10) ≤ 45 * m := Nat.mul_div_le (45 * m) 10
    nlinarith
  have hhi : y ≤ 46 * m / 10 + 4 := by
    have h1 : 46 * m < 10 * (46 * m / 10 + 1) := by omega
    nlinarith
  exact hcheck m (Finset.mem_Icc.mpr ⟨hm1, hm46⟩) ⟨y, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hy⟩

private lemma exists_solPair_of_eq :
    ∀ m : ℕ, 1 ≤ m → (∃ y : ℕ, y ^ 2 = 21 * m ^ 2 + 15) → ∃ k : ℕ, (solPair k).2 = m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 hsol
    by_cases hle : m ≤ 46
    · rcases small_solutions m hm1 hle hsol with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · obtain ⟨y, hy⟩ := hsol
      have hm47 : 47 ≤ m := by omega
      have h12y_lt : 12 * y < 55 * m := by nlinarith
      have h252m_lt : 252 * m < 55 * y := by nlinarith
      have h54m_lt : 54 * m < 12 * y := by nlinarith
      set y' := 55 * y - 252 * m
      set m' := 55 * m - 12 * y
      have hm'_pos : 1 ≤ m' := by omega
      have hm'_lt : m' < m := by omega
      have hy'_eq : y' ^ 2 = 21 * m' ^ 2 + 15 := by
        have hyZ : (y : ℤ) ^ 2 = 21 * (m : ℤ) ^ 2 + 15 := by exact_mod_cast hy
        have hy'Z : (y' : ℤ) = 55 * (y : ℤ) - 252 * (m : ℤ) := by omega
        have hm'Z : (m' : ℤ) = 55 * (m : ℤ) - 12 * (y : ℤ) := by omega
        have heqZ : (y' : ℤ) ^ 2 = 21 * (m' : ℤ) ^ 2 + 15 := by
          rw [hy'Z, hm'Z]; linear_combination hyZ
        exact_mod_cast heqZ
      obtain ⟨k, hk⟩ := ih m' hm'_lt hm'_pos ⟨y', hy'_eq⟩
      have hyk_eq : (solPair k).1 = y' := by
        have h1 := solPair_eq k
        rw [hk] at h1
        have hsq : (solPair k).1 ^ 2 = y' ^ 2 := by rw [h1, hy'_eq]
        nlinarith
      refine ⟨k + 2, ?_⟩
      change 12 * (solPair k).1 + 55 * (solPair k).2 = m
      rw [hyk_eq, hk]
      omega

private lemma a_succ_eq_solPair (k : ℕ) : a (k + 1) = (solPair k).2 := by
  unfold a
  set P : ℕ → Prop := fun m => 1 ≤ m ∧ IsSquare (squareSum m)
  have hmem : ∀ j : ℕ, P (solPair j).2 := fun j =>
    ⟨solPair_pos j, (isSquare_squareSum_iff (solPair_pos j)).mpr ⟨(solPair j).1, solPair_eq j⟩⟩
  have hrange : ∀ m : ℕ, P m ↔ ∃ j : ℕ, (solPair j).2 = m := by
    intro m
    constructor
    · rintro ⟨hm1, hsq⟩
      exact exists_solPair_of_eq m hm1 ((isSquare_squareSum_iff hm1).mp hsq)
    · rintro ⟨j, rfl⟩
      exact hmem j
  have hinf : (Set.ofPred P).Infinite := by
    have hsub : Set.range (fun j => (solPair j).2) ⊆ Set.ofPred P := by
      rintro m ⟨j, rfl⟩; exact hmem j
    exact (Set.infinite_range_of_injective solPair_snd_strictMono.injective).mono hsub
  have hcount : ∀ n : ℕ, Nat.nth P n = (solPair n).2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hnth_mem : P (Nat.nth P n) := Nat.nth_mem_of_infinite hinf n
      obtain ⟨j, hj⟩ := (hrange (Nat.nth P n)).mp hnth_mem
      have hle_j : n ≤ j := by
        by_contra hlt
        push Not at hlt
        have hlt_nth : Nat.nth P j < Nat.nth P n := Nat.nth_strictMono hinf hlt
        rw [ih j hlt, hj] at hlt_nth
        exact lt_irrefl _ hlt_nth
      have hj_le : j ≤ n := by
        by_contra hgt
        push Not at hgt
        have hlt_sol : (solPair n).2 < (solPair j).2 := solPair_snd_strictMono hgt
        rw [hj] at hlt_sol
        have hex : ∃ i < n, Nat.nth P i = (solPair n).2 := by
          have hmem_n : P (solPair n).2 := hmem n
          have hcount_lt : Nat.count P (solPair n).2 < n := by
            by_contra hge
            push Not at hge
            have hle_n : Nat.nth P n ≤ Nat.nth P (Nat.count P (solPair n).2) :=
              (Nat.nth_strictMono hinf).monotone hge
            rw [Nat.nth_count hmem_n] at hle_n
            omega
          exact ⟨Nat.count P (solPair n).2, hcount_lt, Nat.nth_count hmem_n⟩
        obtain ⟨i, hi, heqi⟩ := hex
        rw [ih i hi] at heqi
        have := solPair_snd_strictMono.injective heqi
        omega
      have hjn : j = n := le_antisymm hj_le hle_j
      rw [← hj, hjn]
  exact hcount k

private lemma recurrence :
    ∀ n : ℕ, 4 < n → (a n : ℤ) = 110 * (a (n - 2) : ℤ) - (a (n - 4) : ℤ) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h1 : k + 5 - 2 = k + 3 := by omega
  have h2 : k + 5 - 4 = k + 1 := by omega
  rw [h1, h2, a_succ_eq_solPair (k + 4), a_succ_eq_solPair (k + 2), a_succ_eq_solPair k]
  exact solPair_rec k

private lemma gf_identity :
    (1 - 110 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
      PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.X * (1 + PowerSeries.X) * (1 + 16 * PowerSeries.X + PowerSeries.X ^ 2) := by
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = 1 := a_succ_eq_solPair 0
  have ha2 : a 2 = 17 := a_succ_eq_solPair 1
  have ha3 : a 3 = 127 := a_succ_eq_solPair 2
  have ha4 : a 4 = 1871 := a_succ_eq_solPair 3
  set F : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have hcoeff_F : ∀ n, PowerSeries.coeff n F = (a n : ℤ) := fun n => PowerSeries.coeff_mk n _
  have hcoeff_X2 : ∀ n, PowerSeries.coeff n (PowerSeries.X ^ 2 * F) =
      if 2 ≤ n then (a (n - 2) : ℤ) else 0 := by
    intro n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · exact hcoeff_F (n - 2)
    · rfl
  have hcoeff_X4 : ∀ n, PowerSeries.coeff n (PowerSeries.X ^ 4 * F) =
      if 4 ≤ n then (a (n - 4) : ℤ) else 0 := by
    intro n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · exact hcoeff_F (n - 4)
    · rfl
  have hlhs : (1 - 110 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * F =
      F - (110 : ℤ) • (PowerSeries.X ^ 2 * F) + PowerSeries.X ^ 4 * F := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have hrhs : (PowerSeries.X * (1 + PowerSeries.X) *
      (1 + 16 * PowerSeries.X + PowerSeries.X ^ 2) : PowerSeries ℤ) =
      PowerSeries.X + 17 * PowerSeries.X ^ 2 + 17 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
    ring
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_sub, map_zsmul, hcoeff_F, hcoeff_X2, hcoeff_X4,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  simp only [zsmul_eq_mul]
  have hmul17_2 : PowerSeries.coeff n (17 * PowerSeries.X ^ 2 : PowerSeries ℤ) =
      if n = 2 then 17 else 0 := by
    rw [show (17 * PowerSeries.X ^ 2 : PowerSeries ℤ) = (17 : ℤ) • PowerSeries.X ^ 2 by
      rw [zsmul_eq_mul]; push_cast; rfl, map_zsmul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  have hmul17_3 : PowerSeries.coeff n (17 * PowerSeries.X ^ 3 : PowerSeries ℤ) =
      if n = 3 then 17 else 0 := by
    rw [show (17 * PowerSeries.X ^ 3 : PowerSeries ℤ) = (17 : ℤ) • PowerSeries.X ^ 3 by
      rw [zsmul_eq_mul]; push_cast; rfl, map_zsmul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  rw [hmul17_2, hmul17_3]
  match n with
  | 0 => simp [ha0]
  | 1 => simp [ha1]
  | 2 => simp [ha2, ha0]
  | 3 => simp [ha3, ha1]
  | 4 => simp [ha4, ha2, ha0]
  | k + 5 =>
    have hrec := recurrence (k + 5) (by omega)
    have hge2 : 2 ≤ k + 5 := by omega
    have hge4 : 4 ≤ k + 5 := by omega
    simp only [hge2, hge4, ↓reduceIte]
    have hn1 : k + 5 ≠ 1 := by omega
    have hn2 : k + 5 ≠ 2 := by omega
    have hn3 : k + 5 ≠ 3 := by omega
    have hn4 : k + 5 ≠ 4 := by omega
    simp only [hn1, hn2, hn3, hn4, ↓reduceIte, Int.cast_ofNat]
    linarith

end OMA.S_oeis_a336186.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a336186.main :=
  ⟨OMA.S_oeis_a336186.Proof.recurrence, OMA.S_oeis_a336186.Proof.gf_identity⟩
