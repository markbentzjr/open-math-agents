import OMAStatements.S_oeis_a060305

namespace OMA.A060305Aux

open Matrix

def Q : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)

lemma F_succ_succ (t : ℕ) : F (t + 2) = F (t + 1) + F t := by
  simp only [F, Nat.fib_add_two]; push_cast; ring

lemma Q_pow (t : ℕ) : Q ^ t = !![F (t+1), F t; F t, F (t+1) - F t] := by
  induction t with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [F]
  | succ t ih =>
    rw [pow_succ, ih]
    have h2 := F_succ_succ t
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, h2]

def C (N : ℤ) (t : ℕ) : Prop := ∃ B : Matrix (Fin 2) (Fin 2) ℤ, Q ^ t = 1 + N • B

lemma C_iff (N : ℤ) (t : ℕ) : C N t ↔ N ∣ F t ∧ N ∣ F (t+1) - 1 := by
  constructor
  · rintro ⟨B, hB⟩
    rw [Q_pow] at hB
    have h01 := congrFun (congrFun hB 0) 1
    have h00 := congrFun (congrFun hB 0) 0
    simp [-zsmul_eq_mul] at h01 h00
    exact ⟨⟨B 0 1, h01⟩, ⟨B 0 0, by rw [h00]; ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨!![b, a; a, b - a], ?_⟩
    rw [Q_pow]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha] <;> linarith

lemma C_zero (N : ℤ) : C N 0 := ⟨0, by simp⟩

lemma C_add {N : ℤ} {s t : ℕ} (hs : C N s) (ht : C N t) : C N (s + t) := by
  obtain ⟨A, hA⟩ := hs
  obtain ⟨B, hB⟩ := ht
  refine ⟨A + B + N • (A * B), ?_⟩
  rw [pow_add, hA, hB]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  abel

lemma C_sub {N : ℤ} {s t : ℕ} (hs : C N s) (hst : C N (s + t)) : C N t := by
  obtain ⟨A, hA⟩ := hs
  obtain ⟨B, hB⟩ := hst
  refine ⟨B - A * Q ^ t, ?_⟩
  have h : Q ^ (s + t) = Q ^ s * Q ^ t := pow_add _ _ _
  rw [hA, hB, add_mul, one_mul, smul_mul_assoc] at h
  rw [smul_sub, show (1 : Matrix (Fin 2) (Fin 2) ℤ) + (N • B - N • (A * Q ^ t)) =
    (1 + N • B) - N • (A * Q ^ t) by abel, h]
  abel

lemma C_mul {N : ℤ} {s : ℕ} (hs : C N s) (q : ℕ) : C N (s * q) := by
  induction q with
  | zero => simpa using C_zero N
  | succ q ih => rw [Nat.mul_succ]; exact C_add ih hs

lemma C_weaken {N M : ℤ} {t : ℕ} (h : C (N * M) t) : C N t := by
  obtain ⟨B, hB⟩ := h
  exact ⟨M • B, by rw [hB, mul_smul]⟩

lemma C_exists (N : ℕ) (hN : 0 < N) : ∃ t, 0 < t ∧ C N t := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let φ := (Int.castRingHom (ZMod N)).mapMatrix (m := Fin 2)
  let Qi : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -1]
  have h1 : Q * Qi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Qi, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : Qi * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Qi, Matrix.mul_apply, Fin.sum_univ_two]
  let u : (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ :=
    ⟨φ Q, φ Qi, by rw [← map_mul, h1, map_one], by rw [← map_mul, h2, map_one]⟩
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  refine ⟨orderOf u, hfin.orderOf_pos, ?_⟩
  have hpow : φ (Q ^ orderOf u) = 1 := by
    rw [map_pow]
    have := congrArg Units.val (pow_orderOf_eq_one u)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at this
    exact this
  rw [Q_pow] at hpow
  have h01 := congrFun (congrFun hpow 0) 1
  have h00 := congrFun (congrFun hpow 0) 0
  simp [φ, -zsmul_eq_mul] at h01 h00
  rw [C_iff]
  constructor
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h01
  · have : ((F (orderOf u + 1) : ℤ) : ZMod N) = ((1 : ℤ) : ZMod N) := by simpa using h00
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this.symm |>.trans (by simp) 


lemma mem_set_iff (m : ℕ) (t : ℕ) :
    (0 < t ∧ Nat.fib t % m = 0 ∧ Nat.fib (t + 1) % m = 1 % m) ↔ (0 < t ∧ C (m : ℤ) t) := by
  rw [C_iff]
  apply and_congr_right
  intro _
  apply and_congr
  · rw [← Nat.dvd_iff_mod_eq_zero, F]; exact Int.natCast_dvd_natCast.symm
  · rw [F]
    have : Nat.fib (t + 1) % m = 1 % m ↔ Nat.ModEq m 1 (Nat.fib (t + 1)) := ⟨fun h => h.symm, fun h => h.symm⟩
    rw [this, Nat.modEq_iff_dvd]
    push_cast; rfl

lemma pisano_spec (m : ℕ) (hm : 0 < m) :
    0 < OMA.S_oeis_a060305.pisano m ∧ C (m : ℤ) (OMA.S_oeis_a060305.pisano m) ∧
      ∀ t, 0 < t → C (m : ℤ) t → OMA.S_oeis_a060305.pisano m ∣ t := by
  have hne : {k : ℕ | 0 < k ∧ Nat.fib k % m = 0 ∧ Nat.fib (k + 1) % m = 1 % m}.Nonempty := by
    obtain ⟨t, ht, hC⟩ := C_exists m hm
    exact ⟨t, (mem_set_iff m t).mpr ⟨ht, hC⟩⟩
  have hmem := Nat.sInf_mem hne
  have hmem' := (mem_set_iff m _).mp hmem
  refine ⟨hmem'.1, hmem'.2, ?_⟩
  intro t ht hC
  set T := OMA.S_oeis_a060305.pisano m with hT
  have hTpos := hmem'.1
  have hdecomp : t = T * (t / T) + t % T := (Nat.div_add_mod t T).symm
  have hr : C (m : ℤ) (t % T) := by
    have h' : C (m : ℤ) (T * (t / T) + t % T) := hdecomp ▸ hC
    exact C_sub (C_mul hmem'.2 (t / T)) h'
  by_contra hnd
  have hrpos : 0 < t % T := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hle : T ≤ t % T := Nat.sInf_le ((mem_set_iff m _).mpr ⟨hrpos, hr⟩)
  exact absurd (Nat.mod_lt t hTpos) (not_lt.mpr hle)

lemma pow_part (N : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) (i : ℕ) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ, (1 + N • A) ^ i = 1 + ((i : ℤ) * N) • A + (N ^ 2) • R := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨(i : ℤ) • (A * A) + R + N • (R * A), ?_⟩
    rw [pow_succ, hR]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    push_cast
    module

lemma geom_part (N : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ, (∑ i ∈ Finset.range n, (1 + N • A) ^ i) =
      (n : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) + (((n.choose 2 : ℕ) : ℤ) * N) • A + (N ^ 2) • R := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨R', hR'⟩ := pow_part N A n
    refine ⟨R + R', ?_⟩
    have hc : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [Finset.sum_range_succ, hR, hR', hc]
    push_cast
    module

lemma lift (p k t : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (h2 : p ≠ 2 ∨ 2 ≤ k)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : Q ^ t = 1 + ((p : ℤ) ^ k) • A) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ, Q ^ (t * p) = 1 + ((p : ℤ) ^ (k + 1)) • (A + (p : ℤ) • R) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set N : ℤ := (p : ℤ) ^ (j + 1) with hN
  obtain ⟨R', hR'⟩ := geom_part N A p
  have hg := geom_sum_mul (1 + N • A) p
  rw [hR', add_sub_cancel_left] at hg
  have hx : Q ^ (t * p) = (1 + N • A) ^ p := by rw [pow_mul, hA]
  obtain ⟨e, he⟩ : (p : ℤ) ∣ ((p.choose 2 : ℕ) : ℤ) * (p : ℤ) ^ j := by
    rcases h2 with h | h
    · have : p ∣ p.choose 2 := hp.dvd_choose_self (by norm_num) (by have := hp.two_le; omega)
      exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr this) _
    · exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
  refine ⟨e • (A * A) + ((p : ℤ) ^ (2 * j)) • (R' * A), ?_⟩
  have hxp : (1 + N • A) ^ p = 1 + ((p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      (((p.choose 2 : ℕ) : ℤ) * N) • A + N ^ 2 • R') * (N • A) := by
    rw [hg]; abel
  rw [hx, hxp]
  simp only [add_mul, smul_mul_assoc, mul_smul_comm, one_mul]
  simp only [smul_add, smul_smul]
  have hs2 : ((p.choose 2 : ℕ) : ℤ) * N * N = (p : ℤ) ^ (j + 1 + 1) * ((p : ℤ) * e) := by
    rw [hN, ← he]; ring
  have hs3 : N ^ 2 * N = (p : ℤ) ^ (j + 1 + 1) * ((p : ℤ) * (p : ℤ) ^ (2 * j)) := by
    rw [hN]; ring
  have hs1 : N * (p : ℤ) = (p : ℤ) ^ (j + 1 + 1) := by rw [hN]; ring
  rw [show N * (((p.choose 2 : ℕ) : ℤ) * N) = ((p.choose 2 : ℕ) : ℤ) * N * N by ring,
    show N * N ^ 2 = N ^ 2 * N by ring, hs2, hs3, hs1]
  abel

def ND (p : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ¬ ∃ B, A = (p : ℤ) • B

lemma ND_add {p : ℕ} {A : Matrix (Fin 2) (Fin 2) ℤ} (h : ND p A) (R : Matrix (Fin 2) (Fin 2) ℤ) :
    ND p (A + (p : ℤ) • R) := by
  rintro ⟨B, hB⟩
  exact h ⟨B - R, by rw [smul_sub, ← hB]; abel⟩

lemma notC_of {p k t : ℕ} (hp : p.Prime) {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : Q ^ t = 1 + ((p : ℤ) ^ k) • A) (hnd : ND p A) : ¬ C ((p : ℤ) ^ (k + 1)) t := by
  rintro ⟨B, hB⟩
  apply hnd
  refine ⟨B, ?_⟩
  rw [hA] at hB
  have h := add_left_cancel hB
  rw [pow_succ, mul_smul] at h
  have hne : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  exact smul_right_injective _ hne h

end OMA.A060305Aux

namespace OMA.A060305Aux

open OMA.S_oeis_a060305

lemma pisano_eq_of (m v : ℕ) (hv : 0 < v ∧ Nat.fib v % m = 0 ∧ Nat.fib (v + 1) % m = 1 % m)
    (hlt : ∀ u, 0 < u → u < v → ¬ (Nat.fib u % m = 0 ∧ Nat.fib (u + 1) % m = 1 % m)) :
    pisano m = v := by
  have hne : {k : ℕ | 0 < k ∧ Nat.fib k % m = 0 ∧ Nat.fib (k + 1) % m = 1 % m}.Nonempty := ⟨v, hv⟩
  have hle : pisano m ≤ v := Nat.sInf_le hv
  have hmem : pisano m ∈ {k : ℕ | 0 < k ∧ Nat.fib k % m = 0 ∧ Nat.fib (k + 1) % m = 1 % m} :=
    Nat.sInf_mem hne
  rcases lt_or_eq_of_le hle with h | h
  · exact absurd hmem.2 (hlt _ hmem.1 h)
  · exact h

lemma pisano_two : pisano 2 = 3 := by
  apply pisano_eq_of
  · decide
  · intro u hu hlt; interval_cases u <;> decide

lemma pisano_four : pisano 4 = 6 := by
  apply pisano_eq_of
  · decide
  · intro u hu hlt; interval_cases u <;> decide

lemma C_of_eq {p k t : ℕ} {A : Matrix (Fin 2) (Fin 2) ℤ} (h : Q ^ t = 1 + ((p : ℤ) ^ k) • A) :
    C (((p ^ k : ℕ)) : ℤ) t := ⟨A, by push_cast; exact h⟩

theorem key (p : ℕ) (hp : p.Prime) (hW : pisano (p ^ 2) ≠ pisano p) :
    ∀ k, 1 ≤ k → pisano (p ^ k) = pisano p * p ^ (k - 1) := by
  obtain ⟨hTpos, hTC, hTdvd⟩ := pisano_spec p hp.pos
  -- base data
  have base : ∃ k0, 1 ≤ k0 ∧ (p ≠ 2 ∨ 2 ≤ k0) ∧
      (∀ k, 1 ≤ k → k ≤ k0 → pisano (p ^ k) = pisano p * p ^ (k - 1)) ∧
      ∃ A, Q ^ (pisano p * p ^ (k0 - 1)) = 1 + ((p : ℤ) ^ k0) • A ∧ ND p A := by
    by_cases h2 : p = 2
    · subst h2
      refine ⟨2, by norm_num, Or.inr (le_refl _), ?_, ?_⟩
      · intro k hk1 hk2
        interval_cases k
        · simp
        · rw [show (2:ℕ) ^ 2 = 4 by norm_num, pisano_four, pisano_two]; norm_num
      · refine ⟨!![3, 2; 2, 1], ?_, ?_⟩
        · rw [pisano_two, Q_pow]
          have h7 : F 7 = 13 := by simp [F]; decide
          have h6 : F 6 = 8 := by simp [F]; decide
          norm_num [h7, h6]
          ext i j; fin_cases i <;> fin_cases j <;> simp [h7, h6, -zsmul_eq_mul] <;> norm_num
        · rintro ⟨B, hB⟩
          have := congrFun (congrFun hB 0) 0
          simp [-zsmul_eq_mul] at this
          omega
    · refine ⟨1, le_refl _, Or.inl h2, ?_, ?_⟩
      · intro k hk1 hk2
        have : k = 1 := le_antisymm hk2 hk1
        subst this; simp
      · obtain ⟨A, hA⟩ := hTC
        refine ⟨A, by simpa using hA, ?_⟩
        rintro ⟨B, hB⟩
        apply hW
        have hC2 : C (((p ^ 2 : ℕ)) : ℤ) (pisano p) := by
          refine ⟨B, ?_⟩
          rw [hA, hB, smul_smul]; push_cast; ring_nf
        obtain ⟨h2pos, h2C, h2dvd⟩ := pisano_spec (p ^ 2) (pow_pos hp.pos 2)
        have d1 : pisano (p ^ 2) ∣ pisano p := h2dvd _ hTpos hC2
        have d2 : pisano p ∣ pisano (p ^ 2) := by
          apply hTdvd _ h2pos
          apply C_weaken (M := (p : ℤ))
          have : ((p : ℤ) * p) = ((p ^ 2 : ℕ) : ℤ) := by push_cast; ring
          rw [this]; exact h2C
        exact Nat.dvd_antisymm d1 d2
  obtain ⟨k0, hk01, hk02, hbase, A0, hA0, hnd0⟩ := base
  -- propagate the structure
  have P : ∀ k, k0 ≤ k → ∃ A, Q ^ (pisano p * p ^ (k - 1)) = 1 + ((p : ℤ) ^ k) • A ∧ ND p A := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨A0, hA0, hnd0⟩
    | succ k hk ih =>
      obtain ⟨A, hA, hnd⟩ := ih
      have hk1 : 1 ≤ k := le_trans hk01 hk
      have h2' : p ≠ 2 ∨ 2 ≤ k := by rcases hk02 with h | h; exact Or.inl h; exact Or.inr (by omega)
      obtain ⟨R, hR⟩ := lift p k _ hp hk1 h2' A hA
      refine ⟨A + (p : ℤ) • R, ?_, ND_add hnd R⟩
      have : pisano p * p ^ (k + 1 - 1) = pisano p * p ^ (k - 1) * p := by
        rw [mul_assoc, ← pow_succ]; congr 2; omega
      rw [this]; exact hR
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    by_cases hkk : k + 1 ≤ k0
    · exact hbase _ (by omega) hkk
    have hk0 : k0 ≤ k := by omega
    obtain ⟨hupos, huC, hudvd⟩ := pisano_spec (p ^ (k + 1)) (pow_pos hp.pos _)
    obtain ⟨A1, hA1, _⟩ := P (k + 1) (by omega)
    have hC1 : C (((p ^ (k + 1) : ℕ)) : ℤ) (pisano p * p ^ k) := by
      have := C_of_eq hA1; simpa using this
    have hd1 : pisano (p ^ (k + 1)) ∣ pisano p * p ^ k :=
      hudvd _ (Nat.mul_pos hTpos (pow_pos hp.pos _)) hC1
    have hCk : C (((p ^ k : ℕ)) : ℤ) (pisano (p ^ (k + 1))) := by
      apply C_weaken (M := (p : ℤ))
      have : ((p ^ k : ℕ) : ℤ) * p = ((p ^ (k + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact huC
    obtain ⟨hkpos, _, hkdvd⟩ := pisano_spec (p ^ k) (pow_pos hp.pos _)
    have hd2 : pisano p * p ^ (k - 1) ∣ pisano (p ^ (k + 1)) := by
      rw [← ih]; exact hkdvd _ hupos hCk
    obtain ⟨d, hd⟩ := hd2
    have hpk : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ]; congr 1; omega
    have hpos' : 0 < pisano p * p ^ (k - 1) := Nat.mul_pos hTpos (pow_pos hp.pos _)
    have hdp : d ∣ p := by
      rw [hd, hpk, ← mul_assoc] at hd1
      exact (Nat.mul_dvd_mul_iff_left hpos').mp hd1
    rcases (Nat.dvd_prime hp).mp hdp with h1 | h1
    · exfalso
      subst h1
      obtain ⟨Ak, hAk, hndk⟩ := P k hk0
      apply notC_of hp hAk hndk
      have : C (((p ^ (k + 1) : ℕ)) : ℤ) (pisano p * p ^ (k - 1)) := by
        rw [hd, mul_one] at huC; exact huC
      simpa using this
    · subst h1
      rw [hd, show k + 1 - 1 = k by omega, hpk, mul_assoc]

end OMA.A060305Aux

open OMA.S_oeis_a060305 in
theorem OMA.solution : type_of% @OMA.S_oeis_a060305.main := by
  intro hW n k hn hk
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  exact OMA.A060305Aux.key (prime n) hp (hW _ hp) k hk

-- The statement statements/oeis-a060305.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
