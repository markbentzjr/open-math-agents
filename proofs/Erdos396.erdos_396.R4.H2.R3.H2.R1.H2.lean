import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R1
import Mathlib

namespace OMA.Fable

theorem digit_mod (x q L j : ℕ) (hj : j < L) : x % q ^ L / q ^ j % q = x / q ^ j % q := by
  have h1 : q ^ L = q ^ j * q ^ (L - j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self q (by omega))

theorem avoid_card (q : ℕ) (hq : 2 ≤ q) : ∀ L : ℕ,
    ((Finset.range (q ^ L)).filter (fun x => ∀ j < L, x / q ^ j % q ≠ q - 1)).card ≤
      (q - 1) ^ L := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    have hqL : 0 < q ^ L := Nat.pow_pos (by omega)
    calc ((Finset.range (q ^ (L + 1))).filter (fun x => ∀ j < L + 1, x / q ^ j % q ≠ q - 1)).card
        ≤ (((Finset.range (q ^ L)).filter (fun x => ∀ j < L, x / q ^ j % q ≠ q - 1)) ×ˢ
            Finset.range (q - 1)).card := by
          refine Finset.card_le_card_of_injOn (fun x => (x % q ^ L, x / q ^ L)) ?_ ?_
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
            rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
              Finset.mem_range]
            refine ⟨⟨Nat.mod_lt _ hqL, fun j hj => ?_⟩, ?_⟩
            · rw [digit_mod x q L j hj]
              exact hx.2 j (by omega)
            · have h0 : x < q ^ L * q := by
                rw [← pow_succ]
                exact hx.1
              have h1 : x / q ^ L < q := Nat.div_lt_of_lt_mul h0
              have h2 := hx.2 L (Nat.lt_succ_self L)
              rw [Nat.mod_eq_of_lt h1] at h2
              show x / q ^ L < q - 1
              omega
          · intro x _ y _ hxy
            have h1 : x % q ^ L = y % q ^ L := congrArg Prod.fst hxy
            have h2 : x / q ^ L = y / q ^ L := congrArg Prod.snd hxy
            rw [← Nat.div_add_mod x (q ^ L), ← Nat.div_add_mod y (q ^ L), h1, h2]
      _ = ((Finset.range (q ^ L)).filter (fun x => ∀ j < L, x / q ^ j % q ≠ q - 1)).card *
            (q - 1) := by rw [Finset.card_product, Finset.card_range]
      _ ≤ (q - 1) ^ L * (q - 1) := Nat.mul_le_mul_right _ ih
      _ = (q - 1) ^ (L + 1) := by rw [pow_succ]

theorem count_mod (q L N : ℕ) (S : Finset ℕ) :
    ((Finset.range N).filter (fun m => m % q ^ L ∈ S)).card ≤ (N / q ^ L + 1) * S.card := by
  have h : ((Finset.range N).filter (fun m => m % q ^ L ∈ S)).card ≤
      (Finset.range (N / q ^ L + 1) ×ˢ S).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m / q ^ L, m % q ^ L)) ?_ ?_
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hm.1)), hm.2⟩
    · intro x _ y _ hxy
      have h1 : x / q ^ L = y / q ^ L := congrArg Prod.fst hxy
      have h2 : x % q ^ L = y % q ^ L := congrArg Prod.snd hxy
      rw [← Nat.div_add_mod x (q ^ L), ← Nat.div_add_mod y (q ^ L), h1, h2]
  rw [Finset.card_product, Finset.card_range] at h
  exact h

theorem bern (a : ℕ) : ∀ L : ℕ, a ^ L * (a + L) ≤ a * (a + 1) ^ L := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    have h : (a + 1) * (a + L) = a * (a + L + 1) + L := by ring
    calc a ^ (L + 1) * (a + (L + 1)) = a ^ L * (a * (a + L + 1)) := by ring
      _ ≤ a ^ L * ((a + 1) * (a + L)) := Nat.mul_le_mul_left _ (by rw [h]; exact Nat.le_add_right _ _)
      _ = (a + 1) * (a ^ L * (a + L)) := by ring
      _ ≤ (a + 1) * (a * (a + 1) ^ L) := Nat.mul_le_mul_left _ ih
      _ = a * (a + 1) ^ (L + 1) := by ring

theorem bad_q_card (D Q q L N : ℕ) (hq2 : 2 ≤ q) (hqQ : q ≤ Q) (hL : L = 2 * D * Q * Q)
    (hN : 2 * D * Q * Q ^ L ≤ N) [DecidablePred fun m => ∀ j, m / q ^ j % q ≠ q - 1] :
    D * Q * ((Finset.range N).filter (fun m => ∀ j, m / q ^ j % q ≠ q - 1)).card ≤ N := by
  have hsub : (Finset.range N).filter (fun m => ∀ j, m / q ^ j % q ≠ q - 1) ⊆
      (Finset.range N).filter (fun m => m % q ^ L ∈
        (Finset.range (q ^ L)).filter (fun x => ∀ j < L, x / q ^ j % q ≠ q - 1)) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by omega))), fun j hj => ?_⟩⟩
    rw [digit_mod m q L j hj]
    exact hm.2 j
  have h12 : ((Finset.range N).filter (fun m => ∀ j, m / q ^ j % q ≠ q - 1)).card ≤
      (N / q ^ L + 1) * (q - 1) ^ L :=
    le_trans (le_trans (Finset.card_le_card hsub) (count_mod q L N _))
      (Nat.mul_le_mul_left _ (avoid_card q hq2 L))
  have h3 := bern (q - 1) L
  have h4 : q - 1 + 1 = q := by omega
  rw [h4] at h3
  have h5 : 2 * D * Q * (q - 1) ^ L ≤ q ^ L := by
    have h6 : Q * (2 * D * Q * (q - 1) ^ L) ≤ Q * q ^ L := by
      calc Q * (2 * D * Q * (q - 1) ^ L) = (q - 1) ^ L * L := by
            rw [hL]
            ring
        _ ≤ (q - 1) ^ L * (q - 1 + L) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        _ ≤ (q - 1) * q ^ L := h3
        _ ≤ Q * q ^ L := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left h6 (by omega)
  have h7 : (q - 1) ^ L ≤ Q ^ L := Nat.pow_le_pow_left (by omega) L
  have h8 : 2 * (D * Q * ((Finset.range N).filter (fun m => ∀ j, m / q ^ j % q ≠ q - 1)).card) ≤
      2 * N := by
    calc 2 * (D * Q * ((Finset.range N).filter (fun m => ∀ j, m / q ^ j % q ≠ q - 1)).card)
        ≤ 2 * (D * Q * ((N / q ^ L + 1) * (q - 1) ^ L)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h12)
      _ = N / q ^ L * (2 * D * Q * (q - 1) ^ L) + 2 * D * Q * (q - 1) ^ L := by ring
      _ ≤ N / q ^ L * q ^ L + 2 * D * Q * Q ^ L :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h5) (Nat.mul_le_mul_left _ h7)
      _ ≤ N + N := Nat.add_le_add (Nat.div_mul_le_self N _) hN
      _ = 2 * N := by ring
  omega

theorem digit_density (Q D : ℕ) : ∃ M : ℕ, ∀ N ≥ M, ∃ E : Finset ℕ, D * E.card ≤ N ∧
    ∀ m < N, m ∉ E → ∀ q : ℕ, 2 ≤ q → q ≤ Q → ∃ j : ℕ, m / q ^ j % q = q - 1 := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * D * Q * Q := ⟨_, rfl⟩
  refine ⟨2 * D * Q * Q ^ L, fun N hN => ?_⟩
  refine ⟨(Finset.Icc 2 Q).biUnion
    (fun q => (Finset.range N).filter (fun m => ∀ j, m / q ^ j % q ≠ q - 1)), ?_, ?_⟩
  · have hsum : Q * (D * ((Finset.Icc 2 Q).biUnion
        (fun q => (Finset.range N).filter (fun m => ∀ j, m / q ^ j % q ≠ q - 1))).card) ≤
        Q * N := by
      calc Q * (D * ((Finset.Icc 2 Q).biUnion
            (fun q => (Finset.range N).filter (fun m => ∀ j, m / q ^ j % q ≠ q - 1))).card)
          ≤ Q * (D * ∑ q ∈ Finset.Icc 2 Q,
              ((Finset.range N).filter (fun m => ∀ j, m / q ^ j % q ≠ q - 1)).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Finset.card_biUnion_le)
        _ = ∑ q ∈ Finset.Icc 2 Q,
              D * Q * ((Finset.range N).filter (fun m => ∀ j, m / q ^ j % q ≠ q - 1)).card := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun q _ => by ring)
        _ ≤ ∑ _q ∈ Finset.Icc 2 Q, N :=
            Finset.sum_le_sum (fun q hq =>
              bad_q_card D Q q L N (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2 hL hN)
        _ = (Finset.Icc 2 Q).card * N := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Q * N := Nat.mul_le_mul_right _ (by
            rw [Nat.card_Icc]
            omega)
    rcases Nat.eq_zero_or_pos Q with hQ | hQ
    · subst hQ
      simp
    · exact Nat.le_of_mul_le_mul_left hsum hQ
  · intro m hm hmE q hq2 hqQ
    by_contra hcon
    exact hmE (Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq2, hqQ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, fun j hj => hcon ⟨j, hj⟩⟩⟩)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1.H2 := by
  intro Q D
  exact OMA.Fable.digit_density Q D
