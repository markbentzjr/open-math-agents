import OMAStatements.S_mo_418640

namespace RankConstruction
open Finset

noncomputable def tail {n : ℕ} (h : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k ∈ Ici i, h k

noncomputable def value {m : ℕ} (h : Fin (m+1) → ℝ) (i : Fin (m+1)) : ℝ :=
  tail h i + ((m : ℝ) - i.val) * h i

theorem tail_split {n : ℕ} (h : Fin n → ℝ) {i j : Fin n} (hij : i ≤ j) :
    tail h i = (∑ k ∈ Ico i j, h k) + tail h j := by
  have he : Ici i = Ico i j ∪ Ici j := by
    ext k
    simp only [mem_Ici, mem_union, mem_Ico]
    exact ⟨fun hk => (lt_or_ge k j).elim (fun e => Or.inl ⟨hk,e⟩) Or.inr,
      fun e => e.elim And.left (le_trans hij)⟩
  have hd : Disjoint (Ico i j) (Ici j) :=
    disjoint_left.mpr fun _ hk hk' => (not_lt_of_ge (mem_Ici.mp hk')) (mem_Ico.mp hk).2
  unfold tail
  rw [he, sum_union hd]

theorem tail_step {m : ℕ} (h : Fin (m+1) → ℝ) (i : Fin m) :
    tail h i.castSucc = h i.castSucc + tail h i.succ := by
  rw [tail_split h (show i.castSucc ≤ i.succ from Fin.castSucc_lt_succ.le)]
  have he : Ico i.castSucc i.succ = {i.castSucc} := by
    ext k
    simp only [mem_Ico, mem_singleton]
    change (i.val ≤ k.val ∧ k.val < i.val + 1) ↔ _
    constructor
    · intro hh
      apply Fin.ext
      change k.val = i.val
      omega
    · rintro rfl
      simp
  rw [he, sum_singleton]

theorem tail_value {m : ℕ} (h : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    tail (value h) i = ((m : ℝ) + 1 - i.val) * tail h i := by
  induction i using Fin.reverseInduction with
  | last =>
    have he : Ici (Fin.last m) = {Fin.last m} := by
      ext k
      simp only [mem_Ici, mem_singleton]
      exact ⟨fun hl => le_antisymm (Fin.le_last k) hl, fun e => e.ge⟩
    simp [value, tail, he]
  | cast i ih =>
    rw [tail_step (value h), ih]
    unfold value
    rw [tail_step h]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring

end RankConstruction
open Finset RankConstruction

theorem OMA.solution : type_of% @OMA.S_mo_418640.main := by
  intro m σ avoid lastRank
  let B : ℝ := 2 * (m : ℝ) + 3
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let h (i : Fin (m+1)) : ℝ := B ^ (σ i).val
  have hp (i) : 0 < h i := pow_pos hBpos _
  have hm (i : Fin (m+1)) : (i.val : ℝ) ≤ m := by
    exact_mod_cast (Fin.le_last i : i.val ≤ m)
  have fast {i j} (e : σ i < σ j) : h i * B ≤ h j := by
    simpa only [h, pow_succ] using
      (pow_le_pow_right₀ hB (show (σ i).val + 1 ≤ (σ j).val from e))
  have eligible (i) : tail h i ≤ value h i := by
    unfold value
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hm i)) (hp i).le)
  have below {i j : Fin (m+1)} (ij : i < j) (r : σ j < σ i) :
      value h j < tail h i := by
    have hiMem : i ∈ Ico i j := mem_Ico.mpr ⟨le_rfl,ij⟩
    have hsum := single_le_sum (f := h) (fun x _ => (hp x).le) hiMem
    have hmul := mul_lt_mul_of_pos_right
      (show (m : ℝ) - j.val < B by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j.val]) (hp j)
    rw [tail_split h ij.le]
    unfold value
    linarith [fast r, mul_comm (h j) B]
  have rising {i j : Fin (m+1)} (ij : i < j) (r : σ i < σ j) :
      value h i < value h j := by
    have jlt : j.val < m := by
      by_contra! e
      have eql : j = Fin.last m := Fin.ext (le_antisymm (Fin.le_last j) e)
      rw [eql, lastRank] at r
      exact (not_lt_of_ge (Fin.zero_le _)) r
    have ht : 1 ≤ (m : ℝ) - j.val := by
      have : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast jlt
      linarith
    let z := h j / B
    have hz : 0 < z := div_pos (hp j) hBpos
    have hzp : B*z = h j := by dsimp only [z]; field_simp [hBpos.ne']
    have small {k} (rk : σ k < σ j) : h k ≤ z :=
      (le_div_iff₀ hBpos).mpr (fast rk)
    have block (k) (hk : k ∈ Ico i j) : h k ≤ z := by
      obtain ⟨ik,kj⟩ := mem_Ico.mp hk
      apply small
      rcases eq_or_lt_of_le ik with e | e
      · simpa [← e] using r
      · by_contra! large
        have neq : σ j ≠ σ k := σ.injective.ne kj.ne'
        exact avoid i k j e kj ⟨r,lt_of_le_of_ne large neq⟩
    have hsum := sum_le_card_nsmul (Ico i j) h z block
    rw [nsmul_eq_mul] at hsum
    have hc : ((Ico i j).card : ℝ) ≤ (m : ℝ)+1 := by
      exact_mod_cast (show (Ico i j).card ≤ m+1 by simpa using (card_le_univ (Ico i j)))
    have bound := hsum.trans (mul_le_mul_of_nonneg_right hc hz.le)
    have xi := mul_le_mul_of_nonneg_left (small r) (sub_nonneg.mpr (hm i))
    have xi' := mul_le_mul_of_nonneg_right
      (show (m : ℝ)-i.val ≤ m by simp) hz.le
    have gap := mul_lt_mul_of_pos_right
      (show 2*(m : ℝ)+1 < B by dsimp [B]; linarith) hz
    have xj := mul_le_mul_of_nonneg_right ht (hp j).le
    unfold value
    rw [tail_split h ij.le]
    linarith
  let a (k : Fin (m+1)) := value h (σ.symm k)
  have ordered {i j} (r : σ i < σ j) : value h i < value h j := by
    rcases lt_trichotomy i j with e | e | e
    · exact rising e r
    · subst j; exact (lt_irrefl _ r).elim
    · exact (below e r).trans_le (eligible _)
  have mono : StrictMono a := by
    intro p q pq
    apply ordered
    simpa using pq
  refine ⟨a,mono,?_⟩
  intro i
  dsimp only
  have havg : (∑ j ∈ Ici i, a (σ j)) / ((Ici i).card : ℝ) = tail h i := by
    simp only [a, Equiv.symm_apply_apply]
    change tail (value h) i / _ = _
    rw [tail_value, Fin.card_Ici, Nat.cast_sub (Nat.le_of_lt i.isLt),
      Nat.cast_add, Nat.cast_one]
    have pos : 0 < (m : ℝ) + 1 - i.val := by linarith [hm i]
    field_simp
  rw [havg]
  simp only [a, Equiv.symm_apply_apply]
  refine ⟨eligible i,?_⟩
  intro j hj ej
  rcases lt_or_ge (σ j) (σ i) with r | r
  · have ij : i < j := lt_of_le_of_ne (mem_Ici.mp hj) (fun e => by subst j; exact (lt_irrefl _ r))
    exact ((below ij r).not_ge ej).elim
  · simpa only [a, Equiv.symm_apply_apply] using mono.monotone r
