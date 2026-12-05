import OMAStatements.S_oeis_a176206
import Mathlib

namespace OMA.A176206Proof

open OMA.S_oeis_a176206

private lemma count_divisors_eq (m d : ℕ) (hm : m ≠ 0) :
    (Nat.divisors m).val.count d = if d ∣ m then 1 else 0 := by
  have hnd : (Nat.divisors m).val.Nodup := (Nat.divisors m).nodup
  rw [Multiset.nodup_iff_count_le_one] at hnd
  by_cases h : d ∈ (Nat.divisors m).val
  · have h1 : d ∣ m := (Nat.mem_divisors.mp h).1
    have hle := hnd d
    have hpos : 0 < (Nat.divisors m).val.count d := Multiset.count_pos.mpr h
    rw [if_pos h1]; omega
  · have h1 : ¬ d ∣ m := fun hd => h (Nat.mem_divisors.mpr ⟨hd, hm⟩)
    rw [if_neg h1, Multiset.count_eq_zero.mpr h]

private lemma count_bind_eq {α β : Type*} [DecidableEq β] (s : Multiset α) (f : α → Multiset β)
    (b : β) : (s.bind f).count b = (s.map fun a => (f a).count b).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.count_add, ih]

private lemma coe_flatMap {α β : Type*} (l : List α) (f : α → List β) :
    ((l.flatMap f : List β) : Multiset β) = (l : Multiset α).bind fun a => (f a : Multiset β) := by
  induction l with
  | nil => simp
  | cons a l _ => simp

private lemma count_rowDivisors (n d : ℕ) :
    (rowDivisors n).count d =
      ∑ k ∈ Finset.range n, if d ∣ (n - k) then Fintype.card (Nat.Partition k) else 0 := by
  unfold rowDivisors row
  rw [count_bind_eq]
  have hcoe : (((List.range n).flatMap fun k =>
        List.replicate (Fintype.card (Nat.Partition k)) (n - k)) : Multiset ℕ) =
      (Finset.range n).val.bind fun k =>
        Multiset.replicate (Fintype.card (Nat.Partition k)) (n - k) := by
    rw [coe_flatMap]
    rfl
  rw [hcoe, Multiset.map_bind, Multiset.sum_bind]
  change ∑ k ∈ Finset.range n,
      ((Multiset.replicate (Fintype.card (Nat.Partition k)) (n - k)).map
        fun m => (Nat.divisors m).val.count d).sum = _
  refine Finset.sum_congr rfl fun k hk => ?_
  have hnk : n - k ≠ 0 := by
    have := Finset.mem_range.mp hk
    omega
  rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, count_divisors_eq _ _ hnk]
  split_ifs <;> simp

private lemma count_le_div {n d : ℕ} (hd : 0 < d) (P : Nat.Partition n) :
    P.parts.count d ≤ n / d := by
  have hle : Multiset.replicate (P.parts.count d) d ≤ P.parts :=
    Multiset.le_iff_count.mpr fun x => by
      by_cases hx : x = d
      · subst hx; simp
      · simp [Multiset.count_replicate, Ne.symm hx]
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have hsum : (Multiset.replicate (P.parts.count d) d).sum ≤ P.parts.sum := by
    have h1 := congrArg Multiset.sum ht
    rw [Multiset.sum_add] at h1
    omega
  rw [Multiset.sum_replicate, smul_eq_mul, P.parts_sum] at hsum
  exact (Nat.le_div_iff_mul_le hd).mpr hsum

private def removeCopiesEquiv {n d j : ℕ} (hd : 0 < d) (hj : j * d ≤ n) :
    {P : Nat.Partition n // j ≤ P.parts.count d} ≃ Nat.Partition (n - j * d) where
  toFun P :=
    { parts := P.1.parts - Multiset.replicate j d
      parts_pos := fun {i} hi => P.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
      parts_sum := by
        have hle : Multiset.replicate j d ≤ P.1.parts :=
          Multiset.le_iff_count.mpr fun x => by
            by_cases hx : x = d
            · subst hx; simpa using P.2
            · simp [Multiset.count_replicate, Ne.symm hx]
        have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, P.1.parts_sum] at hadd
        omega }
  invFun Q :=
    ⟨{ parts := Q.parts + Multiset.replicate j d
       parts_pos := fun {i} hi => by
         rcases Multiset.mem_add.mp hi with h1 | h2
         · exact Q.parts_pos h1
         · rw [Multiset.eq_of_mem_replicate h2]; exact hd
       parts_sum := by
         rw [Multiset.sum_add, Q.parts_sum, Multiset.sum_replicate, smul_eq_mul]
         omega },
     by simp [Multiset.count_add]⟩
  left_inv P := by
    ext1
    apply Nat.Partition.ext
    have hle : Multiset.replicate j d ≤ P.1.parts :=
      Multiset.le_iff_count.mpr fun x => by
        by_cases hx : x = d
        · subst hx; simpa using P.2
        · simp [Multiset.count_replicate, Ne.symm hx]
    exact Multiset.sub_add_cancel hle
  right_inv Q := by
    apply Nat.Partition.ext
    exact Multiset.add_sub_cancel_right

private lemma count_allPartitionParts (n d : ℕ) (hd : 0 < d) :
    (allPartitionParts n).count d =
      ∑ j ∈ Finset.Icc 1 (n / d), Fintype.card (Nat.Partition (n - j * d)) := by
  unfold allPartitionParts
  rw [count_bind_eq]
  change ∑ P : Nat.Partition n, P.parts.count d = _
  have hstep : ∀ P : Nat.Partition n,
      P.parts.count d = ∑ j ∈ Finset.Icc 1 (n / d), if j ≤ P.parts.count d then 1 else 0 := by
    intro P
    have hbd := count_le_div hd P
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.Icc 1 (n / d)).filter (fun j => j ≤ P.parts.count d) =
        Finset.Icc 1 (P.parts.count d) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  trans ∑ P : Nat.Partition n, ∑ j ∈ Finset.Icc 1 (n / d), if j ≤ P.parts.count d then 1 else 0
  · exact Finset.sum_congr rfl fun P _ => hstep P
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j * d ≤ n := (Nat.le_div_iff_mul_le hd).mp (Finset.mem_Icc.mp hj).2
  rw [Finset.sum_boole, Nat.cast_id]
  have hcard : ((Finset.univ : Finset (Nat.Partition n)).filter
      fun P => j ≤ P.parts.count d).card =
      Fintype.card {P : Nat.Partition n // j ≤ P.parts.count d} := by
    rw [Fintype.card_subtype]
  rw [hcard]
  exact Fintype.card_congr (removeCopiesEquiv hd hjd)

theorem solve : ∀ n : ℕ, 1 ≤ n → rowDivisors n = allPartitionParts n := by
  intro n _
  ext d
  by_cases hd : d = 0
  · subst hd
    have h1 : (rowDivisors n).count 0 = 0 := by
      rw [count_rowDivisors]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hnk : n - k ≠ 0 := by
        have := Finset.mem_range.mp hk
        omega
      rw [if_neg (fun h => hnk (zero_dvd_iff.mp h))]
    have h2 : (allPartitionParts n).count 0 = 0 := by
      unfold allPartitionParts
      rw [count_bind_eq]
      change ∑ P : Nat.Partition n, P.parts.count 0 = 0
      refine Finset.sum_eq_zero fun P _ => ?_
      exact Multiset.count_eq_zero.mpr fun h0 => Nat.lt_irrefl 0 (P.parts_pos h0)
    rw [h1, h2]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    rw [count_rowDivisors, count_allPartitionParts n d hdpos]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ => n - j * d) ?_ ?_ ?_ ?_
    · intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjd : j * d ≤ n := (Nat.le_div_iff_mul_le hdpos).mp (Finset.mem_Icc.mp hj).2
      have hjdp : 0 < j * d := Nat.mul_pos (by omega) hdpos
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_sub_self hjd]
      exact dvd_mul_left d j
    · intro j1 hj1 j2 hj2 h
      have h1 : j1 * d ≤ n := (Nat.le_div_iff_mul_le hdpos).mp (Finset.mem_Icc.mp hj1).2
      have h2 : j2 * d ≤ n := (Nat.le_div_iff_mul_le hdpos).mp (Finset.mem_Icc.mp hj2).2
      have hmul : j1 * d = j2 * d := by omega
      exact Nat.eq_of_mul_eq_mul_right hdpos hmul
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkr, hdvd⟩
      have hkn : k < n := Finset.mem_range.mp hkr
      obtain ⟨j, hj⟩ := hdvd
      have hjpos : 1 ≤ j := by
        by_contra h0
        have : j = 0 := by omega
        subst this; omega
      have hjd : j * d ≤ n := by rw [mul_comm, ← hj]; omega
      refine ⟨j, Finset.mem_Icc.mpr ⟨hjpos, (Nat.le_div_iff_mul_le hdpos).mpr hjd⟩, ?_⟩
      rw [mul_comm, ← hj]; omega
    · intro j _
      rfl

end OMA.A176206Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a176206.main :=
  OMA.A176206Proof.solve
