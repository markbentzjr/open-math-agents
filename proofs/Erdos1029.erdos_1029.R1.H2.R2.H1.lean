import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R2

-- Step Erdos1029.erdos_1029.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R1.H2.R2
-- Deletion method: weight each W by q^|W|(1-q)^(N-|W|); E|W| = Nq and E#{S in H, S ⊆ W} = |H|q^k, so some W has |W| - #bad >= n; delete one point per bad set and shrink to size n.

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R2.H1 := by
  intro N k n ℋ q hk hq0 hq1 hcard hn
  classical
  set ρ : Finset (Fin N) → ℝ := fun W => q ^ W.card * (1 - q) ^ (N - W.card) with hρ
  have hρnn : ∀ W, 0 ≤ ρ W := fun W => mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
  -- the weight of the subsets containing `S` is `q ^ |S|`
  have F2 : ∀ S : Finset (Fin N), ∑ W, (if S ⊆ W then ρ W else 0) = q ^ S.card := by
    intro S
    have h := Finset.prod_add (fun _ : Fin N => q) (fun i => if i ∈ S then (0:ℝ) else 1 - q)
      Finset.univ
    rw [Finset.powerset_univ] at h
    have lhs : ∏ i : Fin N, (q + (if i ∈ S then (0:ℝ) else 1 - q)) = q ^ S.card := by
      have : ∀ i : Fin N, (q + (if i ∈ S then (0:ℝ) else 1 - q)) = if i ∈ S then q else 1 := by
        intro i; split_ifs <;> ring
      simp_rw [this]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [← lhs, h]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.prod_const]
    split_ifs with hSW
    · rw [Finset.prod_congr rfl (g := fun _ => 1 - q)]
      · rw [Finset.prod_const, Finset.card_univ_sdiff, Fintype.card_fin]
      · intro i hi
        have : i ∉ S := fun h => (Finset.mem_sdiff.mp hi).2 (hSW h)
        simp [this]
    · obtain ⟨i, hiS, hiW⟩ := Finset.not_subset.mp hSW
      symm
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (i := i) (by simp [hiW]) (by simp [hiS])
  have F1 : ∑ W, ρ W = 1 := by simpa using F2 ∅
  have F3 : ∑ W, ρ W * (W.card : ℝ) = N * q := by
    have : ∀ W : Finset (Fin N), ρ W * (W.card : ℝ) =
        ∑ i : Fin N, (if ({i} : Finset (Fin N)) ⊆ W then ρ W else 0) := by
      intro W
      simp only [Finset.singleton_subset_iff]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [F2]
    simp
  have F4 : ∑ W, ρ W * ((ℋ.filter (· ⊆ W)).card : ℝ) = ℋ.card * q ^ k := by
    have : ∀ W : Finset (Fin N), ρ W * ((ℋ.filter (· ⊆ W)).card : ℝ) =
        ∑ S ∈ ℋ, (if S ⊆ W then ρ W else 0) := by
      intro W
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [this]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun S hS => by rw [F2 S, hcard S hS])]
    rw [Finset.sum_const, nsmul_eq_mul]
  set f : Finset (Fin N) → ℝ := fun W => (W.card : ℝ) - ((ℋ.filter (· ⊆ W)).card : ℝ) with hf
  have E : ∑ W, ρ W * f W = N * q - ℋ.card * q ^ k := by
    simp only [hf, mul_sub]
    rw [Finset.sum_sub_distrib, F3, F4]
  set T := (Finset.univ : Finset (Finset (Fin N))).filter (fun W => 0 < ρ W) with hT
  have hTsum : ∀ g : Finset (Fin N) → ℝ, ∑ W ∈ T, ρ W * g W = ∑ W, ρ W * g W := by
    intro g
    rw [hT]
    apply Finset.sum_filter_of_ne
    intro W _ hW
    exact lt_of_le_of_ne (hρnn W) (fun h => hW (by rw [← h, zero_mul]))
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := hTsum (fun _ => 1)
    rw [hne] at this
    simp only [Finset.sum_empty, mul_one] at this
    rw [← this] at F1
    exact zero_ne_one F1
  have hle : ∑ W ∈ T, ρ W * (n : ℝ) ≤ ∑ W ∈ T, ρ W * f W := by
    rw [hTsum, hTsum, ← Finset.sum_mul, F1, one_mul, E]
    exact hn
  obtain ⟨W, hWT, hW⟩ := Finset.exists_le_of_sum_le hTne hle
  have hpos : 0 < ρ W := (Finset.mem_filter.mp hWT).2
  have hnW : (n : ℝ) ≤ f W := le_of_mul_le_mul_left hW hpos
  set bad := ℋ.filter (· ⊆ W) with hbad
  have hnat : n + bad.card ≤ W.card := by
    have : (n : ℝ) + (bad.card : ℝ) ≤ (W.card : ℝ) := by simp only [hf] at hnW; linarith
    exact_mod_cast this
  -- delete one point of each bad set
  have hne : ∀ S ∈ ℋ, S.Nonempty := fun S hS => Finset.card_pos.mp (by rw [hcard S hS]; omega)
  set e : Finset (Fin N) → Finset (Fin N) :=
    fun S => if h : S.Nonempty then {h.choose} else ∅ with he
  set D := bad.biUnion e with hD
  have hDcard : D.card ≤ bad.card := by
    calc D.card ≤ ∑ S ∈ bad, (e S).card := Finset.card_biUnion_le
      _ ≤ ∑ S ∈ bad, 1 := Finset.sum_le_sum fun S _ => by
          simp only [he]; split_ifs <;> simp
      _ = bad.card := by simp
  have hW'card : n ≤ (W \ D).card := by
    have := Finset.le_card_sdiff D W
    omega
  have hgood : ∀ S ∈ ℋ, ¬ S ⊆ W \ D := by
    intro S hS hsub
    have hSW : S ⊆ W := hsub.trans Finset.sdiff_subset
    have hSbad : S ∈ bad := Finset.mem_filter.mpr ⟨hS, hSW⟩
    have hx : (hne S hS).choose ∈ S := (hne S hS).choose_spec
    have hxD : (hne S hS).choose ∈ D := by
      rw [hD, Finset.mem_biUnion]
      refine ⟨S, hSbad, ?_⟩
      simp only [he, dif_pos (hne S hS), Finset.mem_singleton]
    exact (Finset.mem_sdiff.mp (hsub hx)).2 hxD
  obtain ⟨W'', hW''sub, hW''card⟩ := Finset.exists_subset_card_eq hW'card
  exact ⟨W'', hW''card, fun S hS hsub => hgood S hS (hsub.trans hW''sub)⟩
