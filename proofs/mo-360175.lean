import OMAStatements.S_mo_360175
import Mathlib

open OMA.S_mo_360175

theorem OMA.small360175 (U : Finset ℕ) :
    (U.powerset.filter (fun X => X.card ≤ 1)).card ≤ U.card + 1 := by
  calc (U.powerset.filter (fun X => X.card ≤ 1)).card
      ≤ (insert ∅ (U.image (fun a => ({a} : Finset ℕ)))).card := by
        apply Finset.card_le_card
        intro X hX
        simp only [Finset.mem_filter, Finset.mem_powerset] at hX
        rcases X.eq_empty_or_nonempty with h | ⟨a, ha⟩
        · simp [h]
        · have hXa : X = {a} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨ha, fun b hb => Finset.card_le_one.mp hX.2 b hb a ha⟩
          subst hXa
          simp only [Finset.mem_insert, Finset.mem_image]
          exact Or.inr ⟨a, hX.1 (Finset.mem_singleton_self a), rfl⟩
    _ ≤ (U.image (fun a => ({a} : Finset ℕ))).card + 1 := Finset.card_insert_le _ _
    _ ≤ U.card + 1 := by gcongr; exact Finset.card_image_le

open Classical in
theorem OMA.step360175 (U : Finset ℕ) (N : ℕ) :
    ((U.powerset.powerset).filter (fun G => UnionChain G ∧ G.card = N + 1)).card ≤
      ((U.powerset.powerset).filter (fun F => UnionChain F ∧ F.card = N)).card *
        (U.card + 1 + N * N) := by
  set S := (U.powerset.powerset).filter (fun F => UnionChain F ∧ F.card = N) with hS
  have hsub : (U.powerset.powerset).filter (fun G => UnionChain G ∧ G.card = N + 1) ⊆
      S.biUnion (fun F => ((U.powerset.filter (fun X => X.card ≤ 1)) ∪
        Finset.image₂ (· ∪ ·) F F).image (fun X => insert X F)) := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_powerset] at hG
    obtain ⟨hGU, hGc, hGn⟩ := hG
    have hne : G.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image G Finset.card hne
    rw [Finset.mem_biUnion]
    refine ⟨G.erase X, ?_, ?_⟩
    · rw [hS, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨(Finset.erase_subset _ _).trans hGU, ?_, by rw [Finset.card_erase_of_mem hX]; omega⟩
      intro W hW hW2
      have hWG := Finset.mem_of_mem_erase hW
      have hWX := Finset.ne_of_mem_erase hW
      obtain ⟨Y, hY, Z, hZ, hYW, hZW, hYZ⟩ := hGc W hWG hW2
      have hYs : Y ⊆ W := by rw [hYZ]; exact Finset.subset_union_left
      have hZs : Z ⊆ W := by rw [hYZ]; exact Finset.subset_union_right
      have hYX : Y ≠ X := by
        rintro rfl
        exact hWX (Finset.eq_of_subset_of_card_le hYs (hmax W hWG)).symm
      have hZX : Z ≠ X := by
        rintro rfl
        exact hWX (Finset.eq_of_subset_of_card_le hZs (hmax W hWG)).symm
      exact ⟨Y, Finset.mem_erase.mpr ⟨hYX, hY⟩, Z, Finset.mem_erase.mpr ⟨hZX, hZ⟩, hYW, hZW, hYZ⟩
    · rw [Finset.mem_image]
      refine ⟨X, ?_, Finset.insert_erase hX⟩
      rw [Finset.mem_union]
      by_cases h2 : 2 ≤ X.card
      · right
        obtain ⟨Y, hY, Z, hZ, hYX, hZX, hYZ⟩ := hGc X hX h2
        exact Finset.mem_image₂.mpr ⟨Y, Finset.mem_erase.mpr ⟨hYX, hY⟩, Z,
          Finset.mem_erase.mpr ⟨hZX, hZ⟩, hYZ.symm⟩
      · left
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.mem_powerset.mp (hGU hX), by omega⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ F ∈ S, (((U.powerset.filter (fun X => X.card ≤ 1)) ∪
        Finset.image₂ (· ∪ ·) F F).image (fun X => insert X F)).card := Finset.card_biUnion_le
    _ ≤ ∑ F ∈ S, (U.card + 1 + N * N) := by
        apply Finset.sum_le_sum
        intro F hF
        rw [hS, Finset.mem_filter] at hF
        calc _ ≤ _ := Finset.card_image_le
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ U.card + 1 + F.card * F.card :=
            add_le_add (OMA.small360175 U) (Finset.card_image₂_le _ _ _)
          _ = _ := by rw [hF.2.2]
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

open Classical in
theorem OMA.bound360175 (U : Finset ℕ) (N0 : ℕ) : ∀ N ≤ N0,
    ((U.powerset.powerset).filter (fun F => UnionChain F ∧ F.card = N)).card ≤
      (U.card + 1 + N0 * N0) ^ N := by
  intro N
  induction N with
  | zero =>
    intro _
    rw [pow_zero]
    calc _ ≤ ({∅} : Finset (Finset (Finset ℕ))).card := Finset.card_le_card (by
          intro F hF
          simp only [Finset.mem_filter, Finset.card_eq_zero] at hF
          simp [hF.2.2])
      _ = 1 := rfl
  | succ N ih =>
    intro hN
    calc _ ≤ _ := OMA.step360175 U N
      _ ≤ (U.card + 1 + N0 * N0) ^ N * (U.card + 1 + N0 * N0) := by
          apply Nat.mul_le_mul (ih (by omega))
          have : N * N ≤ N0 * N0 := Nat.mul_le_mul (by omega) (by omega)
          omega
      _ = _ := by rw [pow_succ]

theorem OMA.num360175 (C : ℕ) : ∃ m : ℕ,
    (3 * C * m + 1) * (2 * m + 1 + (3 * C * m) * (3 * C * m)) ^ (3 * C * m) * 2 ^ (3 * C * m)
      < 2 ^ (m * m) := by
  obtain ⟨K, hK⟩ : ∃ K, K = C + 1 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 8 * K + 8 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ j := ⟨_, rfl⟩
  refine ⟨m, ?_⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.one_le_two_pow
  have hK1 : 1 ≤ K := by omega
  have hKK1 : 1 ≤ K * K := Nat.mul_le_mul hK1 hK1
  have hmm1 : 1 ≤ m * m := Nat.mul_le_mul hm1 hm1
  obtain ⟨P, hP⟩ : ∃ P, P = 16 * (K * K) * (m * m) := ⟨_, rfl⟩
  have hP2 : 2 ≤ P := by rw [hP]; nlinarith
  have hCK : C ≤ K := by omega
  have hKm : K * m ≤ K * K * (m * m) := Nat.mul_le_mul (Nat.le_mul_self K) (Nat.le_mul_self m)
  have hCm : C * m ≤ K * m := Nat.mul_le_mul_right m hCK
  have h11 : 1 ≤ K * K * (m * m) := Nat.mul_le_mul hKK1 hmm1
  have hmK : m ≤ K * m := Nat.le_mul_of_pos_left m (by omega)
  have hCC : (C * m) * (C * m) ≤ K * K * (m * m) := by
    calc (C * m) * (C * m) ≤ (K * m) * (K * m) := Nat.mul_le_mul hCm hCm
      _ = K * K * (m * m) := by ring
  have hA : 3 * C * m + 1 ≤ P := by
    rw [hP]
    nlinarith
  have hB : 2 * m + 1 + (3 * C * m) * (3 * C * m) ≤ P := by
    rw [hP]
    nlinarith
  have hE : 3 * C * m ≤ 3 * K * m := by nlinarith
  have step1 : (3 * C * m + 1) * (2 * m + 1 + (3 * C * m) * (3 * C * m)) ^ (3 * C * m) *
      2 ^ (3 * C * m) ≤ P ^ (7 * K * m) := by
    calc _ ≤ P * P ^ (3 * K * m) * P ^ (3 * K * m) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul hA _) _
          · exact (Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right (by omega) hE)
          · exact (Nat.pow_le_pow_left hP2 _).trans (Nat.pow_le_pow_right (by omega) hE)
      _ = P ^ (6 * K * m + 1) := by ring
      _ ≤ P ^ (7 * K * m) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hKK : K * K ≤ 2 ^ (2 * K) := by
    have := Nat.lt_two_pow_self (n := K)
    rw [show 2 * K = K + K by ring, pow_add]
    exact Nat.mul_le_mul this.le this.le
  have hmm : m * m = 2 ^ (2 * j) := by rw [hm, ← pow_add]; ring_nf
  have hPE : P ≤ 2 ^ (4 + 2 * K + 2 * j) := by
    rw [hP, pow_add, pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num, ← hmm]
    nlinarith
  have hcore : (4 + 2 * K + 2 * j) * (7 * K) < m := by
    have h1 : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
    have h2 : (2 : ℕ) ^ K * 2 ^ K ≤ (2 ^ K) ^ 8 := by
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      calc (2 : ℕ) ^ K * 2 ^ K = (2 ^ K) ^ 2 := by ring
        _ ≤ (2 ^ K) ^ 8 := Nat.pow_le_pow_right this (by norm_num)
    have h3 : m = 256 * (2 ^ K) ^ 8 := by
      rw [hm, hj, pow_add, ← pow_mul, mul_comm K 8, pow_mul]
      ring
    rw [h3, hj]
    nlinarith
  calc _ ≤ P ^ (7 * K * m) := step1
    _ ≤ (2 ^ (4 + 2 * K + 2 * j)) ^ (7 * K * m) := Nat.pow_le_pow_left hPE _
    _ = 2 ^ ((4 + 2 * K + 2 * j) * (7 * K) * m) := by rw [← pow_mul]; ring_nf
    _ < 2 ^ (m * m) := Nat.pow_lt_pow_right (by norm_num)
        (Nat.mul_lt_mul_of_pos_right hcore (by omega))

open Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360175.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := OMA.num360175 C
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = Finset.range (2 * m) := ⟨_, rfl⟩
  have hUc : U.card = 2 * m := by rw [hU, Finset.card_range]
  obtain ⟨N0, hN0⟩ : ∃ N0, N0 = 3 * C * m := ⟨_, rfl⟩
  let blk : (Fin m → Finset (Fin m)) → Fin m → Finset ℕ := fun T i =>
    insert (i : ℕ) ((T i).image (fun j : Fin m => m + (j : ℕ)))
  let enc : (Fin m → Finset (Fin m)) → Finset (Finset ℕ) := fun T =>
    Finset.univ.image (blk T)
  have hblkU : ∀ T i, blk T i ⊆ U := by
    intro T i x hx
    simp only [blk, Finset.mem_insert, Finset.mem_image] at hx
    rw [hU, Finset.mem_range]
    rcases hx with rfl | ⟨j, -, rfl⟩
    · have := i.isLt; omega
    · have := j.isLt; omega
  have hnot : ∀ (T : Fin m → Finset (Fin m)) (i : Fin m), (i : ℕ) ∉ (T i).image (fun j : Fin m => m + (j : ℕ)) := by
    intro T i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨j, -, hj⟩ := hi
    have := i.isLt
    omega
  have hinj : Set.InjOn enc (Finset.univ : Finset (Fin m → Finset (Fin m))) := by
    intro T _ T' _ hTT
    funext i
    have hmem : blk T i ∈ enc T' := by
      rw [← hTT]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.mp hmem
    have hii : i' = i := by
      have h1 : (i : ℕ) ∈ blk T' i' := by rw [hi']; exact Finset.mem_insert_self _ _
      simp only [blk, Finset.mem_insert, Finset.mem_image] at h1
      rcases h1 with h | ⟨j, -, hj⟩
      · exact Fin.ext h.symm
      · have := i.isLt; omega
    subst i'
    have h2 := congrArg (fun s => Finset.erase s (i : ℕ)) hi'
    simp only [blk, Finset.erase_insert (hnot T i), Finset.erase_insert (hnot T' i)] at h2
    exact (Finset.image_injective (fun a b h => Fin.ext (by simpa using h)) h2).symm
  have hmaps : ∀ T ∈ (Finset.univ : Finset (Fin m → Finset (Fin m))),
      enc T ∈ (Finset.range (N0 + 1)).biUnion (fun N =>
        ((U.powerset.powerset).filter (fun F => UnionChain F ∧ F.card = N)).biUnion
          (fun F => F.powerset)) := by
    intro T _
    obtain ⟨F, hAF, hFc, hFcard⟩ := hC (enc T)
    have hAcard : (enc T).card ≤ m := by
      calc (enc T).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    have hAU : (enc T).biUnion id ⊆ U := by
      intro x hx
      obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact hblkU T i hxs
    have hUcard : ((enc T).biUnion id).card ≤ 2 * m := hUc ▸ Finset.card_le_card hAU
    set F' := F.filter (· ⊆ U) with hF'
    have hF'chain : UnionChain F' := by
      intro X hX h2
      rw [hF', Finset.mem_filter] at hX
      obtain ⟨Y, hY, Z, hZ, hYX, hZX, hYZ⟩ := hFc X hX.1 h2
      have hYs : Y ⊆ X := by rw [hYZ]; exact Finset.subset_union_left
      have hZs : Z ⊆ X := by rw [hYZ]; exact Finset.subset_union_right
      exact ⟨Y, Finset.mem_filter.mpr ⟨hY, hYs.trans hX.2⟩, Z,
        Finset.mem_filter.mpr ⟨hZ, hZs.trans hX.2⟩, hYX, hZX, hYZ⟩
    have hAF' : enc T ⊆ F' := by
      intro s hs
      rw [hF', Finset.mem_filter]
      refine ⟨hAF hs, ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact hblkU T i
    have hF'card : F'.card ≤ N0 := by
      calc F'.card ≤ F.card := Finset.card_filter_le _ _
        _ ≤ C * ((enc T).card + ((enc T).biUnion id).card) := hFcard
        _ ≤ C * (m + 2 * m) := Nat.mul_le_mul_left _ (add_le_add hAcard hUcard)
        _ = N0 := by rw [hN0]; ring
    rw [Finset.mem_biUnion]
    refine ⟨F'.card, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨F', ?_, Finset.mem_powerset.mpr hAF'⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun X hX => Finset.mem_powerset.mpr (Finset.mem_filter.mp hX).2, hF'chain, rfl⟩
  have h1 := Finset.card_le_card_of_injOn enc hmaps hinj
  have hcard : (Finset.univ : Finset (Fin m → Finset (Fin m))).card = 2 ^ (m * m) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, ← pow_mul]
  rw [hcard] at h1
  have h2 : ((Finset.range (N0 + 1)).biUnion (fun N =>
        ((U.powerset.powerset).filter (fun F => UnionChain F ∧ F.card = N)).biUnion
          (fun F => F.powerset))).card ≤ (N0 + 1) * ((2 * m + 1 + N0 * N0) ^ N0 * 2 ^ N0) := by
    calc _ ≤ ∑ N ∈ Finset.range (N0 + 1),
          (((U.powerset.powerset).filter (fun F => UnionChain F ∧ F.card = N)).biUnion
            (fun F => F.powerset)).card := Finset.card_biUnion_le
      _ ≤ ∑ N ∈ Finset.range (N0 + 1), ((2 * m + 1 + N0 * N0) ^ N0 * 2 ^ N0) := by
          apply Finset.sum_le_sum
          intro N hN
          rw [Finset.mem_range] at hN
          calc _ ≤ ∑ F ∈ (U.powerset.powerset).filter (fun F => UnionChain F ∧ F.card = N),
                F.powerset.card := Finset.card_biUnion_le
            _ = ∑ F ∈ (U.powerset.powerset).filter (fun F => UnionChain F ∧ F.card = N),
                2 ^ N := Finset.sum_congr rfl (fun F hF => by
                  rw [Finset.card_powerset, (Finset.mem_filter.mp hF).2.2])
            _ = ((U.powerset.powerset).filter (fun F => UnionChain F ∧ F.card = N)).card *
                2 ^ N := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (2 * m + 1 + N0 * N0) ^ N * 2 ^ N := by
                apply Nat.mul_le_mul_right
                have := OMA.bound360175 U N0 N (by omega)
                rwa [hUc] at this
            _ ≤ (2 * m + 1 + N0 * N0) ^ N0 * 2 ^ N0 :=
                Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
                  (Nat.pow_le_pow_right (by omega) (by omega))
      _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h3 := h1.trans h2
  rw [hN0] at h3
  have e : (3 * C * m + 1) * ((2 * m + 1 + 3 * C * m * (3 * C * m)) ^ (3 * C * m) *
      2 ^ (3 * C * m)) = (3 * C * m + 1) * (2 * m + 1 + (3 * C * m) * (3 * C * m)) ^ (3 * C * m) *
      2 ^ (3 * C * m) := by ring
  rw [e] at h3
  omega
