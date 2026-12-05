import OMAStatements.S_mo_490884

open Ideal Submodule

namespace OMA.Mo490884

private lemma exists_mem_of_ne_bot {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (W : Submodule k B) (hW : W ≠ ⊥) : ∃ x : B, x ∈ W ∧ x ≠ 0 := by
  by_contra h
  push Not at h
  apply hW
  rw [eq_bot_iff]
  intro x hx
  exact h x hx

private lemma step_choice {k B : Type*} [Field k] [CommRing B] [Algebra k B] [IsDomain B]
    {I : Type*} (mbar : I → Ideal B) (hmbar : (⨅ i, mbar i) = ⊥)
    (V : ℕ → Submodule k B) (n : ℕ) (prev : Fin n → I) :
    ∃ i : I, ∀ d ≤ n, ∀ s : Finset (Fin n),
      let K := V d ⊓ ⨅ j ∈ s, (mbar (prev j)).restrictScalars k
      K ≠ ⊥ → K ⊓ (mbar i).restrictScalars k < K := by
  classical
  let K : ℕ → Finset (Fin n) → Submodule k B :=
    fun d s => V d ⊓ ⨅ j ∈ s, (mbar (prev j)).restrictScalars k
  let pick : ℕ × Finset (Fin n) → B := fun p =>
    if h : K p.1 p.2 ≠ ⊥ then Classical.choose (exists_mem_of_ne_bot (K p.1 p.2) h) else 1
  have hpick_ne : ∀ p, pick p ≠ 0 := by
    intro p
    dsimp [pick]
    by_cases h : K p.1 p.2 ≠ ⊥
    · rw [dif_pos h]
      exact (Classical.choose_spec (exists_mem_of_ne_bot (K p.1 p.2) h)).2
    · rw [dif_neg h]
      exact one_ne_zero
  let P : Finset (ℕ × Finset (Fin n)) := (Finset.range (n + 1)) ×ˢ Finset.univ
  let F : B := ∏ p ∈ P, pick p
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => hpick_ne p)
  have h_ex : ∃ i : I, F ∉ mbar i := by
    by_contra h
    push Not at h
    apply hF_ne
    rw [← Ideal.mem_bot, ← hmbar, Ideal.mem_iInf]
    exact h
  obtain ⟨i, hi⟩ := h_ex
  refine ⟨i, fun d hd s hK => ?_⟩
  have hp_mem : (d, s) ∈ P := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd), Finset.mem_univ _⟩
  have h_not_mem : pick (d, s) ∉ mbar i := by
    intro hmem
    apply hi
    have hdiv : pick (d, s) ∣ F := Finset.dvd_prod_of_mem pick hp_mem
    rcases hdiv with ⟨q, hq⟩
    rw [hq]
    exact (mbar i).mul_mem_right q hmem
  have h_in_K : pick (d, s) ∈ K d s := by
    dsimp [pick]
    rw [dif_pos hK]
    exact (Classical.choose_spec (exists_mem_of_ne_bot (K d s) hK)).1
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  apply h_not_mem
  have : pick (d, s) ∈ K d s ⊓ (mbar i).restrictScalars k := heq.symm ▸ h_in_K
  exact this.2

end OMA.Mo490884

theorem OMA.solution : type_of% @OMA.S_mo_490884.main := by
  classical
  intro k A _ _ _ _ I p m hp _ hm hpm
  let B := A ⧸ p
  let π : A →+* B := Ideal.Quotient.mk p
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsDomain B := Ideal.Quotient.isDomain p
  let mbar : I → Ideal B := fun i => Ideal.map π (m i)
  have hmbar_iff : ∀ i a, π a ∈ mbar i ↔ a ∈ m i := by
    intro i a
    rw [← Ideal.mem_comap (f := π)]
    have hcomap : Ideal.comap π (mbar i) = m i := by
      dsimp [mbar]
      rw [Ideal.comap_map_of_surjective π hπ_surj]
      change m i ⊔ RingHom.ker π = m i
      rw [Ideal.mk_ker]
      exact sup_eq_left.mpr (hm i).2
    rw [hcomap]
  have hmbar_inf : (⨅ i, mbar i) = ⊥ := by
    rw [eq_bot_iff]
    intro b hb
    obtain ⟨a, rfl⟩ := hπ_surj b
    rw [Ideal.mem_iInf] at hb
    have ha : a ∈ p := by
      rw [hpm, Ideal.mem_iInf]
      intro i
      exact (hmbar_iff i a).mp (hb i)
    rw [Ideal.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  obtain ⟨S₀, hS₀⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let S₁ : Finset B := S₀.image π
  let M : ℕ → Finset B := Nat.rec {1} (fun _ prev => prev ∪ S₁.biUnion (fun s => prev.image (s * ·)))
  let V : ℕ → Submodule k B := fun d => Submodule.span k (SetLike.coe (M d))
  have hV_mono : Monotone V := by
    apply monotone_nat_of_le_succ
    intro d
    exact Submodule.span_mono (by simp [M])
  have hV_finite : ∀ d, Module.Finite k (V d) := fun d =>
    Module.Finite.span_of_finite k (M d).finite_toSet
  have hV_mul_S₁ : ∀ d s, s ∈ S₁ → ∀ y ∈ V d, s * y ∈ V (d + 1) := by
    intro d s hs y hy
    refine Submodule.span_induction (p := fun y _ => s * y ∈ V (d + 1)) ?_ ?_ ?_ ?_ hy
    · intro m hm_mem
      apply Submodule.subset_span
      simp only [M, Finset.coe_union, Finset.coe_biUnion, Finset.coe_image, Set.mem_union,
        Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      right
      exact ⟨s, hs, m, hm_mem, rfl⟩
    · simp only [mul_zero, Submodule.zero_mem]
    · intro x y _ _ hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  have hV_mul : ∀ d₁ d₂ x y, x ∈ V d₁ → y ∈ V d₂ → x * y ∈ V (d₁ + d₂) := by
    intro d₁
    induction d₁ with
    | zero =>
      intro d₂ x y hx hy
      refine Submodule.span_induction (p := fun x _ => x * y ∈ V (0 + d₂)) ?_ ?_ ?_ ?_ hx
      · intro m hm_mem
        have hm1 : m = 1 := by simpa [M] using hm_mem
        subst hm1
        simpa using hy
      · simp
      · intro u v _ _ hu hv
        rw [add_mul]
        exact Submodule.add_mem _ hu hv
      · intro c u _ hu
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ c hu
    | succ d₁ ih =>
      intro d₂ x y hx hy
      refine Submodule.span_induction (p := fun x _ => x * y ∈ V (d₁ + 1 + d₂)) ?_ ?_ ?_ ?_ hx
      · intro m hm_mem
        simp only [M, Finset.coe_union, Finset.coe_biUnion, Finset.coe_image, Set.mem_union,
          Set.mem_iUnion, Set.mem_image, Finset.mem_coe] at hm_mem
        rcases hm_mem with hm_prev | ⟨s, hs, m', hm', rfl⟩
        · have h1 : m * y ∈ V (d₁ + d₂) := ih d₂ m y (Submodule.subset_span hm_prev) hy
          exact hV_mono (by omega) h1
        · have h1 : m' * y ∈ V (d₁ + d₂) := ih d₂ m' y (Submodule.subset_span hm') hy
          rw [mul_assoc]
          have h2 : s * (m' * y) ∈ V (d₁ + d₂ + 1) := hV_mul_S₁ (d₁ + d₂) s hs (m' * y) h1
          rw [show d₁ + 1 + d₂ = d₁ + d₂ + 1 by omega]
          exact h2
      · simp
      · intro u v _ _ hu hv
        rw [add_mul]
        exact Submodule.add_mem _ hu hv
      · intro c u _ hu
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ c hu
  have hV_cover : ∀ b : B, ∃ d, b ∈ V d := by
    let W : Submodule k B := ⨆ d, V d
    have hdir : Directed (· ≤ ·) V := Monotone.directed_le hV_mono
    have h1_W : (1 : B) ∈ W := by
      rw [Submodule.mem_iSup_of_directed V hdir]
      exact ⟨0, Submodule.subset_span (by simp [M])⟩
    have hmul_W : ∀ x y, x ∈ W → y ∈ W → x * y ∈ W := by
      intro x y hx hy
      rw [Submodule.mem_iSup_of_directed V hdir] at hx hy ⊢
      obtain ⟨d₁, hd₁⟩ := hx
      obtain ⟨d₂, hd₂⟩ := hy
      exact ⟨d₁ + d₂, hV_mul d₁ d₂ x y hd₁ hd₂⟩
    let W_alg : Subalgebra k B :=
      { W with
        one_mem' := h1_W
        mul_mem' := hmul_W _ _
        algebraMap_mem' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact W.smul_mem c h1_W }
    have hS₁_W : (↑S₁ : Set B) ⊆ W_alg := by
      intro s hs
      change s ∈ W
      rw [Submodule.mem_iSup_of_directed V hdir]
      refine ⟨1, ?_⟩
      have h1 : (1 : B) ∈ V 0 := Submodule.subset_span (by simp [M])
      simpa using hV_mul_S₁ 0 s hs 1 h1
    have h_adjoin : Algebra.adjoin k (↑S₁ : Set B) ≤ W_alg := Algebra.adjoin_le hS₁_W
    intro b
    obtain ⟨a, rfl⟩ := hπ_surj b
    have ha : a ∈ Algebra.adjoin k (↑S₀ : Set A) := by
      rw [hS₀]
      trivial
    have hmap : π a ∈ Algebra.adjoin k (↑S₁ : Set B) := by
      have h_eq : Algebra.adjoin k (↑S₁ : Set B) =
          Subalgebra.map (IsScalarTower.toAlgHom k A B) (Algebra.adjoin k (↑S₀ : Set A)) := by
        rw [AlgHom.map_adjoin]
        congr 1
        ext x
        simp [S₁]
        rfl
      rw [h_eq]
      exact ⟨a, ha, rfl⟩
    have hmemW : π a ∈ W := h_adjoin hmap
    exact (Submodule.mem_iSup_of_directed V hdir).mp hmemW
  -- Now construct the sequence f : ℕ → I via G : (n : ℕ) → Fin n → I
  let step : (n : ℕ) → (Fin n → I) → I := fun n prev =>
    Classical.choose (OMA.Mo490884.step_choice mbar hmbar_inf V n prev)
  let G : (n : ℕ) → Fin n → I := Nat.rec Fin.elim0 (fun n prev => Fin.snoc prev (step n prev))
  let f : ℕ → I := fun n => step n (G n)
  have hG_eq : ∀ n (j : Fin n), G n j = f j.1 := by
    intro n
    induction n with
    | zero => intro j; exact Fin.elim0 j
    | succ n ih =>
      intro j
      dsimp [G]
      by_cases h : j.1 < n
      · have hj : j = Fin.castSucc ⟨j.1, h⟩ := rfl
        rw [hj, Fin.snoc_castSucc]
        exact ih ⟨j.1, h⟩
      · have hj : j = Fin.last n := Fin.ext (by simp; omega)
        rw [hj, Fin.snoc_last]
  have hf_step : ∀ n d, d ≤ n → ∀ S : Finset I,
      (∀ i ∈ S, ∃ j < n, f j = i) →
      let K := V d ⊓ ⨅ i ∈ S, (mbar i).restrictScalars k
      K ≠ ⊥ → K ⊓ (mbar (f n)).restrictScalars k < K := by
    intro n d hd S hS K hK
    have hspec := Classical.choose_spec (OMA.Mo490884.step_choice mbar hmbar_inf V n (G n)) d hd
    have hS_ex : ∃ s : Finset (Fin n), s.image (fun j => G n j) = S := by
      have hsub : ∀ i ∈ S, ∃ j : Fin n, G n j = i := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := hS i hi
        exact ⟨⟨j, hj⟩, hG_eq n ⟨j, hj⟩⟩
      choose g hg using fun i : S => hsub i.1 i.2
      refine ⟨Finset.univ.image (fun i : S => g i), ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨a, ⟨i, hi, rfl⟩, rfl⟩
        rw [hg ⟨i, hi⟩]
        exact hi
      · intro hx
        exact ⟨g ⟨x, hx⟩, ⟨x, hx, rfl⟩, hg ⟨x, hx⟩⟩
    obtain ⟨s, rfl⟩ := hS_ex
    have h_iInf_eq : (⨅ i ∈ s.image (fun j => G n j), (mbar i).restrictScalars k) =
        ⨅ j ∈ s, (mbar (G n j)).restrictScalars k := by
      apply le_antisymm
      · apply le_iInf₂
        intro j hj
        exact iInf₂_le (G n j) (Finset.mem_image_of_mem _ hj)
      · apply le_iInf₂
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact iInf₂_le j hj
    have hspec' := hspec s
    dsimp only [K] at hK ⊢
    rw [h_iInf_eq] at hK ⊢
    exact hspec' hK
  -- Key descent lemma: for any infinite T ⊆ ℕ, if b ∈ mbar (f n) for all n ∈ T, then b = 0.
  have h_descent : ∀ T : Set ℕ, T.Infinite → ∀ b : B, (∀ n ∈ T, b ∈ mbar (f n)) → b = 0 := by
    intro T hT b hb
    obtain ⟨d, hbd⟩ := hV_cover b
    let T' : Set ℕ := { n ∈ T | d ≤ n }
    have hT'_inf : T'.Infinite := by
      have h_eq : T' = T \ (↑(Finset.range d) : Set ℕ) := by
        ext n
        simp [T']
      rw [h_eq]
      exact hT.sdiff (Finset.finite_toSet _)
    let u : ℕ → ℕ := Nat.rec (Classical.choose hT'_inf.nonempty)
      (fun _ prev => Classical.choose (hT'_inf.exists_gt prev))
    have hu_mem : ∀ t, u t ∈ T' := by
      intro t
      induction t with
      | zero => exact Classical.choose_spec hT'_inf.nonempty
      | succ t _ => exact (Classical.choose_spec (hT'_inf.exists_gt (u t))).1
    have hu_succ : ∀ t, u t < u (t + 1) := fun t =>
      (Classical.choose_spec (hT'_inf.exists_gt (u t))).2
    have hu_mono : StrictMono u := strictMono_nat_of_lt_succ hu_succ
    let S_seq : ℕ → Finset I := fun t => (Finset.range t).image (fun j => f (u j))
    let K_seq : ℕ → Submodule k B := fun t => V d ⊓ ⨅ i ∈ S_seq t, (mbar i).restrictScalars k
    have hK_antitone : ∀ t, K_seq (t + 1) ≤ K_seq t := by
      intro t
      apply inf_le_inf_left
      apply le_iInf₂
      intro i hi
      apply iInf₂_le
      simp only [S_seq, Finset.mem_image, Finset.mem_range] at hi ⊢
      obtain ⟨j, hj, rfl⟩ := hi
      exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    have hK_lt : ∀ t, K_seq t ≠ ⊥ → K_seq (t + 1) < K_seq t := by
      intro t hKt
      have hd_ut : d ≤ u t := (hu_mem t).2
      have hS_lt : ∀ i ∈ S_seq t, ∃ j < u t, f j = i := by
        intro i hi
        simp only [S_seq, Finset.mem_image, Finset.mem_range] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        exact ⟨u j, hu_mono hj, rfl⟩
      have h_step := hf_step (u t) d hd_ut (S_seq t) hS_lt hKt
      have h_eq : K_seq (t + 1) = K_seq t ⊓ (mbar (f (u t))).restrictScalars k := by
        apply le_antisymm
        · apply le_inf (hK_antitone t)
          exact inf_le_of_right_le (iInf₂_le (f (u t)) (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t), rfl⟩))
        · apply le_inf (inf_le_of_left_le inf_le_left)
          apply le_iInf₂
          intro i hi
          simp only [S_seq, Finset.mem_image, Finset.mem_range] at hi
          obtain ⟨j, hj, rfl⟩ := hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact inf_le_of_left_le (inf_le_of_right_le (iInf₂_le (f (u j)) (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hlt, rfl⟩)))
          · exact inf_le_right
      rw [h_eq]
      exact h_step
    let N := Module.finrank k (V d)
    have h_rank : ∀ t, K_seq t ≠ ⊥ → Module.finrank k (K_seq t) + t ≤ N := by
      intro t
      induction t with
      | zero =>
        intro _
        have hK0 : K_seq 0 = V d := by
          simp [K_seq, S_seq]
        rw [hK0]
        omega
      | succ t ih =>
        intro hK_succ
        have hKt : K_seq t ≠ ⊥ := fun h => hK_succ (le_bot_iff.mp (h ▸ hK_antitone t))
        have h_ih := ih hKt
        have h_noeth_Vd : IsNoetherian k ↥(V d) :=
          @isNoetherian_of_isNoetherianRing_of_finite k ↥(V d) _ _ _ _ (hV_finite d)
        have h_fin_Kt : Module.Finite k ↥(K_seq t) :=
          @Module.Finite.of_injective k k ↥(K_seq t) ↥(V d) _ _ _ _ _ _ h_noeth_Vd
            (RingHom.id k) (RingHom.id k) _ _
            (Submodule.inclusion (inf_le_left : K_seq t ≤ V d))
            (Submodule.inclusion_injective _)
        have hlt : Module.finrank k (K_seq (t + 1)) < Module.finrank k (K_seq t) :=
          @Submodule.finrank_lt_finrank_of_lt k B _ _ _ (K_seq (t + 1)) (K_seq t) h_fin_Kt (hK_lt t hKt)
        omega
    have hK_bot : K_seq (N + 1) = ⊥ := by
      by_contra hne
      have h := h_rank (N + 1) hne
      omega
    have hb_in : b ∈ K_seq (N + 1) := by
      apply Submodule.mem_inf.mpr
      refine ⟨hbd, ?_⟩
      rw [Submodule.mem_iInf]
      intro i
      rw [Submodule.mem_iInf]
      intro hi
      simp only [S_seq, Finset.mem_image, Finset.mem_range] at hi
      obtain ⟨j, _, rfl⟩ := hi
      exact hb (u j) (hu_mem j).1
    rw [hK_bot, Submodule.mem_bot] at hb_in
    exact hb_in
  -- Now set J = Set.range f
  refine ⟨Set.range f, ?_, ?_⟩
  · apply le_antisymm
    · exact le_iInf (fun i => (hm i.1).2)
    · intro a ha
      rw [Ideal.mem_iInf] at ha
      have hb0 : π a = 0 := h_descent Set.univ Set.infinite_univ (π a) (fun n _ =>
        (hmbar_iff (f n) a).mpr (ha ⟨f n, n, rfl⟩))
      exact Ideal.Quotient.eq_zero_iff_mem.mp hb0
  · intro q hq_prime hq_nmax hq_eq
    apply le_antisymm
    · have hT_inf : { n : ℕ | q ≤ m (f n) }.Infinite := by
        by_contra hT_fin
        rw [Set.not_infinite] at hT_fin
        let Sq : Set I := { i | i ∈ Set.range f ∧ q ≤ m i }
        have hSq_fin : Sq.Finite := by
          have hsub : Sq ⊆ f '' { n : ℕ | q ≤ m (f n) } := by
            intro i ⟨⟨n, hn⟩, hqi⟩
            refine ⟨n, ?_, hn⟩
            simpa [hn] using hqi
          exact (hT_fin.image f).subset hsub
        let F : Finset I := hSq_fin.toFinset
        have hq_fin : q = ⨅ i ∈ F, m i := by
          rw [hq_eq]
          apply le_antisymm
          · apply le_iInf₂
            intro i hi
            have hi' : i ∈ Set.range f ∧ q ≤ m i := by simpa [F, Sq] using hi
            exact iInf_le (fun j : { i // i ∈ Set.range f ∧ q ≤ m i } => m j.1) ⟨i, hi'⟩
          · apply le_iInf
            rintro ⟨i, hi⟩
            exact iInf₂_le i (by simpa [F, Sq] using hi)
        rcases F.eq_empty_or_nonempty with hF_empty | hF_ne
        · rw [hF_empty] at hq_fin
          simp only [Finset.notMem_empty, iInf_false, iInf_top] at hq_fin
          exact hq_prime.ne_top hq_fin
        · have h_prod_le : F.prod m ≤ q := by
            rw [hq_fin]
            apply le_iInf₂
            intro i hi
            rw [← Finset.mul_prod_erase F m hi]
            exact Ideal.mul_le_left
          obtain ⟨i, _, hmi⟩ := hq_prime.prod_le.mp h_prod_le
          have hq_eq_m : m i = q := (hm i).1.eq_of_le hq_prime.ne_top hmi
          exact hq_nmax (hq_eq_m ▸ (hm i).1)
      intro a ha
      have hb0 : π a = 0 := h_descent { n | q ≤ m (f n) } hT_inf (π a) (fun n hn =>
        (hmbar_iff (f n) a).mpr (hn ha))
      exact Ideal.Quotient.eq_zero_iff_mem.mp hb0
    · rw [hq_eq]
      exact le_iInf (fun i => (hm i.1).2)
