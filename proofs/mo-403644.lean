import OMAStatements.S_mo_403644

namespace OMA.P_mo_403644

open OMA.S_mo_403644
open scoped Matrix BigOperators Polynomial

/-- Every root of `A.charpoly` lies in some Gershgorin disk of `A` (Gershgorin's first theorem). -/
private lemma gershgorin_first {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {z : ℂ}
    (hz : z ∈ A.charpoly.roots) :
    ∃ i : Fin n, z ∈ gershDisk A i := by
  have hroot : A.charpoly.IsRoot z := Polynomial.isRoot_of_mem_roots hz
  have hdet0 : (Matrix.scalar (Fin n) z - A).det = 0 := by
    have hev : Polynomial.eval z A.charpoly = (Matrix.scalar (Fin n) z - A).det := by
      rw [Matrix.charpoly, Matrix.charmatrix]
      have hring : Polynomial.eval z (Matrix.det (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix A)) =
          Matrix.det ((Polynomial.evalRingHom z).mapMatrix
            (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix A)) :=
        RingHom.map_det (Polynomial.evalRingHom z)
          (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix A)
      rw [hring]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [← hev]
    exact hroot
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv_ne
    ext i
    exact False.elim (by simpa [hemp] using Finset.mem_univ i)
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => ‖v j‖) hne_fin
  have hvi_pos : 0 < ‖v i‖ := by
    by_contra hle
    have h0 : ‖v i‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    apply hv_ne
    ext j
    have hjle : ‖v j‖ ≤ 0 := h0 ▸ hi_max j (Finset.mem_univ j)
    exact norm_eq_zero.mp (le_antisymm hjle (norm_nonneg _))
  have hrow : (z - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    have hi0 := congrFun hv_ker i
    simp only [Matrix.scalar_apply, Pi.zero_apply, Matrix.mulVec, dotProduct] at hi0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hi0
    have hdiag : ((Matrix.diagonal fun _ : Fin n => z) - A) i i * v i = (z - A i i) * v i := by
      simp [Matrix.sub_apply]
    have hoff : ∑ j ∈ Finset.univ.erase i, ((Matrix.diagonal fun _ : Fin n => z) - A) i j * v j =
        -(∑ j ∈ Finset.univ.erase i, A i j * v j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hne]
    rw [hdiag, hoff] at hi0
    linear_combination hi0
  have hbound : ‖z - A i i‖ * ‖v i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := by
    calc ‖z - A i i‖ * ‖v i‖ = ‖(z - A i i) * v i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by rw [hrow]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ := by
        apply Finset.sum_congr rfl; intro j _; exact norm_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v i‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
  refine ⟨i, ?_⟩
  rw [gershDisk, Metric.mem_closedBall, dist_eq_norm]
  exact le_of_mul_le_mul_right hbound hvi_pos

/-- Continuous family of polynomial coefficients is closed under multiplication. -/
private lemma continuous_coeff_mul {X : Type*} [TopologicalSpace X] {P Q : X → ℂ[X]}
    (hP : ∀ k, Continuous fun x => (P x).coeff k)
    (hQ : ∀ k, Continuous fun x => (Q x).coeff k) :
    ∀ k, Continuous fun x => (P x * Q x).coeff k := by
  intro k
  simp_rw [Polynomial.coeff_mul]
  exact continuous_finsetSum _ fun p _ => (hP p.1).mul (hQ p.2)

/-- Continuous family of polynomial coefficients is closed under finite products. -/
private lemma continuous_coeff_prod {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {P : ι → X → ℂ[X]} (hP : ∀ i ∈ s, ∀ k, Continuous fun x => (P i x).coeff k) :
    ∀ k, Continuous fun x => (∏ i ∈ s, P i x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty]
    exact continuous_const
  | insert a s ha ih =>
    intro k
    simp_rw [Finset.prod_insert ha]
    exact continuous_coeff_mul
      (hP a (Finset.mem_insert_self a s))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) k

/-- Coefficients of `∏ i, (X - C (u i))` depend continuously on the tuple of roots `u`. -/
private lemma continuous_coeff_prod_linear {m : ℕ} (k : ℕ) :
    Continuous (fun u : Fin m → ℂ => (∏ i : Fin m, (Polynomial.X - Polynomial.C (u i))).coeff k) := by
  apply continuous_coeff_prod Finset.univ
  intro i _ d
  have hcoeff : ∀ u : Fin m → ℂ,
      (Polynomial.X - Polynomial.C (u i)).coeff d =
      if d = 1 then 1 else if d = 0 then -(u i) else 0 := by
    intro u
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | omega | ring
  simp_rw [hcoeff]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply i).neg
  · exact continuous_const

/-- Factor a monic polynomial over `ℂ` into a product of linear factors from its `roots` multiset. -/
private lemma eq_prod_roots_of_monic (p : ℂ[X]) (hp : p.Monic) :
    p = (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
  have hsp : p.Splits := IsAlgClosed.splits p
  have h1 := hsp.eq_prod_roots
  rw [hp.leadingCoeff, map_one, one_mul] at h1
  exact h1

/-- Homotopy matrix `B(t)` keeping the diagonal of `A` and scaling off-diagonal entries by `t`. -/
private def homotMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j then A i i else (t : ℂ) * A i j

private lemma continuous_coeff_charpoly_homot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Continuous (fun t : ℝ => (homotMat A t).charpoly.coeff k) := by
  have hdet : ∀ t : ℝ, (homotMat A t).charpoly =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ[X]) * ∏ i : Fin n, (Matrix.charmatrix (homotMat A t)) (σ i) i := by
    intro t
    rw [Matrix.charpoly, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hdet, Polynomial.finsetSum_coeff]
  apply continuous_finsetSum
  intro σ _
  have hmul : ∀ t : ℝ,
      ((Equiv.Perm.sign σ : ℂ[X]) * ∏ i : Fin n, (Matrix.charmatrix (homotMat A t)) (σ i) i).coeff k =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin n, (Matrix.charmatrix (homotMat A t)) (σ i) i).coeff k := by
    intro t
    have : (Equiv.Perm.sign σ : ℂ[X]) = Polynomial.C (((Equiv.Perm.sign σ : ℤ) : ℂ)) := by
      simp
    rw [this, Polynomial.coeff_C_mul]
  simp_rw [hmul]
  apply Continuous.mul continuous_const
  apply continuous_coeff_prod Finset.univ
  intro i _ d
  have hentry : ∀ t : ℝ,
      (Matrix.charmatrix (homotMat A t)) (σ i) i =
      if σ i = i then Polynomial.X - Polynomial.C (A i i)
      else Polynomial.C (-((t : ℂ) * A (σ i) i)) := by
    intro t
    by_cases h : σ i = i
    · rw [h]
      simp [Matrix.charmatrix_apply_eq, homotMat]
    · simp [homotMat, h]
  simp_rw [hentry]
  split_ifs
  · exact continuous_const
  · simp_rw [Polynomial.coeff_C]
    split_ifs
    · exact ((Complex.continuous_ofReal.mul continuous_const).neg)
    · exact continuous_const

/-- Splitting a multiset into `filter p` and `filter (¬ p)` gives a product factorization. -/
private lemma prod_roots_filter_split (s : Multiset ℂ) (P : ℂ → Prop) [DecidablePred P] :
    (s.map fun a => Polynomial.X - Polynomial.C a).prod =
      ((s.filter P).map fun a => Polynomial.X - Polynomial.C a).prod *
      ((s.filter fun a => ¬ P a).map fun a => Polynomial.X - Polynomial.C a).prod := by
  rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]

/-- Express a multiset product over `s` of cardinality `m` as a `Fin m` product. -/
private lemma exists_tuple_of_multiset {s : Multiset ℂ} {m : ℕ} (hm : s.card = m)
    {T : Set ℂ} (hT : ∀ z ∈ s, z ∈ T) :
    ∃ u : Fin m → ℂ, (∀ i, u i ∈ T) ∧
      (s.map fun a => Polynomial.X - Polynomial.C a).prod =
        ∏ i : Fin m, (Polynomial.X - Polynomial.C (u i)) := by
  induction s using Quotient.inductionOn with
  | h l =>
    have hlen : l.length = m := by simpa using hm
    refine ⟨fun i => l.get (i.cast hlen.symm), ?_, ?_⟩
    · intro i
      exact hT _ (Multiset.mem_coe.mpr (List.get_mem l _))
    · change (Multiset.ofList (l.map fun a => Polynomial.X - Polynomial.C a)).prod = _
      rw [Multiset.prod_coe]
      subst hlen
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp

/-- Roots of a product of linear factors `∏ i, (X - C (u i))` is `Finset.univ.val.map u`. -/
private lemma roots_prod_linear {m : ℕ} (u : Fin m → ℂ) :
    (∏ i : Fin m, (Polynomial.X - Polynomial.C (u i))).roots = Finset.univ.val.map u := by
  have hprod : ∀ s : Finset (Fin m),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))).roots = s.val.map u := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.roots_mul]
      · rw [Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons]
        rfl
      · apply mul_ne_zero
        · exact Polynomial.X_sub_C_ne_zero _
        · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  exact hprod Finset.univ

open Classical in
private lemma main_proof :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)),
      Disjoint (gershUnion A S) (gershUnion A Sᶜ) →
      (A.charpoly.roots.filter (fun z => z ∈ gershUnion A S)).card = S.card := by
  intro n A S hdisj
  let U : Set ℂ := gershUnion A S
  let V : Set ℂ := gershUnion A Sᶜ
  have hU_compact : IsCompact U := by
    apply S.isCompact_biUnion
    intro i _
    exact isCompact_closedBall _ _
  have hV_compact : IsCompact V := by
    apply (Sᶜ).isCompact_biUnion
    intro i _
    exact isCompact_closedBall _ _
  have hroots_in_UV : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ (homotMat A t).charpoly.roots,
      z ∈ U ∨ z ∈ V := by
    intro t ht z hz
    obtain ⟨i, hi⟩ := gershgorin_first (homotMat A t) hz
    have hsub : gershDisk (homotMat A t) i ⊆ gershDisk A i := by
      intro w hw
      rw [gershDisk, Metric.mem_closedBall] at hw ⊢
      have hdiag : homotMat A t i i = A i i := by simp [homotMat]
      rw [hdiag] at hw
      refine le_trans hw ?_
      apply Finset.sum_le_sum
      intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [homotMat, Matrix.of_apply, hne, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      exact mul_le_of_le_one_left (norm_nonneg _) habs
    have hiA : z ∈ gershDisk A i := hsub hi
    by_cases hiS : i ∈ S
    · left; exact Set.mem_biUnion hiS hiA
    · right; exact Set.mem_biUnion (Finset.mem_compl.mpr hiS) hiA
  let N : ℝ → ℕ := fun t =>
    ((homotMat A t).charpoly.roots.filter (fun z => z ∈ U)).card
  -- Prove N is ContinuousOn [0, 1] (into discrete ℕ), i.e. locally constant on [0, 1]
  have hN_cont : ContinuousOn N (Set.Icc (0 : ℝ) 1) := by
    intro t0 ht0
    rw [ContinuousWithinAt, nhds_discrete, Filter.tendsto_pure]
    by_contra hnot
    -- Extract a sequence s_m → t0 in [0, 1] with N (s_m) ≠ N t0
    have hseq : ∀ m : ℕ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
        dist s t0 < (1 : ℝ) / ((m : ℝ) + 1) ∧ N s ≠ N t0 := by
      intro m
      by_contra hno
      apply hnot
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨(1 : ℝ) / ((m : ℝ) + 1), by positivity, fun s hs hmem => ?_⟩
      by_contra hne
      exact hno ⟨s, hmem, hs, hne⟩
    choose s hs_mem hs_dist hs_ne using hseq
    have hs_tendsto : Filter.Tendsto s Filter.atTop (nhds t0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      refine ⟨M, fun m hm => ?_⟩
      have h1 : dist (s m) t0 < 1 / ((m : ℝ) + 1) := hs_dist m
      have hm1 : (1 : ℝ) / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        have h2 : 1 / ε < (m : ℝ) + 1 := lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ_of_le hm)
        rwa [div_lt_iff₀ hε, mul_comm] at h2
      exact lt_trans h1 hm1
    -- Pigeonhole: N (s m) ≤ n, so some k' ≠ N t0 occurs infinitely often
    have hN_le : ∀ t : ℝ, N t < n + 1 := by
      intro t
      have hle : N t ≤ (homotMat A t).charpoly.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
      have hcard : (homotMat A t).charpoly.roots.card ≤ n := by
        have hdeg : (homotMat A t).charpoly.natDegree = n := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact le_trans (Polynomial.card_roots' _) (le_of_eq hdeg)
      omega
    obtain ⟨kFin, hkInf⟩ := Finite.exists_infinite_fiber (fun m : ℕ => (⟨N (s m), hN_le (s m)⟩ : Fin (n + 1)))
    let k' : ℕ := kFin.val
    have hkSetInf : {m : ℕ | N (s m) = k'}.Infinite := by
      refine (Set.infinite_coe_iff.mp hkInf).mono ?_
      intro m hm
      exact congrArg Fin.val hm
    let φ : ℕ → ℕ := Nat.nth (fun m => N (s m) = k')
    have hφ_strict : StrictMono φ := Nat.nth_strictMono hkSetInf
    have hφ_eq : ∀ m, N (s (φ m)) = k' := fun m => Nat.nth_mem_of_infinite hkSetInf m
    have hk'_ne : k' ≠ N t0 := by
      rw [← hφ_eq 0]; exact hs_ne (φ 0)
    -- Factor each charpoly at s (φ m) into k' roots in U and (n - k') roots in V
    have hfact : ∀ m : ℕ, ∃ (u : Fin k' → ℂ) (v : Fin (n - k') → ℂ),
        (∀ i, u i ∈ U) ∧ (∀ j, v j ∈ V) ∧
        (homotMat A (s (φ m))).charpoly =
          (∏ i : Fin k', (Polynomial.X - Polynomial.C (u i))) *
          (∏ j : Fin (n - k'), (Polynomial.X - Polynomial.C (v j))) := by
      intro m
      let p := (homotMat A (s (φ m))).charpoly
      have hmon : p.Monic := Matrix.charpoly_monic _
      have htot : p.roots.card = n := by
        rw [(Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hcardU : (p.roots.filter (fun z => z ∈ U)).card = k' := hφ_eq m
      have hcardV : (p.roots.filter (fun z => z ∉ U)).card = n - k' := by
        have hadd := congrArg Multiset.card (Multiset.filter_add_not (fun z => z ∈ U) p.roots)
        rw [Multiset.card_add, hcardU, htot] at hadd
        omega
      obtain ⟨u, huU, hu_prod⟩ := exists_tuple_of_multiset hcardU (fun z hz => (Multiset.mem_filter.mp hz).2)
      obtain ⟨v, hvV, hv_prod⟩ := exists_tuple_of_multiset hcardV (fun z hz => by
        rcases Multiset.mem_filter.mp hz with ⟨hzr, hznU⟩
        rcases hroots_in_UV (s (φ m)) (hs_mem (φ m)) z hzr with hU | hV
        · exact absurd hU hznU
        · exact hV)
      refine ⟨u, v, huU, hvV, ?_⟩
      rw [← hu_prod, ← hv_prod, ← prod_roots_filter_split, ← eq_prod_roots_of_monic p hmon]
    choose u v huU hvV hchar_eq using hfact
    -- Compactness of U^{k'} × V^{n - k'} gives a convergent subsequence (u (ψ m), v (ψ m)) → (u*, v*)
    let Kset : Set ((Fin k' → ℂ) × (Fin (n - k') → ℂ)) :=
      (Set.univ.pi fun _ : Fin k' => U) ×ˢ (Set.univ.pi fun _ : Fin (n - k') => V)
    have hK_compact : IsCompact Kset :=
      (isCompact_univ_pi fun _ => hU_compact).prod (isCompact_univ_pi fun _ => hV_compact)
    have huv_mem : ∀ m, (u m, v m) ∈ Kset :=
      fun m => ⟨fun i _ => huU m i, fun j _ => hvV m j⟩
    obtain ⟨⟨u_lim, v_lim⟩, huv_lim_mem, ψ, hψ_strict, huv_tendsto⟩ :=
      hK_compact.tendsto_subseq huv_mem
    have hu_lim : ∀ i, u_lim i ∈ U := fun i => huv_lim_mem.1 i trivial
    have hv_lim : ∀ j, v_lim j ∈ V := fun j => huv_lim_mem.2 j trivial
    -- Pass to the limit in every coefficient of charpoly
    let Q_lim : ℂ[X] :=
      (∏ i : Fin k', (Polynomial.X - Polynomial.C (u_lim i))) *
      (∏ j : Fin (n - k'), (Polynomial.X - Polynomial.C (v_lim j)))
    have hchar_lim : (homotMat A t0).charpoly = Q_lim := by
      ext d
      have ht1 : Filter.Tendsto (fun m => (homotMat A (s (φ (ψ m)))).charpoly.coeff d)
          Filter.atTop (nhds ((homotMat A t0).charpoly.coeff d)) := by
        have hcomp : Filter.Tendsto (fun m => s (φ (ψ m))) Filter.atTop (nhds t0) :=
          hs_tendsto.comp (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop)
        exact ((continuous_coeff_charpoly_homot A d).tendsto t0).comp hcomp
      have ht2 : Filter.Tendsto (fun m => (homotMat A (s (φ (ψ m)))).charpoly.coeff d)
          Filter.atTop (nhds (Q_lim.coeff d)) := by
        have hcont_prod : Continuous (fun p : (Fin k' → ℂ) × (Fin (n - k') → ℂ) =>
            ((∏ i : Fin k', (Polynomial.X - Polynomial.C (p.1 i))) *
             (∏ j : Fin (n - k'), (Polynomial.X - Polynomial.C (p.2 j)))).coeff d) :=
          continuous_coeff_mul
            (fun r => (continuous_coeff_prod_linear r).comp continuous_fst)
            (fun r => (continuous_coeff_prod_linear r).comp continuous_snd) d
        have ht := (hcont_prod.tendsto (u_lim, v_lim)).comp huv_tendsto
        refine ht.congr fun m => ?_
        exact congrArg (fun P => P.coeff d) (hchar_eq (ψ m)).symm
      exact tendsto_nhds_unique ht1 ht2
    -- Count roots of Q_lim in U: must be k', contradicting k' ≠ N t0
    have hcount_lim : N t0 = k' := by
      show ((homotMat A t0).charpoly.roots.filter (fun z => z ∈ U)).card = k'
      rw [hchar_lim]
      have hQ_roots : Q_lim.roots = Finset.univ.val.map u_lim + Finset.univ.val.map v_lim := by
        rw [Polynomial.roots_mul]
        · rw [roots_prod_linear, roots_prod_linear]
        · apply mul_ne_zero
          · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
          · exact Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _
      rw [hQ_roots, Multiset.filter_add, Multiset.card_add]
      have hfiltU : (Finset.univ.val.map u_lim).filter (fun z => z ∈ U) = Finset.univ.val.map u_lim := by
        rw [Multiset.filter_eq_self]
        intro z hz
        rcases Multiset.mem_map.mp hz with ⟨i, _, rfl⟩
        exact hu_lim i
      have hfiltV : (Finset.univ.val.map v_lim).filter (fun z => z ∈ U) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro z hz
        rcases Multiset.mem_map.mp hz with ⟨j, _, rfl⟩
        exact Set.disjoint_right.mp hdisj (hv_lim j)
      rw [hfiltU, hfiltV, Multiset.card_zero, add_zero, Multiset.card_map, Finset.card_val, Finset.card_fin]
    exact hk'_ne hcount_lim.symm
  -- Since [0, 1] is preconnected and N is ContinuousOn [0, 1] into discrete ℕ, N 1 = N 0
  have himg_pre : IsPreconnected (N '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image N hN_cont
  have hN1_eq_N0 : N 1 = N 0 := by
    by_contra hne
    have hcov : N '' Set.Icc (0 : ℝ) 1 ⊆ ({N 0} : Set ℕ) ∪ ({N 0} : Set ℕ)ᶜ := by
      intro x _; by_cases hx : x = N 0 <;> simp [hx]
    have h0mem : (N '' Set.Icc (0 : ℝ) 1 ∩ {N 0}).Nonempty :=
      ⟨N 0, ⟨0, ⟨le_refl 0, by norm_num⟩, rfl⟩, rfl⟩
    have h1mem : (N '' Set.Icc (0 : ℝ) 1 ∩ ({N 0} : Set ℕ)ᶜ).Nonempty :=
      ⟨N 1, ⟨1, ⟨by norm_num, le_refl 1⟩, rfl⟩, hne⟩
    obtain ⟨x, _, hx1, hx2⟩ :=
      himg_pre {N 0} ({N 0}ᶜ) (isOpen_discrete _) (isOpen_discrete _) hcov h0mem h1mem
    exact hx2 hx1
  have hB1 : homotMat A 1 = A := by
    ext i j
    by_cases hij : i = j <;> simp [homotMat, hij]
  have hB0 : homotMat A 0 = Matrix.diagonal (fun i => A i i) := by
    ext i j
    by_cases hij : i = j <;> simp [homotMat, hij]
  have hN1 : N 1 = (A.charpoly.roots.filter (fun z => z ∈ U)).card := by
    simp [N, hB1]
  have hN0 : N 0 = S.card := by
    simp only [N, hB0]
    have hcp0 : (Matrix.diagonal (fun i : Fin n => A i i)).charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (A i i)) := by
      rw [Matrix.charpoly_diagonal]
    rw [hcp0, roots_prod_linear]
    have hfilt : (Finset.univ.val.map fun i : Fin n => A i i).filter (fun z => z ∈ U) =
        S.val.map (fun i : Fin n => A i i) := by
      rw [Multiset.filter_map]
      congr 1
      ext i
      rw [Multiset.count_filter]
      by_cases hi : i ∈ S
      · have hmem : A i i ∈ U := by
          refine Set.mem_biUnion hi ?_
          rw [gershDisk, Metric.mem_closedBall, dist_self]
          exact Finset.sum_nonneg fun j _ => norm_nonneg _
        have hc1 : Multiset.count i S.val = 1 := Multiset.count_eq_one_of_mem S.nodup hi
        simp [hmem, hc1]
      · have hnmem : A i i ∉ U := by
          apply Set.disjoint_right.mp hdisj
          refine Set.mem_biUnion (Finset.mem_compl.mpr hi) ?_
          rw [gershDisk, Metric.mem_closedBall, dist_self]
          exact Finset.sum_nonneg fun j _ => norm_nonneg _
        have hc0 : Multiset.count i S.val = 0 := Multiset.count_eq_zero.mpr hi
        simp [hnmem, hc0]
    rw [hfilt, Multiset.card_map, Finset.card_val]
  rw [← hN1, hN1_eq_N0, hN0]

end OMA.P_mo_403644

theorem OMA.solution : type_of% @OMA.S_mo_403644.main := OMA.P_mo_403644.main_proof
