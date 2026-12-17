import OMAReductions.R_mo_339013_R1

open scoped TensorProduct InnerProductSpace
open CategoryTheory

namespace OMA.Virasoro

open OMA.S_mo_339013

noncomputable section

private lemma desc_mem {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : ℤ → Module.End ℂ V) (v : V) (w : List ℕ) :
    descendant L v w ∈ cyclic L v :=
  Submodule.subset_span ⟨w, rfl⟩

private lemma cyclic_closed {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : ℤ → Module.End ℂ V) (c h : ℝ) (v : V)
    (rel : ∀ m n x, L m (L n x) - L n (L m x) =
      ((m : ℂ) - (n : ℂ)) • L (m + n) x + (centralTerm m n * (c : ℂ)) • x)
    (kill : ∀ n : ℤ, 0 < n → L n v = 0) (energy : L 0 v = (h : ℂ) • v) :
    ∀ n x, x ∈ cyclic L v → L n x ∈ cyclic L v := by
  have neg (k : ℕ) (x : V) (hx : x ∈ cyclic L v) :
      L (-(k : ℤ) - 1) x ∈ cyclic L v := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨w, rfl⟩ := hy
        exact desc_mem L v (k :: w)
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
    | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
  have gen (w : List ℕ) (n : ℤ) : L n (descendant L v w) ∈ cyclic L v := by
    induction w generalizing n with
    | nil =>
        change L n v ∈ cyclic L v
        rcases lt_trichotomy n 0 with hn | rfl | hn
        · have hk : -(((-n - 1).toNat : ℕ) : ℤ) - 1 = n := by omega
          rw [← hk]
          exact neg _ _ (desc_mem L v [])
        · rw [energy]
          exact Submodule.smul_mem _ _ (desc_mem L v [])
        · rw [kill n hn]
          exact Submodule.zero_mem _
    | cons k w ih =>
        let j : ℤ := -(k : ℤ) - 1
        change L n (L j (descendant L v w)) ∈ cyclic L v
        rw [sub_eq_iff_eq_add.mp (rel n j (descendant L v w))]
        exact Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (ih _))
            (Submodule.smul_mem _ _ (desc_mem L v w))) (neg k _ (ih n))
  intro n x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact gen w n
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx

private lemma desc_map {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] {L : ℤ → Module.End ℂ V}
    {K : ℤ → Module.End ℂ U} (f : V →ₗ[ℂ] U)
    (hf : ∀ n x, f (L n x) = K n (f x)) (v : V) (w : List ℕ) :
    f (descendant L v w) = descendant K (f v) w := by
  induction w with
  | nil => rfl
  | cons n w ih => simp only [descendant, hf, ih]

private def sumModes {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (L : ℤ → Module.End ℂ V)
    (K : ℤ → Module.End ℂ U) (n : ℤ) : Module.End ℂ (V ⊗[ℂ] U) :=
  (L n).rTensor U + (K n).lTensor V

private lemma sum_tmul {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (L : ℤ → Module.End ℂ V)
    (K : ℤ → Module.End ℂ U) (n : ℤ) (x : V) (y : U) :
    sumModes L K n (x ⊗ₜ[ℂ] y) = (L n x ⊗ₜ[ℂ] y) + (x ⊗ₜ[ℂ] K n y) := by
  simp [sumModes]

private lemma tensor_pure (X Y : HighestWeightModule) (n : ℤ) (x : X.V) (y : Y.V) :
    tensorModes X Y n (x ⊗ₜ[ℂ] y) = (X.L n x ⊗ₜ[ℂ] y) + (x ⊗ₜ[ℂ] Y.L n y) :=
  sum_tmul X.L Y.L n x y

private lemma tensor_rel (X Y : HighestWeightModule) (m n : ℤ) (z : X.V ⊗[ℂ] Y.V) :
    tensorModes X Y m (tensorModes X Y n z) - tensorModes X Y n (tensorModes X Y m z) =
      ((m : ℂ) - (n : ℂ)) • tensorModes X Y (m + n) z +
        (centralTerm m n * ((X.c + Y.c : ℝ) : ℂ)) • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      simp only [tensor_pure, map_add]
      rw [sub_eq_iff_eq_add.mp (X.relations m n x), sub_eq_iff_eq_add.mp (Y.relations m n y)]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, Complex.ofReal_add]
      module
  | add z w hz hw =>
      simp only [map_add, smul_add]
      convert congrArg₂ (· + ·) hz hw using 1 <;> abel

private lemma tensor_adj (X Y : HighestWeightModule) (n : ℤ) (z w : X.V ⊗[ℂ] Y.V) :
    ⟪tensorModes X Y n z, w⟫_ℂ = ⟪z, tensorModes X Y (-n) w⟫_ℂ := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x' y' =>
          simp only [tensor_pure, inner_add_left, inner_add_right, TensorProduct.inner_tmul,
            X.adjoint, Y.adjoint]
      | add w w' hw hw' => simp only [map_add, inner_add_right, hw, hw']
  | add z z' hz hz' => simp only [map_add, inner_add_left, hz, hz']

private def tensorTop (X Y : HighestWeightModule) : X.V ⊗[ℂ] Y.V :=
  X.topVector ⊗ₜ[ℂ] Y.topVector

private lemma tensor_kill (X Y : HighestWeightModule) (n : ℤ) (hn : 0 < n) :
    tensorModes X Y n (tensorTop X Y) = 0 := by
  simp [tensorTop, tensor_pure, X.positive_kills n hn, Y.positive_kills n hn]

private lemma tensor_energy (X Y : HighestWeightModule) :
    tensorModes X Y 0 (tensorTop X Y) = ((X.h + Y.h : ℝ) : ℂ) • tensorTop X Y := by
  simp [tensorTop, tensor_pure, X.energy_top, Y.energy_top, TensorProduct.smul_tmul',
    Complex.ofReal_add, add_smul]

private def tensorSpan (X Y : HighestWeightModule) : Submodule ℂ (X.V ⊗[ℂ] Y.V) :=
  cyclic (tensorModes X Y) (tensorTop X Y)

private def restrictedModes (X Y : HighestWeightModule) (n : ℤ) :
    Module.End ℂ (tensorSpan X Y) :=
  (tensorModes X Y n).restrict (fun x hx =>
    cyclic_closed _ _ _ _ (tensor_rel X Y) (tensor_kill X Y) (tensor_energy X Y) n x hx)

private def restrictedTop (X Y : HighestWeightModule) : tensorSpan X Y :=
  ⟨tensorTop X Y, desc_mem _ _ []⟩

private def tensor (X Y : HighestWeightModule) : HighestWeightModule where
  V := tensorSpan X Y
  L := restrictedModes X Y
  c := X.c + Y.c
  relations m n z := Subtype.ext (tensor_rel X Y m n (z : X.V ⊗[ℂ] Y.V))
  adjoint n z w := tensor_adj X Y n (z : X.V ⊗[ℂ] Y.V) (w : X.V ⊗[ℂ] Y.V)
  h := X.h + Y.h
  topVector := restrictedTop X Y
  top_ne_zero := by
    intro h
    have hz : tensorTop X Y = 0 := congrArg Subtype.val h
    have hn := congrArg norm hz
    simp [tensorTop, TensorProduct.norm_tmul, mul_eq_zero, X.top_ne_zero, Y.top_ne_zero] at hn
  positive_kills n hn := Subtype.ext (tensor_kill X Y n hn)
  energy_top := Subtype.ext (tensor_energy X Y)
  generated := by
    apply top_unique
    intro x _
    let j := (tensorSpan X Y).subtype
    have hj : ∀ n z, j (restrictedModes X Y n z) = tensorModes X Y n (j z) :=
      fun _ _ => rfl
    have hmap (z) (hz : z ∈ tensorSpan X Y) :
        ∃ y ∈ cyclic (restrictedModes X Y) (restrictedTop X Y), j y = z := by
      induction hz using Submodule.span_induction with
      | mem z hz =>
          obtain ⟨w, rfl⟩ := hz
          exact ⟨_, desc_mem _ _ w, desc_map j hj (restrictedTop X Y) w⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
      | add z w _ _ hz hw =>
          obtain ⟨a, ha, rfl⟩ := hz
          obtain ⟨b, hb, rfl⟩ := hw
          exact ⟨a + b, Submodule.add_mem _ ha hb, map_add _ _ _⟩
      | smul a z _ hz =>
          obtain ⟨b, hb, rfl⟩ := hz
          exact ⟨a • b, Submodule.smul_mem _ a hb, map_smul _ _ _⟩
    obtain ⟨y, hy, he⟩ := hmap x.1 x.2
    exact (Subtype.ext he : y = x) ▸ hy

private def incl (X Y : HighestWeightModule) :
    (tensor X Y).V →ₗ[ℂ] (X.V ⊗[ℂ] Y.V) :=
  (tensorSpan X Y).subtype

private lemma incl_injective (X Y : HighestWeightModule) : Function.Injective (incl X Y) :=
  Subtype.val_injective

private lemma incl_tensor (X Y : HighestWeightModule) :
    IsCyclicTensor X Y (tensor X Y) (incl X Y) :=
  ⟨incl_injective X Y, rfl, fun _ _ => rfl, Submodule.range_subtype _, rfl, rfl⟩

end
end OMA.Virasoro

-- Step H2 of mo-339013.R1: the cyclic Cartan summand is the root's `tensor X Y` with inclusion
-- `incl X Y` into X.V ⊗ Y.V; its IsCyclicTensor property is the root's accepted lemma `incl_tensor`
-- (the same witness the root passes in its final `refine`).
theorem OMA.solution : OMA.R_mo_339013_R1.H2 := by
  intro X Y
  exact ⟨OMA.Virasoro.tensor X Y, OMA.Virasoro.incl X Y, OMA.Virasoro.incl_tensor X Y⟩
