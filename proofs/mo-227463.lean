import OMAStatements.S_mo_227463

namespace MaskRank
open OMA.S_mo_227463

private theorem weighted {N M T} (B : Fin T → Fin M → Bool) (X : Fin N → Fin T → ℝ)
    {c : Fin T → ℝ} (hc : kernelVector (stack B X) c) (v : Fin M → ℝ) :
    kernelVector X (fun t => maskValue B v t * c t) := by
  intro i
  calc
    _ = ∑ t, ∑ j, (if B t j then v j else 0) * (X i t * c t) := by
      apply Finset.sum_congr rfl
      intro t _
      unfold maskValue
      rw [← Finset.sum_mul]
      ring
    _ = ∑ j, v j * (∑ t, stack B X (j,i) t * c t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      cases h : B t j <;> simp [stack,h]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hc (j,i),mul_zero]

private theorem sufficient {N M T} (B : Fin T → Fin M → Bool) (X : Fin N → Fin T → ℝ)
    (hx : generalPosition X) (hc : separates B N) : fullRank (stack B X) := by
  classical
  intro c hk a
  by_contra ha
  let S := Finset.univ.filter (fun t => c t ≠ 0)
  have mem (t) : t ∈ S ↔ c t ≠ 0 := by simp [S]
  obtain ⟨v,U,hU,⟨t,ht,hv⟩,hz⟩ := hc S ⟨a,(mem a).mpr ha⟩
  have outside (s) (hs : s ∉ U) : maskValue B v s * c s = 0 := by
    by_cases hm : s ∈ S
    · simp [hz s hm hs]
    · have h0 : c s = 0 := by simpa [S] using hm
      simp [h0]
  exact (mul_ne_zero hv ((mem t).mp ht)) (hx U hU _ outside (weighted B X hk v) t)

private theorem planeGP {T} (X : Fin 2 → Fin T → ℝ)
    (hdet : ∀ i j, i ≠ j → X 0 i * X 1 j - X 1 i * X 0 j ≠ 0) : generalPosition X := by
  classical
  intro U hU c hsup hker t
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hU
  have eqn (r : Fin 2) : X r i * c i + X r j * c j = 0 := by
    rw [← Finset.sum_pair hij (f := fun t => X r t * c t)]
    calc
      _ = ∑ t, X r t * c t := Finset.sum_subset (Finset.subset_univ _) (by
        intro u _ hu
        simp [hsup u hu])
      _ = 0 := hker r
  have hi : c i = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (hdet i j hij)
    linear_combination (X 1 j) * eqn 0 - (X 0 j) * eqn 1
  have hj : c j = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (hdet i j hij)
    linear_combination (X 0 i) * eqn 1 - (X 1 i) * eqn 0
  by_cases e : t = i
  · simpa [e] using hi
  by_cases f : t = j
  · simpa [f] using hj
  exact hsup t (by simp [e,f])

private def B : Fin 6 → Fin 4 → Bool :=
  ![![true,false,false,true], ![false,true,false,false], ![false,false,true,false],
    ![true,true,false,true], ![true,false,true,true], ![false,true,true,false]]
private def X : Fin 2 → Fin 6 → ℝ := ![![1,1,1,1,1,1], ![1,2,3,4,5,6]]
private def Y : Fin 2 → Fin 6 → ℝ := ![![-2,-3,-3,1,1,2], ![-4,-2,-4,1,3,1]]

private theorem goodX : generalPosition X := by
  apply planeGP
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [X] at *

private theorem goodY : generalPosition Y := by
  apply planeGP
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [Y] at *

private theorem rankX : fullRank (stack B X) := by
  intro c hk t
  have a := hk (0,0)
  have b := hk (0,1)
  have d := hk (1,0)
  have e := hk (1,1)
  have f := hk (2,0)
  have g := hk (2,1)
  norm_num [stack,B,X,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at a b d e f g
  change c 0 + (c 3 + c 4) = 0 at a
  change c 0 + (4*c 3 + 5*c 4) = 0 at b
  change c 1 + (c 3 + c 5) = 0 at d
  change 2*c 1 + (4*c 3 + 6*c 5) = 0 at e
  change c 2 + (c 4 + c 5) = 0 at f
  change 3*c 2 + (5*c 4 + 6*c 5) = 0 at g
  fin_cases t
  · change c 0 = 0
    linarith
  · change c 1 = 0
    linarith
  · change c 2 = 0
    linarith
  · change c 3 = 0
    linarith
  · change c 4 = 0
    linarith
  · change c 5 = 0
    linarith

private theorem rankY : ¬ fullRank (stack B Y) := by
  intro h
  have hk : kernelVector (stack B Y) (fun _ => 1) := by
    rintro ⟨j,i⟩
    fin_cases j <;> fin_cases i <;> norm_num [stack,B,Y,Fin.sum_univ_succ]
  exact one_ne_zero (h _ hk 0)

theorem result : type_of% @OMA.S_mo_227463.main :=
  ⟨fun _ _ _ B X _ _ hx hc => sufficient B X hx hc,
   ⟨2,4,6,B,X,Y,by decide,by decide,goodX,goodY,rankX,rankY⟩⟩

end MaskRank

theorem OMA.solution : type_of% @OMA.S_mo_227463.main := MaskRank.result

