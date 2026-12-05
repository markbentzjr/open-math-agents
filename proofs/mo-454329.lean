import OMAStatements.S_mo_454329

open OMA.S_mo_454329

private theorem signAdd :
    ∀ k l : Label, ∀ i, signs (k+l) i = signs k i*signs l i := by
  unfold signs
  decide +kernel

private theorem parityAdd :
    ∀ k l : Label, ∀ i, parity (k+l) i = parity k i+parity l i := by
  unfold parity
  decide +kernel

private theorem signSquare :
    ∀ k : Label, ∀ i, signs k i*signs k i=1 := by
  unfold signs
  decide +kernel

private theorem signCast :
    ∀ k : Label, ∀ i, ((signs k i : ℤ):ZMod 2)=1 := by
  unfold signs
  decide +kernel

private theorem fixedAxis :
    ∀ k : Label, k ≠ 0 → ∃ i, signs k i=1 ∧ parity k i=1 := by
  unfold signs parity
  decide +kernel

private theorem signZero : ∀ i, signs 0 i=1 := by
  unfold signs
  decide +kernel

private theorem parityZero : ∀ i, parity 0 i=0 := by
  unfold parity
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_454329.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    refine ⟨fun i => (parity k i).val,?_⟩
    intro i
    simpa using (ZMod.natCast_val (parity k i))
  · intro u
    unfold admissible
    simp only [parityZero,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat]
  · intro k l u v hu hv
    constructor
    · intro i
      change ((signs k i*v i+u i : ℤ):ZMod 2)=parity (k+l) i
      rw [Int.cast_add,Int.cast_mul,signCast,one_mul,hv i,hu i,parityAdd,add_comm]
    · funext x i
      simp only [Function.comp_def,act,composeTranslation,signAdd]
      ring
  · intro k u hu
    have hn : ∀ a : ZMod 2, -a=a := by decide +kernel
    refine ⟨?_,?_,?_⟩
    · intro i
      change ((-signs k i*u i : ℤ):ZMod 2)=parity k i
      rw [Int.cast_mul,Int.cast_neg,signCast,hu i,hn,one_mul]
    · funext x i
      simp only [Function.comp_def,id,act,inverseTranslation]
      calc
        _ = (signs k i*signs k i)*x i := by linear_combination -(u i)*signSquare k i
        _ = _ := by rw [signSquare,one_mul]
    · funext x i
      simp only [Function.comp_def,id,act,inverseTranslation]
      calc
        _ = (signs k i*signs k i)*x i := by ring
        _ = _ := by rw [signSquare,one_mul]
  · intro k u hu hne n hn he
    have hex : ∃ i, signs k i=1 ∧ u i≠0 := by
      by_cases hk : k=0
      · have hnu : u ≠ 0 := hne.resolve_left (not_not_intro hk)
        have hex : ∃ i, u i≠0 := by
          by_contra! h
          exact hnu (funext h)
        obtain ⟨i,hi⟩ := hex
        exact ⟨i,by rw [hk,signZero],hi⟩
      · obtain ⟨i,hi,hp⟩ := fixedAxis k hk
        refine ⟨i,hi,?_⟩
        intro hz
        have e := hu i
        rw [hz,hp] at e
        exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (by simpa using e)
    obtain ⟨i,hi,hne'⟩ := hex
    have hm (n : ℕ) : ((act k u)^[n] (0:Point)) i = (n:ℤ)*u i := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        simp only [act,hi,one_mul,ih,Nat.cast_succ]
        ring
    have H := hm n
    rw [he] at H
    exact mul_ne_zero (by exact_mod_cast hn.ne') hne' H.symm