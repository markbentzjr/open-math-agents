import OMAStatements.S_oeis_a260576

open OMA.S_oeis_a260576

theorem OMA.solution : type_of% @OMA.S_oeis_a260576.main := by
  classical
  intro n hn
  let p := Nat.nth IsP
  have hp (i : ℕ) (hi : i ∈ Finset.range n) : IsP (p i) :=
    hn i (Finset.mem_range.mp hi)
  have hc (i : ℕ) (hi : i ∈ Finset.range n) : Nat.count IsP (p i) = i := by
    apply Nat.count_nth
    intro hfin
    by_contra! he
    have hz : p i = 0 := Nat.nth_eq_zero.mpr (Or.inr ⟨hfin, he⟩)
    exact (hp i hi).1.ne_zero hz
  have hd (i : ℕ) (hi : i ∈ Finset.range n) : ∃ m : ℕ, p i = m^2+1 :=
    (hp i hi).2
  let r (i : ℕ) := if h : ∃ m : ℕ, p i = m^2+1 then Nat.find h else 0
  have hr (i : ℕ) (hi : i ∈ Finset.range n) : p i = (r i)^2+1 := by
    simpa only [r, dif_pos (hd i hi)] using Nat.find_spec (hd i hi)
  have hcop : (↑(Finset.range n) : Set ℕ).Pairwise (Function.onFun Nat.Coprime p) := by
    intro i hi j hj hij
    change i ∈ Finset.range n at hi
    change j ∈ Finset.range n at hj
    apply (Nat.Prime.coprime_iff_not_dvd (hp i hi).1).mpr
    intro hdiv
    have he := (Nat.prime_dvd_prime_iff_eq (hp i hi).1 (hp j hj).1).mp hdiv
    exact hij ((hc i hi).symm.trans ((congrArg (Nat.count IsP) he).trans (hc j hj)))
  let z := Nat.chineseRemainderOfFinset r p (Finset.range n)
    (fun i hi => (hp i hi).1.ne_zero) hcop
  have hz (i : ℕ) (hi : i ∈ Finset.range n) : p i ∣ z.val^2+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hm := ((z.property i hi).pow 2).add_right 1
    rw [← hr i hi] at hm
    exact hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have prod_dvd (s : Finset ℕ) (hs : s ⊆ Finset.range n) :
      (∏ i ∈ s, p i) ∣ z.val^2+1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hii : i ∈ Finset.range n := hs (Finset.mem_insert_self _ _)
      have hss : s ⊆ Finset.range n := fun j hj => hs (Finset.mem_insert_of_mem hj)
      have hcop' : (p i).Coprime (∏ j ∈ s, p j) := by
        apply Nat.Coprime.prod_right
        intro j hj
        exact hcop hii (hss hj) (fun he => hi (he ▸ hj))
      exact hcop'.mul_dvd_of_dvd_of_dvd (hz i hii) (ih hss)
  have hne : {k : ℕ | b n ∣ k^2+1}.Nonempty :=
    ⟨z.val, prod_dvd (Finset.range n) (fun _ h => h)⟩
  exact Nat.sInf_mem hne