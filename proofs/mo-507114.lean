import OMAStatements.S_mo_507114

namespace BlockingOrders

open OMA.S_mo_507114

def sizes (n : ℕ) := {k : ℕ | ∃ (A : Type) (P : PartialOrder A) (B : Finset (A × A)),
  Finite A ∧ Nat.card A = n ∧ blocking P.le B ∧ B.card = k}

theorem closure_cases {A : Type} [PartialOrder A] {x y p q : A}
    (h : Relation.TransGen (fun a b => a ≤ b ∨ (a=x ∧ b=y)) p q) :
    p ≤ q ∨ (p ≤ x ∧ y ≤ q) := by
  induction h with
  | single h =>
    rcases h with h | ⟨rfl,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨le_rfl,le_rfl⟩
  | tail _ h ih =>
    rcases h with h | ⟨rfl,rfl⟩
    · exact ih.elim (fun e => Or.inl (e.trans h)) (fun e => Or.inr ⟨e.1,e.2.trans h⟩)
    · exact Or.inr ⟨ih.elim id And.left,le_rfl⟩

theorem lower {n k : ℕ} (h : k ∈ sizes n) : Nat.clog 2 n ≤ k := by
  classical
  obtain ⟨A,P,B,hA,rfl,⟨miss,cover⟩,rfl⟩ := h
  let code (x : A) : Set B := {e | e.val.1 ≤ x}
  have reflectOrder {x y : A} (hxy : code x ⊆ code y) : x ≤ y := by
    by_contra h
    obtain ⟨e,he,path⟩ := cover x y h
    obtain ⟨hp,hq⟩ := (closure_cases path).resolve_left (miss e he)
    have hey : e.1 ≤ y := hxy (show (⟨e,he⟩ : B) ∈ code x from hp)
    exact miss e he (hey.trans hq)
  have inj : Function.Injective code := fun x y e =>
    le_antisymm (reflectOrder e.le) (reflectOrder e.ge)
  apply Nat.clog_le_of_le_pow
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective code inj

theorem family {t k n : ℕ} (F : Finset (Finset (Fin t))) (hF : F.card = n)
    (p q : Fin k → Finset (Fin t))
    (good : ∀ i, p i ∈ F ∧ q i ∈ F ∧ ¬ p i ⊆ q i)
    (cover : ∀ x ∈ F, ∀ y ∈ F, ¬ x ⊆ y → ∃ i, p i ⊆ x ∧ y ⊆ q i) :
    ∃ z ∈ sizes n, z ≤ k := by
  classical
  let edge (i : Fin k) : F × F := (⟨p i,(good i).1⟩,⟨q i,(good i).2.1⟩)
  let B := Finset.univ.image edge
  refine ⟨B.card,⟨F,inferInstance,B,inferInstance,?_,?_,rfl⟩,?_⟩
  · simpa [Nat.card_eq_fintype_card] using hF
  · constructor
    · intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact (good i).2.2
    · intro x y hxy
      obtain ⟨i,hi,hj⟩ := cover x.val x.property y.val y.property hxy
      refine ⟨edge i,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
      let r (a b : F) := a ≤ b ∨ (a = x ∧ b = y)
      have first : Relation.TransGen r (edge i).1 x := .single (Or.inl hi)
      have middle : r x y := Or.inr ⟨rfl,rfl⟩
      have last : r y (edge i).2 := Or.inl hj
      exact (first.tail middle).tail last
  · simpa [B] using (Finset.card_image_le (f := edge) (s := Finset.univ))

theorem upperGeneral (n k : ℕ) (small : 2*k ≤ n) (big : n ≤ 2^k) :
    ∃ z ∈ sizes n, z ≤ k := by
  classical
  let p (i : Fin k) : Finset (Fin k) := {i}
  let q (i : Fin k) : Finset (Fin k) := Finset.univ.erase i
  let initial := Finset.univ.image p ∪ Finset.univ.image q
  have card (f : Fin k → Finset (Fin k)) : (Finset.univ.image f).card ≤ k := by
    simpa using (Finset.card_image_le (f := f) (s := Finset.univ))
  have hi : initial.card ≤ n := (Finset.card_union_le _ _).trans (by linarith [card p,card q])
  obtain ⟨F,hsub,_,hF⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ initial) hi
    (show n ≤ (Finset.univ : Finset (Finset (Fin k))).card by simpa using big)
  apply family F hF p q
  · intro i
    refine ⟨hsub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),?_⟩
    simp [p,q]
  · intro x _ y _ hxy
    obtain ⟨i,hix,hiy⟩ := Finset.not_subset.mp hxy
    exact ⟨i,Finset.singleton_subset_iff.mpr hix,fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => hiy (h ▸ hj),Finset.mem_univ _⟩⟩

theorem double_bound (k : ℕ) (hk : 4 ≤ k) : 2*k ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have e : (k+1)-1 = (k-1)+1 := by omega
    rw [e,pow_succ]
    omega

theorem small0 : ∃ z ∈ sizes 0, z ≤ Nat.clog 2 0 := by
  change ∃ z ∈ sizes 0, z ≤ 0
  let F : Finset (Finset (Fin 3)) := ∅
  let p : Fin 0 → Finset (Fin 3) := Fin.elim0
  let q : Fin 0 → Finset (Fin 3) := Fin.elim0
  exact family F (by decide) p q (by decide) (by decide)

theorem small1 : ∃ z ∈ sizes 1, z ≤ Nat.clog 2 1 := by
  change ∃ z ∈ sizes 1, z ≤ 0
  let F : Finset (Finset (Fin 3)) := {∅}
  let p : Fin 0 → Finset (Fin 3) := Fin.elim0
  let q : Fin 0 → Finset (Fin 3) := Fin.elim0
  exact family F (by decide) p q (by decide) (by decide)

theorem small2 : ∃ z ∈ sizes 2, z ≤ Nat.clog 2 2 := by
  change ∃ z ∈ sizes 2, z ≤ 1
  let F : Finset (Finset (Fin 3)) := {∅,{0}}
  let p : Fin 1 → Finset (Fin 3) := ![{0}]
  let q : Fin 1 → Finset (Fin 3) := ![∅]
  exact family F (by decide) p q (by decide) (by decide)

theorem small3 : ∃ z ∈ sizes 3, z ≤ Nat.clog 2 3 := by
  change ∃ z ∈ sizes 3, z ≤ 2
  let F : Finset (Finset (Fin 3)) := {∅,{0},{1}}
  let p : Fin 2 → Finset (Fin 3) := ![{0},{1}]
  let q : Fin 2 → Finset (Fin 3) := ![{1},{0}]
  exact family F (by decide) p q (by decide) (by decide)

theorem small4 : ∃ z ∈ sizes 4, z ≤ Nat.clog 2 4 := by
  change ∃ z ∈ sizes 4, z ≤ 2
  let F : Finset (Finset (Fin 3)) := {∅,{0},{1},{0,1}}
  let p : Fin 2 → Finset (Fin 3) := ![{0},{1}]
  let q : Fin 2 → Finset (Fin 3) := ![{1},{0}]
  exact family F (by decide) p q (by decide) (by decide)

theorem small5 : ∃ z ∈ sizes 5, z ≤ Nat.clog 2 5 := by
  change ∃ z ∈ sizes 5, z ≤ 3
  let F : Finset (Finset (Fin 3)) := {∅,{0},{1},{0,1},{0,1,2}}
  let p : Fin 3 → Finset (Fin 3) := ![{0},{1},{0,1,2}]
  let q : Fin 3 → Finset (Fin 3) := ![{1},{0},{0,1}]
  exact family F (by decide) p q (by decide) (by decide)

theorem upper (n : ℕ) : ∃ z ∈ sizes n, z ≤ Nat.clog 2 n := by
  by_cases h : n < 6
  · interval_cases n <;> first | exact small0 | exact small1 | exact small2 | exact small3 | exact small4 | exact small5
  let k := Nat.clog 2 n
  apply upperGeneral n k _ (Nat.le_pow_clog (by decide) n)
  by_cases hk : k < 4
  · omega
  · have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := n) (by omega)
    exact (double_bound k (by omega)).trans (Nat.le_of_lt hlt)

end BlockingOrders

open BlockingOrders

theorem OMA.solution : type_of% @OMA.S_mo_507114.main := by
  intro n
  change IsLeast (sizes n) _
  obtain ⟨z,hz,hsmall⟩ := upper n
  exact ⟨le_antisymm hsmall (lower hz) ▸ hz, fun _ => lower⟩
