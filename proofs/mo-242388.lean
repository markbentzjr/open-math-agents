import OMAStatements.S_mo_242388

open OMA.S_mo_242388

private theorem groupAssignments {n : ℕ} (g : Assignment n) (w : Assignment n → ℕ) :
    (∑ f : Assignment n, w (g ∘ f)) =
    ∑ y : Assignment n, (∏ j, load g (y j)) * w y := by
  classical
  have fibers (y : Assignment n) :
      Fintype.card {f : Assignment n // g ∘ f = y} = ∏ j, load g (y j) := by
    let e : {f : Assignment n // g ∘ f = y} ≃ (∀ j, {x // g x = y j}) :=
      { toFun := fun f j => ⟨f.val j, congrFun f.property j⟩
        invFun := fun v => ⟨fun j => (v j).val, funext (fun j => (v j).property)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa [load] using Fintype.card_congr e
  calc
    _ = ∑ f : Assignment n, ∑ y : Assignment n, if g ∘ f = y then w y else 0 := by simp
    _ = ∑ y : Assignment n, ∑ f : Assignment n, if g ∘ f = y then w y else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← fibers, Fintype.card_subtype, ← Finset.sum_filter]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_242388.main := by
  classical
  intro n i b k _
  have count (t : ℕ) (g : Assignment n) :
      (∑ s : Fin t → Assignment n, eventCount b k (g ∘ destination t s)) =
      weightedCount b k t g := by
    induction t generalizing g with
    | zero => simp [weightedCount, destination]
    | succ t ih =>
      let e : (Fin (t + 1) → Assignment n) ≃ Assignment n × (Fin t → Assignment n) :=
        { toFun := fun s => (s 0, fun j => s j.succ)
          invFun := fun s => Fin.cons s.1 s.2
          left_inv := fun s => by ext j; cases j using Fin.cases <;> rfl
          right_inv := fun s => by cases s; rfl }
      calc
        _ = ∑ s : Assignment n × (Fin t → Assignment n),
            eventCount b k ((g ∘ s.1) ∘ destination t s.2) :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ f : Assignment n, weightedCount b k t (g ∘ f) := by
          rw [Fintype.sum_prod_type]
          simp_rw [ih]
        _ = _ := groupAssignments g (weightedCount b k t)
  simpa [Fintype.card_fun, ← pow_mul] using
    congrArg (fun z : ℕ => (z : ℚ) / (n : ℚ) ^ (n * i)) (count i id)
