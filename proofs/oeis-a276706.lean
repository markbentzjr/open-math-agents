import OMAStatements.S_oeis_a276706

open OMA.S_oeis_a276706 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276706.main) := fun ⟨h, _⟩ => by
  have q {k m : ℕ} (hm : IsRecord m) (hc : Nat.count IsRecord m = k) : a (k + 1) = m := hc ▸ Nat.nth_count hm
  have := h 5 (by omega)
  rw [q (k := 4) (m := 6) (by decide) (by decide), q (k := 3) (m := 5) (by decide) (by decide),
    q (k := 2) (m := 4) (by decide) (by decide), q (k := 1) (m := 2) (by decide) (by decide)] at this
  norm_num at this
