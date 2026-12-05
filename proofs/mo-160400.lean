import OMAStatements.S_mo_160400

namespace OMA.P160400

/-- The star with edge multiplicities 1, 2, 2, 3. -/
def m0 (z : Sym2 (Fin 5)) : ℕ :=
  if z = s(0, 1) then 1 else if z = s(0, 2) ∨ z = s(0, 3) then 2 else if z = s(0, 4) then 3 else 0

lemma m0_vals : ∀ e, m0 e = 0 ∨ m0 e = 1 ∨ m0 e = 2 ∨ m0 e = 3 := by
  intro e; unfold m0; split_ifs <;> simp

lemma m0_loop : ∀ i, m0 s(i, i) = 0 := by decide

lemma m0_le : ∀ e, m0 e ≤ 3 := by decide

lemma card2 : (Finset.univ.filter (fun e => m0 e = 2)).card = 2 := by decide

lemma card1 : (Finset.univ.filter (fun e => m0 e = 1)).card = 1 := by decide

end OMA.P160400

open OMA.S_mo_160400 OMA.P160400 in
theorem OMA.solution : type_of% @OMA.S_mo_160400.main := by
  classical
  intro h
  obtain ⟨N, H, C, φ, hC, -, hmap, hsum⟩ :=
    h 5 m0 3 m0_loop m0_le ⟨s(0, 4), by decide⟩ ⟨s(0, 1), by decide⟩
  let E : Finset (Sym2 (Fin N)) := H.edgeSet.toFinset
  let cnt : Fin C → Sym2 (Fin N) → ℕ → ℕ := fun c f v =>
    ((Finset.univ.filter (fun e => m0 e = v)).filter (fun e => Sym2.map (φ c) e = f)).card
  have hsplit : ∀ c f, ∑ e ∈ Finset.univ.filter (fun e => Sym2.map (φ c) e = f), m0 e =
      cnt c f 1 + 2 * cnt c f 2 + 3 * cnt c f 3 := by
    intro c f
    have hpt : ∀ e, m0 e = (if m0 e = 1 then 1 else 0) + 2 * (if m0 e = 2 then 1 else 0) +
        3 * (if m0 e = 3 then 1 else 0) := by
      intro e
      rcases m0_vals e with h0 | h0 | h0 | h0 <;> simp [h0]
    have hc : ∀ v, ((Finset.univ.filter (fun e => Sym2.map (φ c) e = f)).filter
        (fun e => m0 e = v)).card = cnt c f v := fun v => by
      simp only [cnt]; rw [Finset.filter_comm]
    rw [Finset.sum_congr rfl (fun e _ => hpt e), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.sum_boole]
    simp only [Nat.cast_id]
    rw [hc 1, hc 2, hc 3]
  have hfib : ∀ c v, v ≠ 0 →
      (Finset.univ.filter (fun e => m0 e = v)).card = ∑ f ∈ E, cnt c f v := by
    intro c v hv
    apply Finset.card_eq_sum_card_fiberwise
    intro e he
    have he' : m0 e = v := by simpa using he
    have h7 := hmap c e (by omega)
    simpa [E] using h7
  have hB : ∀ f ∈ E, ∑ c, cnt c f 2 ≤ ∑ c, cnt c f 1 := by
    intro f hf
    have h3 := hsum f (by simpa [E] using hf)
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    omega
  have h1 : ∑ f ∈ E, ∑ c, cnt c f 2 ≤ ∑ f ∈ E, ∑ c, cnt c f 1 := Finset.sum_le_sum hB
  have L : ∑ f ∈ E, ∑ c, cnt c f 2 = C * 2 := by
    rw [Finset.sum_comm]
    have e2 : ∀ c, ∑ f ∈ E, cnt c f 2 = 2 := fun c => by
      rw [← hfib c 2 (by norm_num)]; exact card2
    simp [e2]
  have R : ∑ f ∈ E, ∑ c, cnt c f 1 = C * 1 := by
    rw [Finset.sum_comm]
    have e1 : ∀ c, ∑ f ∈ E, cnt c f 1 = 1 := fun c => by
      rw [← hfib c 1 (by norm_num)]; exact card1
    simp [e1]
  omega
