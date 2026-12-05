import OMAStatements.S_mo_100099
import Mathlib

open OMA.S_mo_100099

private theorem A {a p t : ℕ} {P : ℕ → Fin p → Sym2 (Mathematician a)} {u v : Mathematician a} :
    (collab P t).Adj u v ↔ u ≠ v ∧ ∃ y ≤ t, ∃ j, P y j = s(u, v) := by
  simp only [collab, SimpleGraph.fromRel_adj, Sym2.eq_swap (a := v)]
  grind

private theorem W {a p L t T : ℕ} {P : ℕ → Fin p → Sym2 (Mathematician a)}
    (H : Admissible L P) {u v : Mathematician a} (w : (collab P t).Walk u v) :
    u.1 + w.length * L ≤ T → ∃ w' : (collab P T).Walk u v, w'.length = w.length ∧ v.1 ≤ T := by
  induction w with
  | nil => exact fun h => ⟨.nil, rfl, by simpa using h⟩
  | @cons u x v h w ih =>
    intro b
    simp only [SimpleGraph.Walk.length_cons, Nat.add_mul, one_mul] at b
    obtain ⟨hux, y, _, j, hj⟩ := A.1 h
    have hu := (H y j).2 u (hj ▸ Sym2.mem_mk_left u x)
    have hx := (H y j).2 x (hj ▸ Sym2.mem_mk_right u x)
    change u.1 ≤ y ∧ y < u.1 + L at hu
    change x.1 ≤ y ∧ y < x.1 + L at hx
    obtain ⟨w', l, hv⟩ := ih (by omega)
    exact ⟨.cons (A.2 ⟨hux, y, by omega, j, hj⟩) w', by simp [l], hv⟩

theorem OMA.solution : type_of% @OMA.S_mo_100099.main := by
  intro a p L e P H n _
  let T := e.1 + n * L
  obtain ⟨c, hc⟩ := (Set.Finite.subset ((Set.finite_Iic T).prod Set.finite_univ) fun v (hv : (collab P T).edist e v = n) => by
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hv
    obtain ⟨_, _, b⟩ := W (T := T) H w (by simp [T, hw])
    exact ⟨b, trivial⟩ : {v : Mathematician a | (collab P T).edist e v = n}.Finite).exists_encard_eq_coe
  refine ⟨T, c, fun t ht => Eq.trans (congrArg Set.encard (Set.ext fun v => ?_)) hc⟩
  change _ = (n:ℕ∞) ↔ _ = (n:ℕ∞)
  have hm : (collab P t).edist e v ≤ (collab P T).edist e v :=
    SimpleGraph.edist_anti fun u v h => by
      obtain ⟨x, y, hy, j, hj⟩ := A.1 h
      exact A.2 ⟨x, y, hy.trans ht.le, j, hj⟩
  constructor
  · intro h
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe h
    obtain ⟨w', l, _⟩ := W (T := T) H w (by simp [T, hw])
    have := w'.edist_le
    rw [l, hw] at this
    exact le_antisymm this (h ▸ hm)
  · intro h
    have h1 := hm.trans_eq h
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h1)
    obtain ⟨w', l, _⟩ := W (T := T) H w (Nat.add_le_add_left (Nat.mul_le_mul_right L (ENat.natCast_le_natCast.mp (hw.le.trans h1))) e.1)
    have := w'.edist_le
    rw [l, hw, h] at this
    exact le_antisymm h1 this
