import OMAStatements.S_arxiv_2312_16235

/-!
Disproof of `arxiv-2312.16235`: Are rooted symmetric trees 0-rotatable?

Counterexample on `Fin 6`: the tree `T` with edges `0-1`, `1-2`, `2-3`, `3-4`, `3-5`,
rooted at `0`. Its distances from `0` are `[0, 1, 2, 3, 4, 4]` and degrees are
`[1, 2, 2, 3, 1, 1]`, so all vertices at the same level from `0` have the same degree.
However, no graceful labelling of `T` assigns label `0` to vertex `2`, verified by
exhaustive finite check (`decide`) over all `6^5` label assignments to the remaining
five vertices.
-/

namespace OMA.P_arxiv_2312_16235

open OMA.S_arxiv_2312_16235

private def tAdj (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 3 && v == 5) || (u == 5 && v == 3)

private def T : SimpleGraph (Fin 6) where
  Adj u v := tAdj u v = true
  symm := ⟨by intro u v h; revert u v h; decide⟩
  loopless := ⟨by intro u h; revert u h; decide⟩

private instance : DecidableRel T.Adj := fun u v => inferInstanceAs (Decidable (tAdj u v = true))

private def lvl : Fin 6 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 4

private lemma adj_lvl {u v : Fin 6} (h : T.Adj u v) : lvl v ≤ lvl u + 1 := by
  revert u v h
  decide

private lemma walk_lvl {u v : Fin 6} (p : T.Walk u v) : lvl v ≤ lvl u + p.length := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    have ha := adj_lvl h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma reach_0 : ∀ v : Fin 6, ∃ p : T.Walk 0 v, p.length = lvl v := by
  intro v
  have h01 : T.Adj 0 1 := by decide
  have h12 : T.Adj 1 2 := by decide
  have h23 : T.Adj 2 3 := by decide
  have h34 : T.Adj 3 4 := by decide
  have h35 : T.Adj 3 5 := by decide
  fin_cases v
  · exact ⟨SimpleGraph.Walk.nil, rfl⟩
  · exact ⟨SimpleGraph.Walk.cons h01 SimpleGraph.Walk.nil, rfl⟩
  · exact ⟨SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil), rfl⟩
  · exact ⟨SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 SimpleGraph.Walk.nil)), rfl⟩
  · exact ⟨SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h34 SimpleGraph.Walk.nil))), rfl⟩
  · exact ⟨SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h35 SimpleGraph.Walk.nil))), rfl⟩

private lemma T_connected : T.Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p1, _⟩ := reach_0 u
  obtain ⟨p2, _⟩ := reach_0 v
  exact ⟨p1.reverse.append p2⟩

private lemma T_dist_0 (v : Fin 6) : T.dist 0 v = lvl v := by
  obtain ⟨p, hp⟩ := reach_0 v
  have hle : T.dist 0 v ≤ lvl v := hp ▸ SimpleGraph.dist_le p
  obtain ⟨q, hq⟩ := (T_connected 0 v).exists_walk_length_eq_dist
  have hge : lvl v ≤ T.dist 0 v := by
    have := walk_lvl q
    simp only [lvl, hq, zero_add] at this
    exact this
  omega

private lemma T_edgeFinset_card : T.edgeFinset.card = 5 := by
  decide

private lemma T_edgeSet_card : Nat.card T.edgeSet = 5 := by
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  simpa [SimpleGraph.edgeFinset] using T_edgeFinset_card

private lemma T_isTree : T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨T_connected, ?_⟩
  rw [T_edgeSet_card, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma T_symm_levels : ∀ u w : Fin 6, T.dist 0 u = T.dist 0 w → T.degree u = T.degree w := by
  intro u w h
  rw [T_dist_0, T_dist_0] at h
  revert u w h
  decide

private lemma T_rooted_symm : IsRootedSymmetricTree T 0 :=
  ⟨T_isTree, T_symm_levels⟩

private def diffFin (x y : Fin 6) : ℕ :=
  if x.val ≤ y.val then y.val - x.val else x.val - y.val

private lemma diffFin_eq (x y : Fin 6) :
    diffFin x y = Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) := by
  unfold diffFin
  split_ifs with h <;> omega

private def validTuple (a b c d e : Fin 6) : Bool :=
  a != b && a != 0 && a != c && a != d && a != e &&
  b != 0 && b != c && b != d && b != e &&
  0 != c && 0 != d && 0 != e &&
  c != d && c != e && d != e &&
  diffFin a b != diffFin b 0 && diffFin a b != diffFin 0 c &&
  diffFin a b != diffFin c d && diffFin a b != diffFin c e &&
  diffFin b 0 != diffFin 0 c && diffFin b 0 != diffFin c d &&
  diffFin b 0 != diffFin c e && diffFin 0 c != diffFin c d &&
  diffFin 0 c != diffFin c e && diffFin c d != diffFin c e

private lemma no_valid_tuple : ∀ a b c d e : Fin 6, validTuple a b c d e = false := by
  decide

private lemma not_zero_rotatable : ¬ IsZeroRotatable T := by
  intro hrot
  obtain ⟨f, ⟨hinj, hle, _, _, hdist⟩, hf2⟩ := hrot 2
  rw [T_edgeSet_card] at hle
  let g : Fin 6 → Fin 6 := fun v => ⟨f v, Nat.lt_succ_of_le (hle v)⟩
  have hg_val (v : Fin 6) : (g v).val = f v := rfl
  have hg_inj : Function.Injective g := fun u v huv => hinj (congrArg Fin.val huv)
  have hg2 : g 2 = 0 := Fin.ext (by simp [g, hf2])
  have hne {u v : Fin 6} (h : u ≠ v) : g u ≠ g v := fun heq => h (hg_inj heq)
  have hedge {u v x y : Fin 6} (huv : T.Adj u v) (hxy : T.Adj x y)
      (hnot : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) :
      diffFin (g u) (g v) ≠ diffFin (g x) (g y) := by
    rw [diffFin_eq, diffFin_eq, hg_val, hg_val, hg_val, hg_val]
    intro heq
    exact hnot (hdist u v x y huv hxy heq)
  have h01 : T.Adj 0 1 := by decide
  have h12 : T.Adj 1 2 := by decide
  have h23 : T.Adj 2 3 := by decide
  have h34 : T.Adj 3 4 := by decide
  have h35 : T.Adj 3 5 := by decide
  have hne01 : g 0 ≠ g 1 := hne (by decide)
  have hne02 : g 0 ≠ 0 := by simpa [hg2] using hne (by decide : (0 : Fin 6) ≠ 2)
  have hne03 : g 0 ≠ g 3 := hne (by decide)
  have hne04 : g 0 ≠ g 4 := hne (by decide)
  have hne05 : g 0 ≠ g 5 := hne (by decide)
  have hne12 : g 1 ≠ 0 := by simpa [hg2] using hne (by decide : (1 : Fin 6) ≠ 2)
  have hne13 : g 1 ≠ g 3 := hne (by decide)
  have hne14 : g 1 ≠ g 4 := hne (by decide)
  have hne15 : g 1 ≠ g 5 := hne (by decide)
  have hne23 : (0 : Fin 6) ≠ g 3 := by simpa [hg2] using hne (by decide : (2 : Fin 6) ≠ 3)
  have hne24 : (0 : Fin 6) ≠ g 4 := by simpa [hg2] using hne (by decide : (2 : Fin 6) ≠ 4)
  have hne25 : (0 : Fin 6) ≠ g 5 := by simpa [hg2] using hne (by decide : (2 : Fin 6) ≠ 5)
  have hne34 : g 3 ≠ g 4 := hne (by decide)
  have hne35 : g 3 ≠ g 5 := hne (by decide)
  have hne45 : g 4 ≠ g 5 := hne (by decide)
  have hd01_12 : diffFin (g 0) (g 1) ≠ diffFin (g 1) 0 := by simpa [hg2] using hedge h01 h12 (by decide)
  have hd01_23 : diffFin (g 0) (g 1) ≠ diffFin 0 (g 3) := by simpa [hg2] using hedge h01 h23 (by decide)
  have hd01_34 : diffFin (g 0) (g 1) ≠ diffFin (g 3) (g 4) := hedge h01 h34 (by decide)
  have hd01_35 : diffFin (g 0) (g 1) ≠ diffFin (g 3) (g 5) := hedge h01 h35 (by decide)
  have hd12_23 : diffFin (g 1) 0 ≠ diffFin 0 (g 3) := by simpa [hg2] using hedge h12 h23 (by decide)
  have hd12_34 : diffFin (g 1) 0 ≠ diffFin (g 3) (g 4) := by simpa [hg2] using hedge h12 h34 (by decide)
  have hd12_35 : diffFin (g 1) 0 ≠ diffFin (g 3) (g 5) := by simpa [hg2] using hedge h12 h35 (by decide)
  have hd23_34 : diffFin 0 (g 3) ≠ diffFin (g 3) (g 4) := by simpa [hg2] using hedge h23 h34 (by decide)
  have hd23_35 : diffFin 0 (g 3) ≠ diffFin (g 3) (g 5) := by simpa [hg2] using hedge h23 h35 (by decide)
  have hd34_35 : diffFin (g 3) (g 4) ≠ diffFin (g 3) (g 5) := hedge h34 h35 (by decide)
  have htrue : validTuple (g 0) (g 1) (g 3) (g 4) (g 5) = true := by
    simp only [validTuple, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne01, hne02⟩, hne03⟩, hne04⟩, hne05⟩,
      hne12⟩, hne13⟩, hne14⟩, hne15⟩, hne23⟩, hne24⟩, hne25⟩, hne34⟩, hne35⟩, hne45⟩,
      hd01_12⟩, hd01_23⟩, hd01_34⟩, hd01_35⟩, hd12_23⟩, hd12_34⟩, hd12_35⟩, hd23_34⟩, hd23_35⟩, hd34_35⟩
  have hfalse := no_valid_tuple (g 0) (g 1) (g 3) (g 4) (g 5)
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

end OMA.P_arxiv_2312_16235

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_16235.main) := by
  intro h
  exact OMA.P_arxiv_2312_16235.not_zero_rotatable
    (h (Fin 6) OMA.P_arxiv_2312_16235.T 0 OMA.P_arxiv_2312_16235.T_rooted_symm)
