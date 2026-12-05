import OMAStatements.S_mo_290435

namespace OMA.S_mo_290435

private def snubAdj : Fin 8 → Fin 8 → Bool
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩ | ⟨0, _⟩, ⟨6, _⟩ => true
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨6, _⟩ | ⟨1, _⟩, ⟨7, _⟩ => true
  | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨5, _⟩ | ⟨2, _⟩, ⟨6, _⟩ | ⟨2, _⟩, ⟨7, _⟩ => true
  | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩ | ⟨3, _⟩, ⟨7, _⟩ => true
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨5, _⟩ | ⟨4, _⟩, ⟨7, _⟩ => true
  | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩ | ⟨5, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨6, _⟩ => true
  | ⟨6, _⟩, ⟨0, _⟩ | ⟨6, _⟩, ⟨1, _⟩ | ⟨6, _⟩, ⟨2, _⟩ | ⟨6, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨7, _⟩ => true
  | ⟨7, _⟩, ⟨1, _⟩ | ⟨7, _⟩, ⟨2, _⟩ | ⟨7, _⟩, ⟨3, _⟩ | ⟨7, _⟩, ⟨4, _⟩ | ⟨7, _⟩, ⟨6, _⟩ => true
  | _, _ => false

private lemma snubAdj_symm : ∀ u v : Fin 8, snubAdj u v = snubAdj v u := by
  decide

private lemma snubAdj_irrefl : ∀ u : Fin 8, snubAdj u u = false := by
  decide

private def snub : SimpleGraph (Fin 8) where
  Adj u v := snubAdj u v = true
  symm := ⟨fun u v h => by rw [snubAdj_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [snubAdj_irrefl] at h; exact Bool.noConfusion h⟩

private instance : DecidableRel snub.Adj :=
  fun u v => inferInstanceAs (Decidable (snubAdj u v = true))

private lemma snub_ne_top : snub ≠ ⊤ := by
  intro h
  have hadj : snub.Adj 0 2 := by
    rw [h]
    decide
  exact absurd hadj (by decide)

/-! ### Part 1: Fast edge/triangle enumeration and `¬ HasCliqueMinor snub 5` -/

private def snubEdges : List (Fin 8 × Fin 8) :=
  [(0,1),(0,4),(0,5),(0,6),
   (1,4),(1,6),(1,7),
   (2,3),(2,5),(2,6),(2,7),
   (3,4),(3,5),(3,7),
   (4,5),(4,7),(5,6),(6,7)]

private lemma mem_snubEdges {x y : Fin 8} (hxy : x < y) (hadj : snubAdj x y = true) :
    (x, y) ∈ snubEdges := by
  revert x y hxy hadj
  decide

private def snubTriangles : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0,1,4),(0,1,6),(0,4,5),(0,5,6),
   (1,4,7),(1,6,7),
   (2,3,5),(2,3,7),(2,5,6),(2,6,7),
   (3,4,5),(3,4,7)]

private lemma mem_snubTriangles {a b c : Fin 8} (hab : a < b) (hbc : b < c)
    (e1 : snubAdj a b = true) (e2 : snubAdj a c = true) (e3 : snubAdj b c = true) :
    (a, b, c) ∈ snubTriangles := by
  revert a b c hab hbc e1 e2 e3
  decide

private def snubNbs : Fin 8 → List (Fin 8)
  | ⟨0, _⟩ => [1, 4, 5, 6]
  | ⟨1, _⟩ => [0, 4, 6, 7]
  | ⟨2, _⟩ => [3, 5, 6, 7]
  | ⟨3, _⟩ => [2, 4, 5, 7]
  | ⟨4, _⟩ => [0, 1, 3, 5, 7]
  | ⟨5, _⟩ => [0, 2, 3, 4, 6]
  | ⟨6, _⟩ => [0, 1, 2, 5, 7]
  | ⟨7, _⟩ => [1, 2, 3, 4, 6]

private lemma mem_snubNbs {u v : Fin 8} (h : snubAdj u v = true) : v ∈ snubNbs u := by
  revert u v h
  decide

private def checkNoK4 : Bool :=
  snubTriangles.all fun (a, b, c) =>
    (snubNbs a).all fun d =>
      !(snubAdj b d && snubAdj c d)

private theorem checkNoK4_eq_true : checkNoK4 = true := by decide

private lemma no_K4 {a b c d : Fin 8}
    (e1 : snub.Adj a b) (e2 : snub.Adj a c) (e3 : snub.Adj a d)
    (e4 : snub.Adj b c) (e5 : snub.Adj b d) (e6 : snub.Adj c d) : False := by
  have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    ⟨snub.ne_of_adj e1, snub.ne_of_adj e2, snub.ne_of_adj e4⟩
  have tri_mem : ∀ p q r : Fin 8, p < q → q < r →
      snub.Adj p q → snub.Adj p r → snub.Adj q r →
      snub.Adj p d → snub.Adj q d → snub.Adj r d → False := by
    intro p q r hpq hqr epq epr eqr epd eqd erd
    have htri := mem_snubTriangles hpq hqr epq epr eqr
    have hd := mem_snubNbs epd
    have h := checkNoK4_eq_true
    unfold checkNoK4 at h
    simp only [List.all_eq_true] at h
    have h1 := h (p, q, r) htri d hd
    have hqd : snubAdj q d = true := eqd
    have hrd : snubAdj r d = true := erd
    simp [hqd, hrd] at h1
  rcases lt_or_gt_of_ne hne.1 with hab | hba
  · rcases lt_or_gt_of_ne hne.2.2 with hbc | hcb
    · exact tri_mem a b c hab hbc e1 e2 e4 e3 e5 e6
    · rcases lt_or_gt_of_ne hne.2.1 with hac | hca
      · exact tri_mem a c b hac hcb e2 e1 e4.symm e3 e6 e5
      · exact tri_mem c a b hca hab e2.symm e4.symm e1 e6 e3 e5
  · rcases lt_or_gt_of_ne hne.2.1 with hac | hca
    · exact tri_mem b a c hba hac e1.symm e4 e2 e5 e3 e6
    · rcases lt_or_gt_of_ne hne.2.2 with hbc | hcb
      · exact tri_mem b c a hbc hca e4 e1.symm e2.symm e5 e6 e3
      · exact tri_mem c b a hcb hba e4.symm e2.symm e1.symm e6 e5 e3

private def checkCaseA : Bool :=
  snubTriangles.all fun (a, b, c) =>
    snubEdges.all fun (x, y) =>
      match x != a && x != b && x != c && y != a && y != b && y != c &&
            (snubAdj x a || snubAdj y a) &&
            (snubAdj x b || snubAdj y b) &&
            (snubAdj x c || snubAdj y c) with
      | false => true
      | true =>
        (List.finRange 8).all fun v =>
          match v != a && v != b && v != c && v != x && v != y with
          | false => true
          | true =>
            (snubNbs v).all fun u =>
              match u != a && u != b && u != c && u != x && u != y with
              | false => true
              | true =>
                (snubNbs v).all fun w =>
                  match w != a && w != b && w != c && w != x && w != y with
                  | false => true
                  | true =>
                    !((snubAdj u a || snubAdj v a || snubAdj w a) &&
                      (snubAdj u b || snubAdj v b || snubAdj w b) &&
                      (snubAdj u c || snubAdj v c || snubAdj w c) &&
                      (snubAdj u x || snubAdj v x || snubAdj w x ||
                       snubAdj u y || snubAdj v y || snubAdj w y))

private theorem checkCaseA_eq_true : checkCaseA = true := by decide

private lemma bne_true {p q : Fin 8} (h : p ≠ q) : (p != q) = true :=
  bne_iff_ne.mpr h

private lemma no_caseA_ordered {a b c x y u v w : Fin 8}
    (hab : a < b) (hbc : b < c) (hxy : x < y)
    (e_ab : snubAdj a b = true) (e_ac : snubAdj a c = true) (e_bc : snubAdj b c = true)
    (e_xy : snubAdj x y = true) (e_uv : snubAdj u v = true) (e_vw : snubAdj v w = true)
    (hx_a : x ≠ a) (hx_b : x ≠ b) (hx_c : x ≠ c)
    (hy_a : y ≠ a) (hy_b : y ≠ b) (hy_c : y ≠ c)
    (hv_a : v ≠ a) (hv_b : v ≠ b) (hv_c : v ≠ c) (hv_x : v ≠ x) (hv_y : v ≠ y)
    (hu_a : u ≠ a) (hu_b : u ≠ b) (hu_c : u ≠ c) (hu_x : u ≠ x) (hu_y : u ≠ y)
    (hw_a : w ≠ a) (hw_b : w ≠ b) (hw_c : w ≠ c) (hw_x : w ≠ x) (hw_y : w ≠ y)
    (hxy_a : snubAdj x a = true ∨ snubAdj y a = true)
    (hxy_b : snubAdj x b = true ∨ snubAdj y b = true)
    (hxy_c : snubAdj x c = true ∨ snubAdj y c = true)
    (hT_a : snubAdj u a = true ∨ snubAdj v a = true ∨ snubAdj w a = true)
    (hT_b : snubAdj u b = true ∨ snubAdj v b = true ∨ snubAdj w b = true)
    (hT_c : snubAdj u c = true ∨ snubAdj v c = true ∨ snubAdj w c = true)
    (hT_xy : snubAdj u x = true ∨ snubAdj v x = true ∨ snubAdj w x = true ∨
             snubAdj u y = true ∨ snubAdj v y = true ∨ snubAdj w y = true) : False := by
  have h := checkCaseA_eq_true
  unfold checkCaseA at h
  simp only [List.all_eq_true] at h
  have htri := mem_snubTriangles hab hbc e_ab e_ac e_bc
  have hedge := mem_snubEdges hxy e_xy
  have hu_nb : u ∈ snubNbs v := mem_snubNbs (by rw [snubAdj_symm]; exact e_uv)
  have hw_nb : w ∈ snubNbs v := mem_snubNbs e_vw
  have hxy_a' : (snubAdj x a || snubAdj y a) = true := by rcases hxy_a with h' | h' <;> simp [h']
  have hxy_b' : (snubAdj x b || snubAdj y b) = true := by rcases hxy_b with h' | h' <;> simp [h']
  have hxy_c' : (snubAdj x c || snubAdj y c) = true := by rcases hxy_c with h' | h' <;> simp [h']
  have hT_a' : (snubAdj u a || snubAdj v a || snubAdj w a) = true := by
    rcases hT_a with h' | h' | h' <;> simp [h']
  have hT_b' : (snubAdj u b || snubAdj v b || snubAdj w b) = true := by
    rcases hT_b with h' | h' | h' <;> simp [h']
  have hT_c' : (snubAdj u c || snubAdj v c || snubAdj w c) = true := by
    rcases hT_c with h' | h' | h' <;> simp [h']
  have hT_xy' : (snubAdj u x || snubAdj v x || snubAdj w x ||
                 snubAdj u y || snubAdj v y || snubAdj w y) = true := by
    rcases hT_xy with h' | h' | h' | h' | h' | h' <;> simp [h']
  have h1 := h (a, b, c) htri (x, y) hedge
  simp only [bne_true hx_a, bne_true hx_b, bne_true hx_c, bne_true hy_a, bne_true hy_b,
    bne_true hy_c, hxy_a', hxy_b', hxy_c', Bool.and_self, List.all_eq_true] at h1
  have h2 := h1 v (List.mem_finRange v)
  simp only [bne_true hv_a, bne_true hv_b, bne_true hv_c, bne_true hv_x, bne_true hv_y,
    Bool.and_self, List.all_eq_true] at h2
  have h3 := h2 u hu_nb
  simp only [bne_true hu_a, bne_true hu_b, bne_true hu_c, bne_true hu_x, bne_true hu_y,
    Bool.and_self, List.all_eq_true] at h3
  have h4 := h3 w hw_nb
  simp only [bne_true hw_a, bne_true hw_b, bne_true hw_c, bne_true hw_x, bne_true hw_y,
    Bool.and_self, hT_a', hT_b', hT_c', hT_xy'] at h4
  exact Bool.noConfusion h4

private def pairAdj (x1 y1 x2 y2 : Fin 8) : Bool :=
  snubAdj x1 x2 || snubAdj x1 y2 || snubAdj y1 x2 || snubAdj y1 y2

private def checkCaseB : Bool :=
  snubEdges.all fun (a, b) =>
    snubEdges.all fun (x1, y1) =>
      match x1 != a && x1 != b && y1 != a && y1 != b &&
            (snubAdj x1 a || snubAdj y1 a) && (snubAdj x1 b || snubAdj y1 b) with
      | false => true
      | true =>
        snubEdges.all fun (x2, y2) =>
          match x1.val.blt x2.val && x2 != a && x2 != b && x2 != y1 &&
                y2 != a && y2 != b && y2 != x1 && y2 != y1 &&
                (snubAdj x2 a || snubAdj y2 a) && (snubAdj x2 b || snubAdj y2 b) &&
                pairAdj x1 y1 x2 y2 with
          | false => true
          | true =>
            snubEdges.all fun (x3, y3) =>
              match x2.val.blt x3.val && x3 != a && x3 != b && x3 != y1 && x3 != y2 &&
                    y3 != a && y3 != b && y3 != x1 && y3 != y1 && y3 != x2 && y3 != y2 with
              | false => true
              | true =>
                !((snubAdj x3 a || snubAdj y3 a) && (snubAdj x3 b || snubAdj y3 b) &&
                  pairAdj x1 y1 x3 y3 && pairAdj x2 y2 x3 y3)

private theorem checkCaseB_eq_true : checkCaseB = true := by decide

private lemma no_caseB_ordered {a b x1 y1 x2 y2 x3 y3 : Fin 8}
    (hab : a < b) (h1 : x1 < y1) (h2 : x2 < y2) (h3 : x3 < y3)
    (hx12 : x1 < x2) (hx23 : x2 < x3)
    (e_ab : snubAdj a b = true) (e1 : snubAdj x1 y1 = true)
    (e2 : snubAdj x2 y2 = true) (e3 : snubAdj x3 y3 = true)
    (hx1_a : x1 ≠ a) (hx1_b : x1 ≠ b)
    (hy1_a : y1 ≠ a) (hy1_b : y1 ≠ b)
    (hx2_a : x2 ≠ a) (hx2_b : x2 ≠ b) (hx2_y1 : x2 ≠ y1)
    (hy2_a : y2 ≠ a) (hy2_b : y2 ≠ b) (hy2_x1 : y2 ≠ x1) (hy2_y1 : y2 ≠ y1)
    (hx3_a : x3 ≠ a) (hx3_b : x3 ≠ b) (hx3_y1 : x3 ≠ y1) (hx3_y2 : x3 ≠ y2)
    (hy3_a : y3 ≠ a) (hy3_b : y3 ≠ b) (hy3_x1 : y3 ≠ x1) (hy3_y1 : y3 ≠ y1)
    (hy3_x2 : y3 ≠ x2) (hy3_y2 : y3 ≠ y2)
    (h1a : snubAdj x1 a = true ∨ snubAdj y1 a = true)
    (h1b : snubAdj x1 b = true ∨ snubAdj y1 b = true)
    (h2a : snubAdj x2 a = true ∨ snubAdj y2 a = true)
    (h2b : snubAdj x2 b = true ∨ snubAdj y2 b = true)
    (h3a : snubAdj x3 a = true ∨ snubAdj y3 a = true)
    (h3b : snubAdj x3 b = true ∨ snubAdj y3 b = true)
    (h12 : pairAdj x1 y1 x2 y2 = true)
    (h13 : pairAdj x1 y1 x3 y3 = true)
    (h23 : pairAdj x2 y2 x3 y3 = true) : False := by
  have h := checkCaseB_eq_true
  unfold checkCaseB at h
  simp only [List.all_eq_true] at h
  have h1a' : (snubAdj x1 a || snubAdj y1 a) = true := by rcases h1a with h' | h' <;> simp [h']
  have h1b' : (snubAdj x1 b || snubAdj y1 b) = true := by rcases h1b with h' | h' <;> simp [h']
  have h2a' : (snubAdj x2 a || snubAdj y2 a) = true := by rcases h2a with h' | h' <;> simp [h']
  have h2b' : (snubAdj x2 b || snubAdj y2 b) = true := by rcases h2b with h' | h' <;> simp [h']
  have h3a' : (snubAdj x3 a || snubAdj y3 a) = true := by rcases h3a with h' | h' <;> simp [h']
  have h3b' : (snubAdj x3 b || snubAdj y3 b) = true := by rcases h3b with h' | h' <;> simp [h']
  have hx12' : x1.val.blt x2.val = true := Nat.blt_eq.mpr hx12
  have hx23' : x2.val.blt x3.val = true := Nat.blt_eq.mpr hx23
  have s1 := h (a, b) (mem_snubEdges hab e_ab) (x1, y1) (mem_snubEdges h1 e1)
  simp only [bne_true hx1_a, bne_true hx1_b, bne_true hy1_a, bne_true hy1_b, h1a', h1b',
    Bool.and_self, List.all_eq_true] at s1
  have s2 := s1 (x2, y2) (mem_snubEdges h2 e2)
  simp only [hx12', bne_true hx2_a, bne_true hx2_b, bne_true hx2_y1, bne_true hy2_a,
    bne_true hy2_b, bne_true hy2_x1, bne_true hy2_y1, h2a', h2b', h12,
    Bool.and_self, List.all_eq_true] at s2
  have s3 := s2 (x3, y3) (mem_snubEdges h3 e3)
  simp only [hx23', bne_true hx3_a, bne_true hx3_b, bne_true hx3_y1, bne_true hx3_y2,
    bne_true hy3_a, bne_true hy3_b, bne_true hy3_x1, bne_true hy3_y1, bne_true hy3_x2,
    bne_true hy3_y2, Bool.and_self, h3a', h3b', h13, h23] at s3
  exact Bool.noConfusion s3

private lemma exists_adj_in_set {S : Set (Fin 8)} (hc : (snub.induce S).Preconnected)
    {x y : Fin 8} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ z ∈ S, snub.Adj x z := by
  obtain ⟨p⟩ := hc ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ v _ hadj _ => exact ⟨v.1, v.2, hadj⟩

private lemma card_two_connected {S : Finset (Fin 8)}
    (hcard : S.card = 2) (hc : (snub.induce (S : Set (Fin 8))).Preconnected) :
    ∃ x y, x < y ∧ snub.Adj x y ∧ S = {x, y} := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
  have hp : p ∈ (({p, q} : Finset (Fin 8)) : Set (Fin 8)) := by simp
  have hq : q ∈ (({p, q} : Finset (Fin 8)) : Set (Fin 8)) := by simp
  obtain ⟨z, hz, hadj⟩ := exists_adj_in_set hc hp hq hpq
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  have hzq : z = q := hz.resolve_left (snub.ne_of_adj hadj).symm
  subst hzq
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact ⟨p, z, hlt, hadj, rfl⟩
  · exact ⟨z, p, hgt, hadj.symm, Finset.pair_comm p z⟩

private lemma card_two_or_three_connected {S : Finset (Fin 8)}
    (hcard : S.card = 2 ∨ S.card = 3) (hc : (snub.induce (S : Set (Fin 8))).Preconnected) :
    ∃ u v w, snub.Adj u v ∧ snub.Adj v w ∧ S = {u, v, w} := by
  rcases hcard with h2 | h3
  · obtain ⟨x, y, _, hadj, rfl⟩ := card_two_connected h2 hc
    refine ⟨x, y, x, hadj, hadj.symm, ?_⟩
    ext t; simp [or_comm]
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
    have ha : a ∈ (({a, b, c} : Finset (Fin 8)) : Set (Fin 8)) := by simp
    have hb : b ∈ (({a, b, c} : Finset (Fin 8)) : Set (Fin 8)) := by simp
    have hcc : c ∈ (({a, b, c} : Finset (Fin 8)) : Set (Fin 8)) := by simp
    obtain ⟨za, hza, e_a⟩ := exists_adj_in_set hc ha hb hab
    obtain ⟨zb, hzb, e_b⟩ := exists_adj_in_set hc hb ha hab.symm
    obtain ⟨zc, hzc, e_c⟩ := exists_adj_in_set hc hcc ha hac.symm
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hza hzb hzc
    have hza' : za = b ∨ za = c := hza.resolve_left (snub.ne_of_adj e_a).symm
    have hzb' : zb = a ∨ zb = c := by
      rcases hzb with h | h | h
      · exact Or.inl h
      · exact absurd h (snub.ne_of_adj e_b).symm
      · exact Or.inr h
    have hzc' : zc = a ∨ zc = b := by
      rcases hzc with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (snub.ne_of_adj e_c).symm
    by_cases eab : snub.Adj a b
    · rcases hzc' with hca | hcb
      · rw [hca] at e_c
        refine ⟨c, a, b, e_c, eab, ?_⟩
        ext t; simp [or_comm, or_left_comm]
      · rw [hcb] at e_c
        exact ⟨a, b, c, eab, e_c.symm, rfl⟩
    · have eac : snub.Adj a c := by
        rcases hza' with h | h
        · rw [h] at e_a; exact absurd e_a eab
        · rw [h] at e_a; exact e_a
      have ebc : snub.Adj b c := by
        rcases hzb' with h | h
        · rw [h] at e_b; exact absurd e_b.symm eab
        · rw [h] at e_b; exact e_b
      refine ⟨a, c, b, eac, ebc.symm, ?_⟩
      ext t; simp [or_comm]

private lemma sort_three {a b c : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p q r : Fin 8, p < q ∧ q < r ∧ ({a, b, c} : Finset (Fin 8)) = {p, q, r} := by
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact ⟨a, b, c, h1, h2, rfl⟩
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · refine ⟨a, c, b, h3, h2, ?_⟩; ext t; simp [or_comm]
      · refine ⟨c, a, b, h3, h1, ?_⟩; ext t; simp [or_comm, or_left_comm]
  · rcases lt_or_gt_of_ne hac with h3 | h3
    · refine ⟨b, a, c, h1, h3, ?_⟩; ext t; simp; tauto
    · rcases lt_or_gt_of_ne hbc with h2 | h2
      · refine ⟨b, c, a, h2, h3, ?_⟩; ext t; simp; tauto
      · refine ⟨c, b, a, h2, h1, ?_⟩; ext t; simp; tauto

private lemma not_hasCliqueMinor_snub_five : ¬ HasCliqueMinor snub 5 := by
  intro ⟨branch, h_conn, h_disj, h_adj⟩
  classical
  let B : Fin 5 → Finset (Fin 8) := fun i => (branch i).toFinset
  have hmem : ∀ i x, x ∈ B i ↔ x ∈ branch i := fun i x => Set.mem_toFinset
  have hcoe : ∀ i, ((B i : Finset (Fin 8)) : Set (Fin 8)) = branch i := fun i => Set.coe_toFinset _
  have h_ne : ∀ i, 1 ≤ (B i).card := fun i => by
    obtain ⟨x, hx⟩ := (h_conn i).1
    exact Finset.one_le_card.mpr ⟨x, (hmem i x).mpr hx⟩
  have h_disjB : Pairwise (fun i j => Disjoint (B i) (B j)) := fun i j hij => by
    dsimp only
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.mp (h_disj hij) ((hmem i x).mp hxi) ((hmem j x).mp hxj)
  have h_adjB : ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, snub.Adj x y := fun i j hij => by
    obtain ⟨x, hx, y, hy, e⟩ := h_adj i j hij
    exact ⟨x, (hmem i x).mpr hx, y, (hmem j y).mpr hy, e⟩
  have h_sum : ∑ i : Fin 5, (B i).card ≤ 8 := by
    have hpd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 5)) B :=
      fun i _ j _ hij => h_disjB hij
    rw [← Finset.card_biUnion hpd]
    exact le_trans (Finset.card_le_univ _) (by decide)
  let S1 : Finset (Fin 5) := Finset.univ.filter (fun i => (B i).card = 1)
  have hS1_mem_card : ∀ i ∈ S1, (B i).card = 1 := fun i hi => (Finset.mem_filter.mp hi).2
  have hsplit_S1 : ∑ i : Fin 5, (B i).card = ∑ i ∈ S1, (B i).card + ∑ i ∈ S1ᶜ, (B i).card := by
    have hdisj_c : Disjoint S1 S1ᶜ := disjoint_compl_right
    have hunion_c : S1 ∪ S1ᶜ = Finset.univ := by ext i; simp
    rw [← Finset.sum_union hdisj_c, hunion_c]
  have hS1_ge2 : 2 ≤ S1.card := by
    by_contra hlt
    push Not at hlt
    have sum_ge : ∀ (s : Finset (Fin 5)) (c : ℕ), (∀ i ∈ s, c ≤ (B i).card) →
        c * s.card ≤ ∑ i ∈ s, (B i).card := by
      intro s c hc
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.mul_add, Nat.mul_one]
        have h1 := hc a (Finset.mem_insert_self a s)
        have h2 := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        omega
    have h1 : ∀ i ∈ S1, 1 ≤ (B i).card := fun i _ => h_ne i
    have h2 : ∀ i ∈ S1ᶜ, 2 ≤ (B i).card := fun i hi => by
      have hne1 : (B i).card ≠ 1 := by simpa [S1] using hi
      have := h_ne i
      omega
    have hsum1 : 1 * S1.card ≤ ∑ i ∈ S1, (B i).card := sum_ge S1 1 h1
    have hsum2 : 2 * S1ᶜ.card ≤ ∑ i ∈ S1ᶜ, (B i).card := sum_ge S1ᶜ 2 h2
    have hcompl : S1.card + S1ᶜ.card = 5 := by
      rw [Finset.card_compl, Fintype.card_fin]
      have : S1.card ≤ 5 := le_trans (Finset.card_le_univ _) (by decide)
      omega
    omega
  have hS1_le5 : S1.card ≤ 5 := le_trans (Finset.card_le_univ _) (by decide)
  have hcases : 4 ≤ S1.card ∨ S1.card = 3 ∨ S1.card = 2 := by omega
  rcases hcases with hge4 | heq3 | heq2
  · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge4
    have hT4 : ∃ i0 i1 i2 i3 : Fin 5,
        i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧
        T = {i0, i1, i2, i3} := by
      obtain ⟨i0, s3, hi0, rfl, hs3⟩ := Finset.card_eq_succ.mp hTcard
      obtain ⟨i1, i2, i3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hs3
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi0
      exact ⟨i0, i1, i2, i3, hi0.1, hi0.2.1, hi0.2.2, h12, h13, h23, rfl⟩
    obtain ⟨i0, i1, i2, i3, h01, h02, h03, h12, h13, h23, rfl⟩ := hT4
    have hcard_i : ∀ i ∈ ({i0, i1, i2, i3} : Finset (Fin 5)), (B i).card = 1 :=
      fun i hi => hS1_mem_card i (hTsub hi)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hcard_i i0 (by simp))
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (hcard_i i1 (by simp))
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hcard_i i2 (by simp))
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hcard_i i3 (by simp))
    have adj_sing : ∀ {i j : Fin 5} {p q : Fin 8}, i ≠ j → B i = {p} → B j = {q} → snub.Adj p q := by
      intro i j p q hij hp hq
      obtain ⟨x, hx, y, hy, e⟩ := h_adjB i j hij
      rw [hp, Finset.mem_singleton] at hx
      rw [hq, Finset.mem_singleton] at hy
      subst hx; subst hy; exact e
    exact no_K4 (adj_sing h01 ha hb) (adj_sing h02 ha hc) (adj_sing h03 ha hd)
      (adj_sing h12 hb hc) (adj_sing h13 hb hd) (adj_sing h23 hc hd)
  · obtain ⟨i0, i1, i2, h01, h02, h12, hS1eq⟩ := Finset.card_eq_three.mp heq3
    have hcompl_card : S1ᶜ.card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, heq3]
    obtain ⟨j1, j2, hj12, hS1c_eq⟩ := Finset.card_eq_two.mp hcompl_card
    have h_sum_split : (B i0).card + (B i1).card + (B i2).card + (B j1).card + (B j2).card ≤ 8 := by
      rw [hsplit_S1, hS1c_eq, hS1eq] at h_sum
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        h01, h02, h12, hj12, or_self, not_false_eq_true] at h_sum
      omega
    have hci0 : (B i0).card = 1 := hS1_mem_card i0 (by rw [hS1eq]; simp)
    have hci1 : (B i1).card = 1 := hS1_mem_card i1 (by rw [hS1eq]; simp)
    have hci2 : (B i2).card = 1 := hS1_mem_card i2 (by rw [hS1eq]; simp)
    have hcj1_ge2 : 2 ≤ (B j1).card := by
      have hne1 : (B j1).card ≠ 1 := by
        have : j1 ∈ S1ᶜ := by rw [hS1c_eq]; simp
        simpa [S1] using this
      have := h_ne j1; omega
    have hcj2_ge2 : 2 ≤ (B j2).card := by
      have hne1 : (B j2).card ≠ 1 := by
        have : j2 ∈ S1ᶜ := by rw [hS1c_eq]; simp
        simpa [S1] using this
      have := h_ne j2; omega
    have hj_sizes : ((B j1).card = 2 ∧ ((B j2).card = 2 ∨ (B j2).card = 3)) ∨
                    ((B j2).card = 2 ∧ ((B j1).card = 2 ∨ (B j1).card = 3)) := by omega
    have run_caseA : ∀ (kE kP : Fin 5), kE ≠ kP → kE ∈ S1ᶜ → kP ∈ S1ᶜ →
        (B kE).card = 2 → ((B kP).card = 2 ∨ (B kP).card = 3) → False := by
      intro kE kP hkEP hkE hkP hcE hcP
      obtain ⟨a0, ha0⟩ := Finset.card_eq_one.mp hci0
      obtain ⟨a1, ha1⟩ := Finset.card_eq_one.mp hci1
      obtain ⟨a2, ha2⟩ := Finset.card_eq_one.mp hci2
      have adj_sing : ∀ {i j : Fin 5} {p q : Fin 8}, i ≠ j → B i = {p} → B j = {q} → snub.Adj p q := by
        intro i j p q hij hp hq
        obtain ⟨x, hx, y, hy, e⟩ := h_adjB i j hij
        rw [hp, Finset.mem_singleton] at hx; rw [hq, Finset.mem_singleton] at hy
        subst hx; subst hy; exact e
      have e01 : snub.Adj a0 a1 := adj_sing h01 ha0 ha1
      have e02 : snub.Adj a0 a2 := adj_sing h02 ha0 ha2
      have e12 : snub.Adj a1 a2 := adj_sing h12 ha1 ha2
      obtain ⟨a, b, c, hab, hbc, htri⟩ :=
        sort_three (snub.ne_of_adj e01) (snub.ne_of_adj e02) (snub.ne_of_adj e12)
      have tri_adj : ∀ {p q : Fin 8}, p ∈ ({a, b, c} : Finset (Fin 8)) →
          q ∈ ({a, b, c} : Finset (Fin 8)) → p ≠ q → snub.Adj p q := by
        intro p q hp hq hpq
        rw [← htri] at hp hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        all_goals first | exact absurd rfl hpq | exact e01 | exact e01.symm | exact e02 | exact e02.symm | exact e12 | exact e12.symm
      have tri_idx : ∀ p ∈ ({a, b, c} : Finset (Fin 8)), ∃ i ∈ S1, B i = {p} := by
        intro p hp
        rw [← htri] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨i0, by rw [hS1eq]; simp, ha0⟩
        · exact ⟨i1, by rw [hS1eq]; simp, ha1⟩
        · exact ⟨i2, by rw [hS1eq]; simp, ha2⟩
      obtain ⟨x, y, hxy, exy, hBE⟩ := card_two_connected hcE (by rw [hcoe]; exact (h_conn kE).2)
      obtain ⟨u, v, w, euv, evw, hBP⟩ := card_two_or_three_connected hcP (by rw [hcoe]; exact (h_conn kP).2)
      have disj_tri_E : ∀ p ∈ ({a, b, c} : Finset (Fin 8)), ∀ q ∈ B kE, q ≠ p := by
        intro p hp q hq heq
        obtain ⟨i, hi, hBi⟩ := tri_idx p hp
        subst heq
        have hik : i ≠ kE := fun h => (Finset.mem_compl.mp hkE) (h ▸ hi)
        exact Finset.disjoint_left.mp (h_disjB hik) (by rw [hBi]; simp) hq
      have disj_tri_P : ∀ p ∈ ({a, b, c} : Finset (Fin 8)), ∀ q ∈ B kP, q ≠ p := by
        intro p hp q hq heq
        obtain ⟨i, hi, hBi⟩ := tri_idx p hp
        subst heq
        have hik : i ≠ kP := fun h => (Finset.mem_compl.mp hkP) (h ▸ hi)
        exact Finset.disjoint_left.mp (h_disjB hik) (by rw [hBi]; simp) hq
      have disj_E_P : ∀ q ∈ B kP, ∀ r ∈ B kE, q ≠ r := by
        intro q hq r hr heq; subst heq
        exact Finset.disjoint_left.mp (h_disjB hkEP) hr hq
      have adj_E_tri : ∀ p ∈ ({a, b, c} : Finset (Fin 8)), snubAdj x p = true ∨ snubAdj y p = true := by
        intro p hp
        obtain ⟨i, hi, hBi⟩ := tri_idx p hp
        have hik : kE ≠ i := fun h => (Finset.mem_compl.mp hkE) (h ▸ hi)
        obtain ⟨r, hr, s, hs, e⟩ := h_adjB kE i hik
        rw [hBE, Finset.mem_insert, Finset.mem_singleton] at hr
        rw [hBi, Finset.mem_singleton] at hs; subst hs
        rcases hr with rfl | rfl
        · exact Or.inl e
        · exact Or.inr e
      have adj_P_tri : ∀ p ∈ ({a, b, c} : Finset (Fin 8)),
          snubAdj u p = true ∨ snubAdj v p = true ∨ snubAdj w p = true := by
        intro p hp
        obtain ⟨i, hi, hBi⟩ := tri_idx p hp
        have hik : kP ≠ i := fun h => (Finset.mem_compl.mp hkP) (h ▸ hi)
        obtain ⟨r, hr, s, hs, e⟩ := h_adjB kP i hik
        rw [hBP, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
        rw [hBi, Finset.mem_singleton] at hs; subst hs
        rcases hr with rfl | rfl | rfl
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
      have adj_P_E : snubAdj u x = true ∨ snubAdj v x = true ∨ snubAdj w x = true ∨
          snubAdj u y = true ∨ snubAdj v y = true ∨ snubAdj w y = true := by
        obtain ⟨r, hr, s, hs, e⟩ := h_adjB kP kE hkEP.symm
        rw [hBP, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
        rw [hBE, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl
        · exact Or.inl e
        · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
      have hxE : x ∈ B kE := by rw [hBE]; simp
      have hyE : y ∈ B kE := by rw [hBE]; simp
      have huP : u ∈ B kP := by rw [hBP]; simp
      have hvP : v ∈ B kP := by rw [hBP]; simp
      have hwP : w ∈ B kP := by rw [hBP]; simp
      exact no_caseA_ordered hab hbc hxy
        (tri_adj (by simp) (by simp) (ne_of_lt hab))
        (tri_adj (by simp) (by simp) (ne_of_lt (lt_trans hab hbc)))
        (tri_adj (by simp) (by simp) (ne_of_lt hbc))
        exy euv evw
        (disj_tri_E a (by simp) x hxE) (disj_tri_E b (by simp) x hxE) (disj_tri_E c (by simp) x hxE)
        (disj_tri_E a (by simp) y hyE) (disj_tri_E b (by simp) y hyE) (disj_tri_E c (by simp) y hyE)
        (disj_tri_P a (by simp) v hvP) (disj_tri_P b (by simp) v hvP) (disj_tri_P c (by simp) v hvP)
        (disj_E_P v hvP x hxE) (disj_E_P v hvP y hyE)
        (disj_tri_P a (by simp) u huP) (disj_tri_P b (by simp) u huP) (disj_tri_P c (by simp) u huP)
        (disj_E_P u huP x hxE) (disj_E_P u huP y hyE)
        (disj_tri_P a (by simp) w hwP) (disj_tri_P b (by simp) w hwP) (disj_tri_P c (by simp) w hwP)
        (disj_E_P w hwP x hxE) (disj_E_P w hwP y hyE)
        (adj_E_tri a (by simp)) (adj_E_tri b (by simp)) (adj_E_tri c (by simp))
        (adj_P_tri a (by simp)) (adj_P_tri b (by simp)) (adj_P_tri c (by simp))
        adj_P_E
    rcases hj_sizes with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact run_caseA j1 j2 hj12 (by rw [hS1c_eq]; simp) (by rw [hS1c_eq]; simp) h1 h2
    · exact run_caseA j2 j1 hj12.symm (by rw [hS1c_eq]; simp) (by rw [hS1c_eq]; simp) h1 h2
  · obtain ⟨i0, i1, h01, hS1eq⟩ := Finset.card_eq_two.mp heq2
    have hcompl_card : S1ᶜ.card = 3 := by
      rw [Finset.card_compl, Fintype.card_fin, heq2]
    obtain ⟨j1, j2, j3, hj12, hj13, hj23, hS1c_eq⟩ := Finset.card_eq_three.mp hcompl_card
    have hci0 : (B i0).card = 1 := hS1_mem_card i0 (by rw [hS1eq]; simp)
    have hci1 : (B i1).card = 1 := hS1_mem_card i1 (by rw [hS1eq]; simp)
    have hcj_ge2 : ∀ j ∈ S1ᶜ, 2 ≤ (B j).card := fun j hj => by
      have hne1 : (B j).card ≠ 1 := by simpa [S1] using hj
      have := h_ne j; omega
    have h_sum_split : (B i0).card + (B i1).card + (B j1).card + (B j2).card + (B j3).card ≤ 8 := by
      rw [hsplit_S1, hS1c_eq, hS1eq] at h_sum
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        h01, hj12, hj13, hj23, or_self, not_false_eq_true] at h_sum
      omega
    have hcj1 : (B j1).card = 2 := by
      have := hcj_ge2 j1 (by rw [hS1c_eq]; simp)
      have := hcj_ge2 j2 (by rw [hS1c_eq]; simp)
      have := hcj_ge2 j3 (by rw [hS1c_eq]; simp); omega
    have hcj2 : (B j2).card = 2 := by
      have := hcj_ge2 j1 (by rw [hS1c_eq]; simp)
      have := hcj_ge2 j2 (by rw [hS1c_eq]; simp)
      have := hcj_ge2 j3 (by rw [hS1c_eq]; simp); omega
    have hcj3 : (B j3).card = 2 := by
      have := hcj_ge2 j1 (by rw [hS1c_eq]; simp)
      have := hcj_ge2 j2 (by rw [hS1c_eq]; simp)
      have := hcj_ge2 j3 (by rw [hS1c_eq]; simp); omega
    obtain ⟨a0, ha0⟩ := Finset.card_eq_one.mp hci0
    obtain ⟨a1, ha1⟩ := Finset.card_eq_one.mp hci1
    have ea01 : snub.Adj a0 a1 := by
      obtain ⟨x, hx, y, hy, e⟩ := h_adjB i0 i1 h01
      rw [ha0, Finset.mem_singleton] at hx; rw [ha1, Finset.mem_singleton] at hy
      subst hx; subst hy; exact e
    have hab_exists : ∃ (ia ib : Fin 5) (a b : Fin 8), ia ∈ S1 ∧ ib ∈ S1 ∧ ia ≠ ib ∧
        a < b ∧ B ia = {a} ∧ B ib = {b} ∧ snub.Adj a b := by
      rcases lt_or_gt_of_ne (snub.ne_of_adj ea01) with hlt | hgt
      · exact ⟨i0, i1, a0, a1, by rw [hS1eq]; simp, by rw [hS1eq]; simp, h01, hlt, ha0, ha1, ea01⟩
      · exact ⟨i1, i0, a1, a0, by rw [hS1eq]; simp, by rw [hS1eq]; simp, h01.symm, hgt, ha1, ha0, ea01.symm⟩
    obtain ⟨ia, ib, a, b, hia, hib, hiab, hab, hBa, hBb, eab⟩ := hab_exists
    obtain ⟨p1, q1, hpq1, ep1, hBj1⟩ := card_two_connected hcj1 (by rw [hcoe]; exact (h_conn j1).2)
    obtain ⟨p2, q2, hpq2, ep2, hBj2⟩ := card_two_connected hcj2 (by rw [hcoe]; exact (h_conn j2).2)
    obtain ⟨p3, q3, hpq3, ep3, hBj3⟩ := card_two_connected hcj3 (by rw [hcoe]; exact (h_conn j3).2)
    have hp12 : p1 ≠ p2 := fun h => by
      subst h
      have h1 : p1 ∈ B j1 := by rw [hBj1]; simp
      have h2 : p1 ∈ B j2 := by rw [hBj2]; simp
      exact Finset.disjoint_left.mp (h_disjB hj12) h1 h2
    have hp13 : p1 ≠ p3 := fun h => by
      subst h
      have h1 : p1 ∈ B j1 := by rw [hBj1]; simp
      have h3 : p1 ∈ B j3 := by rw [hBj3]; simp
      exact Finset.disjoint_left.mp (h_disjB hj13) h1 h3
    have hp23 : p2 ≠ p3 := fun h => by
      subst h
      have h2 : p2 ∈ B j2 := by rw [hBj2]; simp
      have h3 : p2 ∈ B j3 := by rw [hBj3]; simp
      exact Finset.disjoint_left.mp (h_disjB hj23) h2 h3
    have run_caseB : ∀ (k1 k2 k3 : Fin 5) (x1 y1 x2 y2 x3 y3 : Fin 8),
        k1 ∈ S1ᶜ → k2 ∈ S1ᶜ → k3 ∈ S1ᶜ → k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 →
        x1 < y1 → x2 < y2 → x3 < y3 → x1 < x2 → x2 < x3 →
        snub.Adj x1 y1 → snub.Adj x2 y2 → snub.Adj x3 y3 →
        B k1 = {x1, y1} → B k2 = {x2, y2} → B k3 = {x3, y3} → False := by
      intro k1 k2 k3 x1 y1 x2 y2 x3 y3 hk1 hk2 hk3 hk12 hk13 hk23
        h1 h2 h3 hx12 hx23 e1 e2 e3 hBk1 hBk2 hBk3
      have disj_k : ∀ {k l : Fin 5} {r s : Fin 8}, k ≠ l → r ∈ B k → s ∈ B l → r ≠ s := by
        intro k l r s hkl hr hs heq; subst heq
        exact Finset.disjoint_left.mp (h_disjB hkl) hr hs
      have hk_ne_ia : ∀ k ∈ S1ᶜ, k ≠ ia := fun k hk h => (Finset.mem_compl.mp hk) (h ▸ hia)
      have hk_ne_ib : ∀ k ∈ S1ᶜ, k ≠ ib := fun k hk h => (Finset.mem_compl.mp hk) (h ▸ hib)
      have adj_k_sing : ∀ {k i : Fin 5} {x y p : Fin 8}, k ≠ i → B k = {x, y} → B i = {p} →
          snubAdj x p = true ∨ snubAdj y p = true := by
        intro k i x y p hki hBk hBi
        obtain ⟨r, hr, s, hs, e⟩ := h_adjB k i hki
        rw [hBk, Finset.mem_insert, Finset.mem_singleton] at hr
        rw [hBi, Finset.mem_singleton] at hs; subst hs
        rcases hr with rfl | rfl
        · exact Or.inl e
        · exact Or.inr e
      have adj_kk : ∀ {k l : Fin 5} {x y u v : Fin 8}, k ≠ l → B k = {x, y} → B l = {u, v} →
          pairAdj x y u v = true := by
        intro k l x y u v hkl hBk hBl
        obtain ⟨r, hr, s, hs, e⟩ := h_adjB k l hkl
        have e' : snubAdj r s = true := e
        rw [hBk, Finset.mem_insert, Finset.mem_singleton] at hr
        rw [hBl, Finset.mem_insert, Finset.mem_singleton] at hs
        unfold pairAdj
        rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [e']
      have ha_m : a ∈ B ia := by rw [hBa]; simp
      have hb_m : b ∈ B ib := by rw [hBb]; simp
      have hx1_m : x1 ∈ B k1 := by rw [hBk1]; simp
      have hy1_m : y1 ∈ B k1 := by rw [hBk1]; simp
      have hx2_m : x2 ∈ B k2 := by rw [hBk2]; simp
      have hy2_m : y2 ∈ B k2 := by rw [hBk2]; simp
      have hx3_m : x3 ∈ B k3 := by rw [hBk3]; simp
      have hy3_m : y3 ∈ B k3 := by rw [hBk3]; simp
      exact no_caseB_ordered hab h1 h2 h3 hx12 hx23 eab e1 e2 e3
        (disj_k (hk_ne_ia k1 hk1) hx1_m ha_m) (disj_k (hk_ne_ib k1 hk1) hx1_m hb_m)
        (disj_k (hk_ne_ia k1 hk1) hy1_m ha_m) (disj_k (hk_ne_ib k1 hk1) hy1_m hb_m)
        (disj_k (hk_ne_ia k2 hk2) hx2_m ha_m) (disj_k (hk_ne_ib k2 hk2) hx2_m hb_m)
        (disj_k hk12.symm hx2_m hy1_m)
        (disj_k (hk_ne_ia k2 hk2) hy2_m ha_m) (disj_k (hk_ne_ib k2 hk2) hy2_m hb_m)
        (disj_k hk12.symm hy2_m hx1_m) (disj_k hk12.symm hy2_m hy1_m)
        (disj_k (hk_ne_ia k3 hk3) hx3_m ha_m) (disj_k (hk_ne_ib k3 hk3) hx3_m hb_m)
        (disj_k hk13.symm hx3_m hy1_m) (disj_k hk23.symm hx3_m hy2_m)
        (disj_k (hk_ne_ia k3 hk3) hy3_m ha_m) (disj_k (hk_ne_ib k3 hk3) hy3_m hb_m)
        (disj_k hk13.symm hy3_m hx1_m) (disj_k hk13.symm hy3_m hy1_m)
        (disj_k hk23.symm hy3_m hx2_m) (disj_k hk23.symm hy3_m hy2_m)
        (adj_k_sing (hk_ne_ia k1 hk1) hBk1 hBa) (adj_k_sing (hk_ne_ib k1 hk1) hBk1 hBb)
        (adj_k_sing (hk_ne_ia k2 hk2) hBk2 hBa) (adj_k_sing (hk_ne_ib k2 hk2) hBk2 hBb)
        (adj_k_sing (hk_ne_ia k3 hk3) hBk3 hBa) (adj_k_sing (hk_ne_ib k3 hk3) hBk3 hBb)
        (adj_kk hk12 hBk1 hBk2) (adj_kk hk13 hBk1 hBk3) (adj_kk hk23 hBk2 hBk3)
    have hj1m : j1 ∈ S1ᶜ := by rw [hS1c_eq]; simp
    have hj2m : j2 ∈ S1ᶜ := by rw [hS1c_eq]; simp
    have hj3m : j3 ∈ S1ᶜ := by rw [hS1c_eq]; simp
    rcases lt_or_gt_of_ne hp12 with h12 | h21
    · rcases lt_or_gt_of_ne hp23 with h23 | h32
      · exact run_caseB j1 j2 j3 p1 q1 p2 q2 p3 q3 hj1m hj2m hj3m hj12 hj13 hj23 hpq1 hpq2 hpq3 h12 h23 ep1 ep2 ep3 hBj1 hBj2 hBj3
      · rcases lt_or_gt_of_ne hp13 with h13 | h31
        · exact run_caseB j1 j3 j2 p1 q1 p3 q3 p2 q2 hj1m hj3m hj2m hj13 hj12 hj23.symm hpq1 hpq3 hpq2 h13 h32 ep1 ep3 ep2 hBj1 hBj3 hBj2
        · exact run_caseB j3 j1 j2 p3 q3 p1 q1 p2 q2 hj3m hj1m hj2m hj13.symm hj23.symm hj12 hpq3 hpq1 hpq2 h31 h12 ep3 ep1 ep2 hBj3 hBj1 hBj2
    · rcases lt_or_gt_of_ne hp13 with h13 | h31
      · exact run_caseB j2 j1 j3 p2 q2 p1 q1 p3 q3 hj2m hj1m hj3m hj12.symm hj23 hj13 hpq2 hpq1 hpq3 h21 h13 ep2 ep1 ep3 hBj2 hBj1 hBj3
      · rcases lt_or_gt_of_ne hp23 with h23 | h32
        · exact run_caseB j2 j3 j1 p2 q2 p3 q3 p1 q1 hj2m hj3m hj1m hj23 hj12.symm hj13.symm hpq2 hpq3 hpq1 h23 h31 ep2 ep3 ep1 hBj2 hBj3 hBj1
        · exact run_caseB j3 j2 j1 p3 q3 p2 q2 p1 q1 hj3m hj2m hj1m hj23.symm hj13.symm hj12.symm hpq3 hpq2 hpq1 h32 h21 ep3 ep2 ep1 hBj3 hBj2 hBj1

/-! ### Part 2: `HasCliqueMinor (identify snub u v) 5` for every non-edge `(u, v)` -/

private def collapse (u v w : Fin 8) : Fin 8 :=
  if w = v then u else w

private def proj (u v : Fin 8) : Fin 8 → Identified u v :=
  Quot.mk _

private lemma proj_collapse (u v w : Fin 8) : proj u v (collapse u v w) = proj u v w := by
  unfold collapse
  split_ifs with h
  · subst h
    exact Quot.sound ⟨rfl, rfl⟩
  · rfl

private lemma proj_eq_iff (u v r s : Fin 8) :
    proj u v r = proj u v s ↔ collapse u v r = collapse u v s := by
  constructor
  · intro h
    let f : Identified u v → Fin 8 := Quot.lift (collapse u v) (by
      intro x y ⟨hx, hy⟩
      subst hx; subst hy
      simp [collapse])
    exact congrArg f h
  · intro h
    rw [← proj_collapse u v r, ← proj_collapse u v s, h]

private def idAdjFast (u v r s : Fin 8) : Bool :=
  (r != v) && (s != v) && (r != s) &&
  (snubAdj r s || (r == u && snubAdj v s) || (s == u && snubAdj r v))

private lemma identify_adj_of_idAdjFast {u v r s : Fin 8} (h : idAdjFast u v r s = true) :
    (identify snub u v).Adj (proj u v r) (proj u v s) := by
  unfold idAdjFast at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hrv, hsv⟩, hrs⟩, hcase⟩
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    have hc := (proj_eq_iff u v r s).mp heq
    simp [collapse, hrv, hsv] at hc
    exact hrs hc
  · rcases hcase with (hadj | ⟨rfl, hadj⟩) | ⟨rfl, hadj⟩
    · exact ⟨r, s, hadj, rfl, rfl⟩
    · exact ⟨v, s, hadj, (Quot.sound ⟨rfl, rfl⟩).symm, rfl⟩
    · exact ⟨r, v, hadj, rfl, (Quot.sound ⟨rfl, rfl⟩).symm⟩

private lemma preconnected_singleton {V : Type*} (G : SimpleGraph V) (p : V) :
    (G.induce ({p} : Set V)).Preconnected := by
  intro ⟨x, hx⟩ ⟨y, hy⟩
  simp only [Set.mem_singleton_iff] at hx hy
  subst hx; subst hy
  exact SimpleGraph.Reachable.refl _

private lemma preconnected_triple {V : Type*} (G : SimpleGraph V) {x y z : V}
    (hxy : G.Adj x y) (hyz : z = x ∨ G.Adj y z) :
    (G.induce ({x, y, z} : Set V)).Preconnected := by
  have hy : y ∈ ({x, y, z} : Set V) := by simp
  have reach_y : ∀ a : ({x, y, z} : Set V), (G.induce ({x, y, z} : Set V)).Reachable a ⟨y, hy⟩ := by
    intro ⟨a, ha⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact SimpleGraph.Adj.reachable hxy
    · exact SimpleGraph.Reachable.refl _
    · rcases hyz with rfl | h
      · exact SimpleGraph.Adj.reachable hxy
      · exact SimpleGraph.Adj.reachable h.symm
  intro a b
  exact (reach_y a).trans (reach_y b).symm

private def witnessCheck (u v a b c d x y z : Fin 8) : Bool :=
  ((a != v) && (b != v) && (c != v) && (d != v) && (x != v) && (y != v) && (z != v)) &&
  ((a != b) && (a != c) && (a != d) && (b != c) && (b != d) && (c != d)) &&
  (((a != x) && (a != y) && (a != z)) &&
   ((b != x) && (b != y) && (b != z)) &&
   ((c != x) && (c != y) && (c != z)) &&
   ((d != x) && (d != y) && (d != z))) &&
  ((idAdjFast u v x y) && (z == x || idAdjFast u v y z)) &&
  ((idAdjFast u v a b) && (idAdjFast u v a c) && (idAdjFast u v a d) &&
   (idAdjFast u v b c) && (idAdjFast u v b d) && (idAdjFast u v c d)) &&
  ((idAdjFast u v a x || idAdjFast u v a y || idAdjFast u v a z) &&
   (idAdjFast u v b x || idAdjFast u v b y || idAdjFast u v b z) &&
   (idAdjFast u v c x || idAdjFast u v c y || idAdjFast u v c z) &&
   (idAdjFast u v d x || idAdjFast u v d y || idAdjFast u v d z))

private lemma hasCliqueMinor_of_witness (u v a b c d x y z : Fin 8)
    (hw : witnessCheck u v a b c d x y z = true) :
    HasCliqueMinor (identify snub u v) 5 := by
  unfold witnessCheck at hw
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨hv, hsing⟩, hsT⟩, hconnT⟩, heSing⟩, heST⟩
  rcases hv with ⟨⟨⟨⟨⟨⟨hav, hbv⟩, hcv⟩, hdv⟩, hxv⟩, hyv⟩, hzv⟩
  rcases hsing with ⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩
  rcases hsT with ⟨⟨⟨⟨⟨hax, hay⟩, haz⟩, ⟨⟨hbx, hby⟩, hbz⟩⟩, ⟨⟨hcx, hcy⟩, hcz⟩⟩, ⟨⟨hdx, hdy⟩, hdz⟩⟩
  rcases hconnT with ⟨exy, eyz⟩
  rcases heSing with ⟨⟨⟨⟨⟨eab, eac⟩, ead⟩, ebc⟩, ebd⟩, ecd⟩
  rcases heST with ⟨⟨⟨eaT, ebT⟩, ecT⟩, edT⟩
  let p := proj u v
  let branch : Fin 5 → Set (Identified u v) := fun i =>
    match i with
    | ⟨0, _⟩ => {p a}
    | ⟨1, _⟩ => {p b}
    | ⟨2, _⟩ => {p c}
    | ⟨3, _⟩ => {p d}
    | ⟨4, _⟩ => {p x, p y, p z}
  have pne : ∀ {r s : Fin 8}, r ≠ v → s ≠ v → r ≠ s → p r ≠ p s := by
    intro r s hrv hsv hrs heq
    have hc := (proj_eq_iff u v r s).mp heq
    simp [collapse, hrv, hsv] at hc
    exact hrs hc
  refine ⟨branch, ?_, ?_, ?_⟩
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact ⟨⟨p a, rfl⟩, preconnected_singleton _ _⟩
    | 1, _ => exact ⟨⟨p b, rfl⟩, preconnected_singleton _ _⟩
    | 2, _ => exact ⟨⟨p c, rfl⟩, preconnected_singleton _ _⟩
    | 3, _ => exact ⟨⟨p d, rfl⟩, preconnected_singleton _ _⟩
    | 4, _ =>
      refine ⟨⟨p x, by simp [branch]⟩, preconnected_triple _ (identify_adj_of_idAdjFast exy) ?_⟩
      rcases eyz with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (identify_adj_of_idAdjFast h)
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have disj_ss : ∀ {r s : Fin 8}, p r ≠ p s → Disjoint ({p r} : Set (Identified u v)) {p s} := by
      intro r s h; rw [Set.disjoint_singleton]; exact h
    have disj_sT : ∀ {r : Fin 8}, p r ≠ p x → p r ≠ p y → p r ≠ p z →
        Disjoint ({p r} : Set (Identified u v)) {p x, p y, p z} := by
      intro r hx hy hz
      rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [Set.mem_singleton_iff] at ht1; subst ht1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht2
      rcases ht2 with h | h | h
      · exact hx h
      · exact hy h
      · exact hz h
    match i, hi, j, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => exact absurd rfl hij
    | 0, _, 1, _ => exact disj_ss (pne hav hbv hab)
    | 1, _, 0, _ => exact (disj_ss (pne hav hbv hab)).symm
    | 0, _, 2, _ => exact disj_ss (pne hav hcv hac)
    | 2, _, 0, _ => exact (disj_ss (pne hav hcv hac)).symm
    | 0, _, 3, _ => exact disj_ss (pne hav hdv had)
    | 3, _, 0, _ => exact (disj_ss (pne hav hdv had)).symm
    | 1, _, 2, _ => exact disj_ss (pne hbv hcv hbc)
    | 2, _, 1, _ => exact (disj_ss (pne hbv hcv hbc)).symm
    | 1, _, 3, _ => exact disj_ss (pne hbv hdv hbd)
    | 3, _, 1, _ => exact (disj_ss (pne hbv hdv hbd)).symm
    | 2, _, 3, _ => exact disj_ss (pne hcv hdv hcd)
    | 3, _, 2, _ => exact (disj_ss (pne hcv hdv hcd)).symm
    | 0, _, 4, _ => exact disj_sT (pne hav hxv hax) (pne hav hyv hay) (pne hav hzv haz)
    | 4, _, 0, _ => exact (disj_sT (pne hav hxv hax) (pne hav hyv hay) (pne hav hzv haz)).symm
    | 1, _, 4, _ => exact disj_sT (pne hbv hxv hbx) (pne hbv hyv hby) (pne hbv hzv hbz)
    | 4, _, 1, _ => exact (disj_sT (pne hbv hxv hbx) (pne hbv hyv hby) (pne hbv hzv hbz)).symm
    | 2, _, 4, _ => exact disj_sT (pne hcv hxv hcx) (pne hcv hyv hcy) (pne hcv hzv hcz)
    | 4, _, 2, _ => exact (disj_sT (pne hcv hxv hcx) (pne hcv hyv hcy) (pne hcv hzv hcz)).symm
    | 3, _, 4, _ => exact disj_sT (pne hdv hxv hdx) (pne hdv hyv hdy) (pne hdv hzv hdz)
    | 4, _, 3, _ => exact (disj_sT (pne hdv hxv hdx) (pne hdv hyv hdy) (pne hdv hzv hdz)).symm
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have adj_ss : ∀ {r s : Fin 8}, idAdjFast u v r s = true →
        ∃ q1 ∈ ({p r} : Set (Identified u v)), ∃ q2 ∈ ({p s} : Set (Identified u v)),
          (identify snub u v).Adj q1 q2 := by
      intro r s h
      exact ⟨p r, rfl, p s, rfl, identify_adj_of_idAdjFast h⟩
    have adj_ss' : ∀ {r s : Fin 8}, idAdjFast u v r s = true →
        ∃ q1 ∈ ({p s} : Set (Identified u v)), ∃ q2 ∈ ({p r} : Set (Identified u v)),
          (identify snub u v).Adj q1 q2 := by
      intro r s h
      exact ⟨p s, rfl, p r, rfl, (identify_adj_of_idAdjFast h).symm⟩
    have adj_sT : ∀ {r : Fin 8},
        (idAdjFast u v r x = true ∨ idAdjFast u v r y = true) ∨ idAdjFast u v r z = true →
        ∃ q1 ∈ ({p r} : Set (Identified u v)), ∃ q2 ∈ ({p x, p y, p z} : Set (Identified u v)),
          (identify snub u v).Adj q1 q2 := by
      intro r h
      rcases h with (h | h) | h
      · exact ⟨p r, rfl, p x, by simp, identify_adj_of_idAdjFast h⟩
      · exact ⟨p r, rfl, p y, by simp, identify_adj_of_idAdjFast h⟩
      · exact ⟨p r, rfl, p z, by simp, identify_adj_of_idAdjFast h⟩
    have adj_Ts : ∀ {r : Fin 8},
        (idAdjFast u v r x = true ∨ idAdjFast u v r y = true) ∨ idAdjFast u v r z = true →
        ∃ q1 ∈ ({p x, p y, p z} : Set (Identified u v)), ∃ q2 ∈ ({p r} : Set (Identified u v)),
          (identify snub u v).Adj q1 q2 := by
      intro r h
      obtain ⟨q1, hq1, q2, hq2, e⟩ := adj_sT h
      exact ⟨q2, hq2, q1, hq1, e.symm⟩
    match i, hi, j, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => exact absurd rfl hij
    | 0, _, 1, _ => exact adj_ss eab
    | 1, _, 0, _ => exact adj_ss' eab
    | 0, _, 2, _ => exact adj_ss eac
    | 2, _, 0, _ => exact adj_ss' eac
    | 0, _, 3, _ => exact adj_ss ead
    | 3, _, 0, _ => exact adj_ss' ead
    | 1, _, 2, _ => exact adj_ss ebc
    | 2, _, 1, _ => exact adj_ss' ebc
    | 1, _, 3, _ => exact adj_ss ebd
    | 3, _, 1, _ => exact adj_ss' ebd
    | 2, _, 3, _ => exact adj_ss ecd
    | 3, _, 2, _ => exact adj_ss' ecd
    | 0, _, 4, _ => exact adj_sT eaT
    | 4, _, 0, _ => exact adj_Ts eaT
    | 1, _, 4, _ => exact adj_sT ebT
    | 4, _, 1, _ => exact adj_Ts ebT
    | 2, _, 4, _ => exact adj_sT ecT
    | 4, _, 2, _ => exact adj_Ts ecT
    | 3, _, 4, _ => exact adj_sT edT
    | 4, _, 3, _ => exact adj_Ts edT

private lemma hasCliqueMinor_identify_symm {u v : Fin 8}
    (h : HasCliqueMinor (identify snub u v) 5) :
    HasCliqueMinor (identify snub v u) 5 := by
  let f : Identified u v → Identified v u :=
    Quot.lift (Quot.mk _) (fun _ _ ⟨h1, h2⟩ => by subst h1; subst h2; exact (Quot.sound ⟨rfl, rfl⟩).symm)
  let g : Identified v u → Identified u v :=
    Quot.lift (Quot.mk _) (fun _ _ ⟨h1, h2⟩ => by subst h1; subst h2; exact (Quot.sound ⟨rfl, rfl⟩).symm)
  have hgf : ∀ x, g (f x) = x := fun x => Quot.inductionOn x (fun _ => rfl)
  have hf_inj : Function.Injective f := Function.LeftInverse.injective hgf
  have hf_adj : ∀ {a b}, (identify snub u v).Adj a b → (identify snub v u).Adj (f a) (f b) := by
    intro a b ⟨hne, hr⟩
    refine ⟨fun h => hne (hf_inj h), ?_⟩
    rcases hr with ⟨x, y, hadj, hx, hy⟩ | ⟨x, y, hadj, hx, hy⟩
    · exact Or.inl ⟨x, y, hadj, congrArg f hx, congrArg f hy⟩
    · exact Or.inr ⟨x, y, hadj, congrArg f hx, congrArg f hy⟩
  obtain ⟨branch, h_conn, h_disj, h_adj⟩ := h
  refine ⟨fun i => f '' branch i, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(h_conn i).1.image f, ?_⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨w⟩ := (h_conn i).2 ⟨x, hx⟩ ⟨y, hy⟩
    let φ : (identify snub u v).induce (branch i) →g (identify snub v u).induce (f '' branch i) :=
      ⟨fun z => ⟨f z.1, z.1, z.2, rfl⟩, fun hadj => hf_adj hadj⟩
    exact ⟨w.map φ⟩
  · intro i j hij
    exact Set.disjoint_image_of_injective hf_inj (h_disj hij)
  · intro i j hij
    obtain ⟨x, hx, y, hy, e⟩ := h_adj i j hij
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, hf_adj e⟩

private def findWitness : Fin 8 → Fin 8 → Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 1, 4, 7, 5, 6, 5)
  | ⟨0, _⟩, ⟨3, _⟩ => (0, 1, 4, 7, 5, 6, 5)
  | ⟨0, _⟩, ⟨7, _⟩ => (0, 2, 3, 5, 4, 1, 6)
  | ⟨1, _⟩, ⟨2, _⟩ => (0, 1, 4, 5, 6, 7, 6)
  | ⟨1, _⟩, ⟨3, _⟩ => (0, 1, 4, 5, 6, 7, 6)
  | ⟨1, _⟩, ⟨5, _⟩ => (1, 2, 3, 7, 4, 0, 6)
  | ⟨2, _⟩, ⟨4, _⟩ => (0, 1, 2, 6, 5, 3, 7)
  | ⟨3, _⟩, ⟨6, _⟩ => (0, 1, 3, 4, 5, 2, 7)
  | ⟨4, _⟩, ⟨6, _⟩ => (2, 3, 4, 5, 0, 1, 7)
  | ⟨5, _⟩, ⟨7, _⟩ => (0, 1, 4, 5, 3, 2, 6)
  | _, _ => (0, 0, 0, 0, 0, 0, 0)

private lemma findWitness_ok : ∀ u v : Fin 8, u < v → snubAdj u v = false →
    let w := findWitness u v
    witnessCheck u v w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2 = true := by
  decide

private lemma hasCliqueMinor_identify_lt {u v : Fin 8} (hlt : u < v) (hnadj : ¬ snub.Adj u v) :
    HasCliqueMinor (identify snub u v) 5 := by
  have hf : snubAdj u v = false := by
    cases h : snubAdj u v
    · rfl
    · exact absurd h hnadj
  exact hasCliqueMinor_of_witness u v _ _ _ _ _ _ _ (findWitness_ok u v hlt hf)

end OMA.S_mo_290435

theorem OMA.solution : type_of% @OMA.S_mo_290435.main := by
  refine ⟨8, by omega, OMA.S_mo_290435.snub, OMA.S_mo_290435.snub_ne_top, ?_⟩
  intro u v huv hnadj
  refine ⟨5, ?_, OMA.S_mo_290435.not_hasCliqueMinor_snub_five⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact OMA.S_mo_290435.hasCliqueMinor_identify_lt hlt hnadj
  · exact OMA.S_mo_290435.hasCliqueMinor_identify_symm
      (OMA.S_mo_290435.hasCliqueMinor_identify_lt hgt (fun h => hnadj h.symm))
