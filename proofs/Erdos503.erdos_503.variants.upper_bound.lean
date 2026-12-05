import FormalConjectures.ErdosProblems.«503»

/-!
# Blokhuis's bound for isosceles sets

Quadratic moments bound two-distance sets. In a coloring without rainbow triangles,
a nonspanning color supplies a homogeneous block. Its directions are orthogonal
to those of the complement, and the block is cospherical in its own direction space.

The argument uses Blokhuis’s polynomial method (*Few-distance sets*, 1984)
and Gallai’s structure theorem for edge colorings (1967).
-/

namespace Blokhuis

open Module Finset EuclideanGeometry
open scoped RealInnerProductSpace

variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def capacity (n : ℕ) := (n + 2).choose 2

private def Triangle (p : ι → E) := ∀ i j k, IsIsosceles (p i) (p j) (p k)

private def Bounds [Fintype ι] (p : ι → E) :=
  Fintype.card ι ≤ capacity (finrank ℝ E) ∧ ∀ (c : E) (r : ℝ), 0 < r →
    (∀ i, dist (p i) c = r) → Fintype.card ι + 1 ≤ capacity (finrank ℝ E)

variable [FiniteDimensional ℝ E]

private theorem twoDistAt [Fintype ι] (p : ι → E) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ i j, i ≠ j → dist (p i) (p j) = a ∨ dist (p i) (p j) = b) :
    Fintype.card ι ≤ capacity (finrank ℝ E) ∧
    ∀ r : ℝ, 0 < r → (∀ i, ‖p i‖ = r) → Fintype.card ι + 1 ≤ capacity (finrank ℝ E) := by
  classical
  let J := Fin (finrank ℝ E)
  let e := stdOrthonormalBasis ℝ E
  let z (i : ι) (k : Option J) := k.elim 1 (fun t ↦ ⟪e t, p i⟫)
  -- The extra coordinate is 1, so these products include the constant and linear moments.
  let M : (ι → ℝ) →ₗ[ℝ] (Sym2 (Option J) → ℝ) := LinearMap.pi fun s ↦
    ∑ i, (Sym2.lift ⟨fun k l ↦ z i k * z i l, fun _ _ ↦ mul_comm ..⟩ s) • LinearMap.proj i
  have entry (w : ι → ℝ) (k l : Option J) :
      M w s(k,l) = ∑ i, w i * (z i k * z i l) := by simp [M, mul_comm]
  let u (i : ι) := ‖p i‖ ^ 2
  let h (i j : ι) := ⟪p i, p j⟫
  have coords (i j : ι) : h i j = ∑ k : J, z i (.some k) * z j (.some k) := by
    simpa [h, z, real_inner_comm (p i)] using (e.sum_inner_mul_inner (p i) (p j)).symm
  have traceM (w : ι → ℝ) : ∑ i, w i * u i = ∑ k : J, M w s(some k,some k) := by
    have self (i) : u i = h i i := (real_inner_self_eq_norm_sq _).symm
    simp_rw [entry, self, coords, mul_sum, sum_comm (s := (univ : Finset ι))]
  have inj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    intro w hw
    have mass : ∑ i, w i = 0 := by simpa [entry, z] using congrFun hw s(none,none)
    have lin (k : J) : ∑ i, w i * z i (.some k) = 0 := by
      simpa [entry, z] using congrFun hw s(none,some k)
    have quad (k l : J) : ∑ i, w i * (z i (.some k) * z i (.some l)) = 0 := by
      simpa [entry] using congrFun hw s(some k,some l)
    have normM : ∑ i, w i * u i = 0 := by simp [traceM, hw]
    have dotM (i : ι) : ∑ j, w j * h i j = 0 := by
      simp_rw [coords, mul_sum, sum_comm (s := (univ : Finset ι))]
      simp [mul_left_comm (w _), ← mul_sum, lin]
    have sqM (i : ι) : ∑ j, w j * (h i j) ^ 2 = 0 := by
      simp_rw [coords, pow_two, sum_mul, mul_sum, sum_comm (s := (univ : Finset ι))]
      have regroup (t a b c d : ℝ) : t * (a * b * (c * d)) = a * c * (t * (b * d)) := by ring
      simp_rw [regroup]
      simp [← mul_sum, quad]
    -- Each row of H is quadratic in its second point. Symmetrizing gives the distance polynomial.
    let H (i j : ι) := (u i) ^ 2 - (a ^ 2 + b ^ 2) * u i + a ^ 2 * b ^ 2 / 2 + u i * u j +
      (a ^ 2 + b ^ 2 - 4 * u i) * h i j + 2 * (h i j) ^ 2
    have rows (i : ι) : ∑ j, w j * H i j = 0 := by
      simp only [H, mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (w _), ← mul_sum,
        mass, normM, dotM, sqM, zero_mul, mul_zero, add_zero]
    have transpose : ∑ i, ∑ j, w i * (w j * H j i) = 0 := by
      rw [sum_comm]
      simp_rw [mul_left_comm (w _) (w _), ← mul_sum, rows, mul_zero, sum_const_zero]
    have split (i j : ι) : H i j + H j i =
        (dist (p i) (p j) ^ 2 - a ^ 2) * (dist (p i) (p j) ^ 2 - b ^ 2) := by
      simp only [H, h, real_inner_comm (p j) (p i), dist_eq_norm, norm_sub_sq_real, u]
      ring
    have diag (i j : ι) : H i j + H j i = if i = j then a ^ 2 * b ^ 2 else 0 := by
      rw [split]
      split_ifs with hij
      · simp [hij]
      · rcases hd i j hij with d | d <;> simp [d]
    have hz : ∑ i, w i * (w i * (a ^ 2 * b ^ 2)) = 0 := by
      calc
        _ = ∑ i, ∑ j, w i * (w j * (H i j + H j i)) := by simp [diag, mul_ite]
        _ = 0 := by
          simp only [mul_add, sum_add_distrib, transpose, add_zero]
          simp_rw [← mul_sum, rows, mul_zero, sum_const_zero]
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ show 0 ≤ w j * (w j * (a ^ 2 * b ^ 2)) by
      rw [← mul_assoc, ← sq]; positivity)).mp hz i (mem_univ _)
    simpa [ne_of_gt ha, ne_of_gt hb] using hi
  have dim : finrank ℝ (Sym2 (Option J) → ℝ) = capacity (finrank ℝ E) := by
    simp [capacity, Sym2.card, J]
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi, dim] at le
  refine ⟨le, fun r hr hs ↦ ?_⟩
  by_contra! hn
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_pi, dim]; omega)).mp inj
  -- On a sphere the trace equals the mass times the squared radius.
  obtain ⟨w, hw⟩ := sur (Pi.single s(none,none) 1)
  have mass : ∑ i, w i = 1 := by simpa [entry, z] using congrFun hw s(none,none)
  have normM := traceM w
  simp [hw, u, hs, ← sum_mul, mass] at normM
  exact (ne_of_gt hr) normM

section Colors

variable {f : ι → ι → ℝ} {s : Finset ι} {c : ℝ} {x y z v : ι}

private abbrev Chain (f : ι → ι → ℝ) (s : Finset ι) (c : ℝ) :=
  Relation.ReflTransGen fun x y ↦ x ∈ s ∧ y ∈ s ∧ f x y = c

private abbrev Spans (f : ι → ι → ℝ) (s : Finset ι) (c : ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, Chain f s c x y

variable (hs : ∀ i j, f i j = f j i)
variable (ht : ∀ i j k, f i j = f j k ∨ f j k = f k i ∨ f k i = f i j)

include hs in
private theorem chain_rev (h : Chain f s c x y) : Chain f s c y x := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.head ⟨e.2.1, e.1, (hs _ _).trans e.2.2⟩

include hs ht in
private theorem chain_color (hz : z ∈ s) (h : Chain f s c x y) (sep : ¬ Chain f s c x z) :
    f x z = f y z := by
  induction h with
  | refl => rfl
  | @tail i j hi e ih =>
    have : f i z ≠ c := fun he ↦ sep (hi.tail ⟨e.1, hz, he⟩)
    have : f j z ≠ c := fun he ↦ sep ((hi.tail e).tail ⟨e.2.1, hz, he⟩)
    grind only [ht i j z, hs z i, e.2.2]

variable [DecidableEq ι]

private theorem touches (hv : v ∉ s) (hx : x ∈ s) (h : Spans f (insert v s) c) :
    ∃ u ∈ s, f v u = c ∧ Chain f s c u x := by
  have path := h v (by simp) x (by simp [hx])
  induction path with
  | refl => contradiction
  | @tail i j _ e ih =>
    rcases mem_insert.mp e.1 with rfl | hi
    · exact ⟨j, hx, e.2.2, .refl⟩
    · obtain ⟨u, hu, he, p⟩ := ih hi
      exact ⟨u, hu, he, p.tail ⟨hi, hx, e.2.2⟩⟩

-- If two other colors meet v, deleting v preserves connectivity in color c.
include hs ht in
private theorem keep_color (hv : v ∉ s) (hc : Spans f (insert v s) c) (hx : x ∈ s) (hy : y ∈ s)
    (cols : f v x ≠ c ∧ f v y ≠ c ∧ f v x ≠ f v y) : Spans f s c := by
  have rev {i j} (p : Chain f s c i j) := chain_rev hs p
  have cross {i j} (hi : i ∈ s) (hj : j ∈ s) (sep : ¬ Chain f s c j i) :
      f v i = c ∨ f v i = f j i := by
    obtain ⟨u, hu, he, p⟩ := touches hv hj hc
    have far : ¬ Chain f s c u i := fun q ↦ sep ((rev p).trans q)
    have := chain_color hs ht hi p far
    have : f u i ≠ c := fun e ↦ far (.single ⟨hu, hi, e⟩)
    grind only [ht v u i, hs i v]
  have xy : Chain f s c x y := by
    by_contra h
    grind only [cross hy hx h, cross hx hy (mt rev h), hs x y]
  have all (i) (hi : i ∈ s) : Chain f s c x i := by
    by_contra h
    have := cross hy hi (fun p ↦ h (xy.trans (rev p)))
    grind only [cross hx hi (mt rev h), chain_color hs ht hi xy h, hs i x, hs i y]
  exact fun i hi j hj ↦ (rev (all i hi)).trans (all j hj)

include hs ht in
private theorem no_three {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (sz : 1 < s.card) :
    ¬ (Spans f s a ∧ Spans f s b ∧ Spans f s c) := by
  induction s using Finset.induction_on with
  | empty => simp at sz
  | @insert v s hv ih =>
    rintro ⟨ha, hb, hc⟩
    obtain ⟨w, hw⟩ := card_pos.mp (by simpa [hv] using sz)
    obtain ⟨x, hx, ex, _⟩ := touches hv hw ha
    obtain ⟨y, hy, ey, _⟩ := touches hv hw hb
    obtain ⟨z, hz, ez, _⟩ := touches hv hw hc
    apply ih (one_lt_card.mpr ⟨x, hx, y, hy, by grind only⟩)
    exact ⟨keep_color hs ht hv ha hy hz (by grind only), keep_color hs ht hv hb hx hz (by grind only),
      keep_color hs ht hv hc hx hy (by grind only)⟩

variable (f) in
include hs ht in
private theorem gallai [Fintype ι] (pos : ∀ i j, i ≠ j → 0 < f i j) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ i j, i ≠ j → f i j = a ∨ f i j = b) ∨
    ∃ B : Finset ι, 2 ≤ B.card ∧ B ≠ univ ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ k ∉ B, f i k = f j k := by
  classical
  by_contra! h
  have conn (x y : ι) (ne : x ≠ y) : Spans f univ (f x y) := by
    let B := univ.filter (Chain f univ (f x y) x)
    have mem i : i ∈ B ↔ Chain f univ (f x y) x i := by simp [B]
    by_cases full : B = univ
    · have all u := (mem u).1 (show u ∈ B by simp [full])
      exact fun i _ j _ ↦ (chain_rev hs (all i)).trans (all j)
    have card := one_lt_card.mpr ⟨x, (mem x).2 .refl, y, (mem y).2 (.single ⟨by simp, by simp, rfl⟩), ne⟩
    obtain ⟨i, hi, j, hj, k, hk, H⟩ := h.2 B card full
    have col u (hu : u ∈ B) := chain_color hs ht (mem_univ k) ((mem u).1 hu) (mt (mem k).2 hk)
    exact (H ((col i hi).symm.trans (col j hj))).elim
  obtain ⟨x, y, hxy, _, _⟩ := h.1 1 1 zero_lt_one zero_lt_one
  have ha := pos x y hxy
  obtain ⟨z, w, hzw, h₁, _⟩ := h.1 _ _ ha ha
  obtain ⟨u, t, hut, h₂, h₃⟩ := h.1 _ _ ha (pos z w hzw)
  exact no_three hs ht h₁.symm h₃.symm h₂.symm (one_lt_card.mpr ⟨x, mem_univ _, y, mem_univ _, hxy⟩)
    ⟨conn x y hxy, conn z w hzw, conn u t hut⟩

end Colors

private def directions (p : ι → E) : Submodule ℝ E :=
  Submodule.span ℝ {v | ∃ i j, p i - p j = v}

private def shift (p : ι → E) (o i : ι) : directions p :=
  ⟨p i - p o, Submodule.subset_span ⟨i, o, rfl⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma shift_dist (p : ι → E) (o i j : ι) :
    dist (shift p o i) (shift p o j) = dist (p i) (p j) := dist_sub_right ..

private lemma block_sphere (p : ι → E) (o : ι) (hp : Function.Injective p) [Nontrivial ι]
    (c : E) (r : ℝ) (h : ∀ i, dist (p i) c = r) :
    ∃ (z : directions p) (s : ℝ), 0 < s ∧ ∀ i, dist (shift p o i) z = s := by
  let V := (directions p).toAffineSubspace
  let : Nonempty V := ⟨⟨0, (directions p).zero_mem⟩⟩
  have hV : Set.range (fun i ↦ p i - p o) ⊆ V := by
    rintro _ ⟨i, rfl⟩; exact (shift p o i).property
  obtain ⟨z, hz, s, hs⟩ := (cospherical_iff_exists_mem_of_finiteDimensional hV).mp
    ⟨c - p o, r, by rintro _ ⟨i, rfl⟩; simpa only [dist_sub_right] using h i⟩
  have he (i : ι) : dist (shift p o i) (⟨z, hz⟩ : directions p) = s := hs _ ⟨i, rfl⟩
  refine ⟨⟨z, hz⟩, s, ?_, he⟩
  obtain ⟨j, hj⟩ := exists_ne o
  have ht := dist_triangle_right (shift p o j) (shift p o o) (⟨z, hz⟩ : directions p)
  rw [he, he, shift_dist] at ht
  linarith [dist_pos.mpr (hp.ne hj)]

omit [FiniteDimensional ℝ E] in
private theorem centers_orthogonal (p : ι → E) {c w : E}
    (hc : ∀ i j, dist (p i) c = dist (p j) c) (hw : ∀ i j, dist (p i) w = dist (p j) w) :
    c - w ∈ (directions p)ᗮ := by
  have h : directions p ≤ (innerSL ℝ (c - w)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, j, rfl⟩
    exact inner_vsub_vsub_of_dist_eq_of_dist_eq (hw j i) (hc j i)
  exact ((directions p).mem_orthogonal' _).mpr fun _ hx ↦ h hx

private theorem rank_split (p : ι → E) (t : κ → E)
    (h : ∀ i j k, dist (p i) (t k) = dist (p j) (t k)) :
    finrank ℝ (directions p) + finrank ℝ (directions t) ≤ finrank ℝ E := by
  have hle : directions t ≤ (directions p)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, l, rfl⟩
    exact centers_orthogonal p (fun i j ↦ h i j k) (fun i j ↦ h i j l)
  rw [← (directions p).finrank_add_finrank_orthogonal]
  exact Nat.add_le_add_left (Submodule.finrank_mono hle) _

private theorem rank_drop (p : ι → E) {c w : E} (hne : c ≠ w)
    (hc : ∀ i j, dist (p i) c = dist (p j) c) (hw : ∀ i j, dist (p i) w = dist (p j) w) :
    finrank ℝ (directions p) < finrank ℝ E := by
  apply Submodule.finrank_lt
  intro ht
  have h := centers_orthogonal p hc hw
  simp [ht, sub_eq_zero, hne] at h

private lemma capacity_add (d e : ℕ) :
    capacity d + capacity e + d * e = capacity (d + e) + 1 := by
  have twice (n : ℕ) : 2 * capacity n = (n + 2) * (n + 1) := by
    simpa only [capacity, Nat.choose_one_right, Nat.mul_comm 2] using
      (Nat.add_one_mul_choose_eq (n + 1) 1).symm
  nlinarith [twice d, twice e, twice (d + e)]

private lemma combine {x y d e n : ℕ} (hx : 2 ≤ x) (hl : x + 1 ≤ capacity d)
    (hr : y ≤ capacity e) (hdims : d + e ≤ n) :
    x + y ≤ capacity n ∧ (d < n → x + y + 1 ≤ capacity n) := by
  have hm : capacity e ≤ capacity (n - d) := Nat.choose_le_choose 2 (by omega)
  have hs := capacity_add d (n - d)
  rw [Nat.add_sub_of_le (by omega : d ≤ n)] at hs
  refine ⟨by omega, fun h => ?_⟩
  have hd : 0 < d := by
    cases d with
    | zero => simp [capacity] at hl; omega
    | succ d => omega
  have := Nat.mul_pos hd (Nat.sub_pos_of_lt h)
  omega

private theorem bound {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ι → E) (hp : Function.Injective p) (ht : Triangle p) :
    Bounds p := by
  classical
  rcases gallai (fun i j => dist (p i) (p j)) (fun i j => dist_comm ..) ht
      (fun i j hij => dist_pos.mpr (hp.ne hij)) with ⟨a, b, ha, hb, hd⟩ | ⟨B, hB, hproper, hblock⟩
  · refine ⟨(twoDistAt p a b ha hb hd).1, fun c r hr hc => ?_⟩
    apply (twoDistAt (fun i => p i - c) a b ha hb (by simpa only [dist_sub_right] using hd)).2 r hr
    simpa only [dist_eq_norm] using hc
  let u := fun i : B => p i
  let v := fun j : ↥Bᶜ => p j
  have hu : Function.Injective u := hp.comp Subtype.val_injective
  have hcards : Fintype.card B + Fintype.card ↥Bᶜ = Fintype.card ι := by
    simpa only [Fintype.card_coe] using B.card_add_card_compl
  have htwo : 2 ≤ Fintype.card B := by simpa using hB
  have hne : 0 < Fintype.card ↥Bᶜ := by simpa using B.card_lt_iff_ne_univ.mpr hproper
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hne
  have hcross (i i' : B) (j : ↥Bᶜ) : dist (u i) (v j) = dist (u i') (v j) :=
    hblock i i.2 i' i'.2 j (Finset.mem_compl.mp j.2)
  have restrict {T : Finset ι} (o : T) (hlt : Fintype.card T < Fintype.card ι) :
      Bounds (shift (fun t : T => p t) o) := by
    apply bound (shift _ o)
    · intro x y h
      exact Subtype.ext (hp (sub_left_inj.mp (congrArg Subtype.val h)))
    intro x y z
    simpa only [IsIsosceles, shift_dist] using ht (x : ι) y z
  have nt := Fintype.one_lt_card_iff_nontrivial.mp htwo
  obtain ⟨c, r, hr, hs⟩ := block_sphere u i hu (v j) _ (fun a => hcross a i j)
  have hleft := (restrict i (by omega)).2 c r hr hs
  have hright := (restrict j (by omega)).1
  have h := combine htwo hleft hright (rank_split u v hcross)
  rw [hcards] at h
  refine ⟨h.1, fun center rad hrad hS => h.2 ?_⟩
  apply rank_drop u (c := center) (w := v j) _ (fun a b => (hS a).trans (hS b).symm)
    (fun a b => hcross a b j)
  intro heq
  have hz : dist (v j) center = rad := hS j
  exact hrad.ne (by simpa [heq] using hz)
termination_by Fintype.card ι
decreasing_by simpa using hlt

end Blokhuis

theorem OMA.solution :
    type_of% @Erdos503.erdos_503.variants.upper_bound := by
  classical
  rintro n _ ⟨A, hA, rfl⟩
  by_cases h : A.Finite
  · let := h.fintype
    have ht : Blokhuis.Triangle (Subtype.val : A → _) := by
      intro i j k
      rcases eq_or_ne i j with rfl | hij
      · exact Or.inr (Or.inl (dist_comm ..))
      rcases eq_or_ne j k with rfl | hjk
      · exact Or.inr (Or.inr (dist_comm ..))
      rcases eq_or_ne i k with rfl | hik
      · exact Or.inl (dist_comm ..)
      exact hA.2 i.2 j.2 k.2 (Subtype.val_injective.ne hij)
        (Subtype.val_injective.ne hjk) (Subtype.val_injective.ne hik)
    simpa [Blokhuis.capacity] using
      (Blokhuis.bound (Subtype.val : A → _) Subtype.val_injective ht).1
  · simp [Set.Infinite.ncard h]
