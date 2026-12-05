import OMAStatements.S_erdos_836
import Mathlib

/-!
Erdős Problem 836 as stated here: an intersecting r-uniform hypergraph that is not
2-colourable has two distinct edges meeting in at least r/4 vertices.

The lemmas in namespace OMA.E836 are taken from the public Lean proof by Linmiao Xu
(github.com/linrock/math-proofs, erdos-836, Proofs/Erdos836Unified435.lean and
Proofs/DegreeThreeVertexReplacementAndNineEdgeBound836.lean, Apache License 2.0), which adapts
the port in WoshuaJolk/jig-verifier (Apache License 2.0) of Liam Price, A Linear Intersection
Bound (April 2026): if distinct edges meet in at most t vertices then r <= 2 t + 1.
Only the declarations used here are kept. Our own: the final theorem for the statement of this site.
-/

namespace OMA.E836

variable {V : Type*}

def IsUniform (r : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, e.card = r

def IsIntersecting [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ H, ∀ e₂ ∈ H, (e₁ ∩ e₂).Nonempty

def activeVertices [DecidableEq V] (H : Finset (Finset V)) : Finset V :=
  H.biUnion id

def IsProperColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

def IsTwoColorable (H : Finset (Finset V)) : Prop :=
  ∃ c : V → Fin 2, IsProperColoring H c

theorem nonempty_of_not_isTwoColorable {H : Finset (Finset V)} (h : ¬ IsTwoColorable H) :
    H.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact h ⟨fun _ => 0, fun e he => absurd he (Finset.notMem_empty e)⟩

theorem mem_activeVertices_of_mem_edge [DecidableEq V] {H : Finset (Finset V)} {e : Finset V}
    {v : V} (he : e ∈ H) (hv : v ∈ e) : v ∈ activeVertices H := by
  simpa [activeVertices] using ⟨e, he, hv⟩

def subsetColoring [DecidableEq V] (T : Finset V) : V → Fin 2 :=
  fun u => if u ∈ T then 0 else 1

def IsProperBipartitionSet [DecidableEq V] (H : Finset (Finset V)) (B : Finset V) : Prop :=
  ∀ e ∈ H, (e ∩ B).Nonempty ∧ (e \ B).Nonempty

theorem isTwoColorable_of_isProperBipartitionSet [DecidableEq V]
    {H : Finset (Finset V)} {B : Finset V} (h : IsProperBipartitionSet H B) :
    IsTwoColorable H := by
  refine ⟨subsetColoring B, ?_⟩
  intro e he
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h e he
  obtain ⟨hxe, hxB⟩ := Finset.mem_inter.mp hx
  obtain ⟨hye, hyB⟩ := Finset.mem_sdiff.mp hy
  refine ⟨x, hxe, y, hye, ?_⟩
  simp [subsetColoring, hxB, hyB]

theorem initial_isProperBipartitionSet_sdiff [DecidableEq V] {r : ℕ}
    {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H)
    {A : Finset V} (hA : A ∈ H) :
    Disjoint A (activeVertices H \ A) ∧
      IsProperBipartitionSet (H.erase A) (activeVertices H \ A) := by
  refine ⟨disjoint_sdiff_self_right, ?_⟩
  intro e he
  obtain ⟨hne, heH⟩ := Finset.mem_erase.mp he
  constructor
  · have hnot : ¬ e ⊆ A := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hunif A hA, hunif e heH]))
    obtain ⟨x, hxe, hxA⟩ := Finset.not_subset.mp hnot
    exact ⟨x, Finset.mem_inter.mpr ⟨hxe, Finset.mem_sdiff.mpr ⟨mem_activeVertices_of_mem_edge heH hxe, hxA⟩⟩⟩
  · obtain ⟨x, hx⟩ := hinter e heH A hA
    obtain ⟨hxe, hxA⟩ := Finset.mem_inter.mp hx
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hxe, ?_⟩⟩
    intro hxB
    exact (Finset.mem_sdiff.mp hxB).2 hxA

theorem exists_minimal_properBipartitionSet [DecidableEq V] {r : ℕ}
    {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H)
    {A : Finset V} (hA : A ∈ H) :
    ∃ B : Finset V, B ⊆ activeVertices H ∧ Disjoint A B ∧
      IsProperBipartitionSet (H.erase A) B ∧
      ∀ C : Finset V, C ⊆ activeVertices H → Disjoint A C →
        IsProperBipartitionSet (H.erase A) C → B.card ≤ C.card := by
  classical
  let choices : Finset (Finset V) :=
    (activeVertices H).powerset.filter (fun B =>
      Disjoint A B ∧ IsProperBipartitionSet (H.erase A) B)
  have hinit := initial_isProperBipartitionSet_sdiff hunif hinter hA
  have hne : choices.Nonempty := by
    refine ⟨activeVertices H \ A, Finset.mem_filter.mpr ⟨?_, hinit⟩⟩
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  obtain ⟨B, hB, hmin⟩ := choices.exists_min_image Finset.card hne
  obtain ⟨hB_pow, hB_disj, hB_prop⟩ := Finset.mem_filter.mp hB
  refine ⟨B, Finset.mem_powerset.mp hB_pow, hB_disj, hB_prop, ?_⟩
  intro C hC_sub hC_disj hC_prop
  exact hmin C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC_sub, hC_disj, hC_prop⟩)

theorem exists_edge_sdiff_eq_singleton_of_mem_anchor [DecidableEq V] {r : ℕ}
    (hr : 2 ≤ r) {H : Finset (Finset V)} (hunif : IsUniform r H) (hnot2 : ¬ IsTwoColorable H)
    {A B : Finset V} (hA : A ∈ H) (hd : Disjoint A B)
    (hp : IsProperBipartitionSet (H.erase A) B) {x : V} (hx : x ∈ A) :
    ∃ F ∈ H, F ≠ A ∧ F \ B = {x} := by
  have hnot : ¬ IsProperBipartitionSet H (insert x B) :=
    fun h => hnot2 (isTwoColorable_of_isProperBipartitionSet h)
  unfold IsProperBipartitionSet at hnot
  push Not at hnot
  obtain ⟨F, hF, hbad⟩ := hnot
  have hFA : F ≠ A := by
    intro heq
    subst heq
    have h1 : (F ∩ insert x B).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_self x B⟩⟩
    have hcard : 0 < (F.erase x).card := by
      rw [Finset.card_erase_of_mem hx, hunif F hF]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
    obtain ⟨hyx, hyF⟩ := Finset.mem_erase.mp hy
    have h2 : (F \ insert x B).Nonempty := by
      refine ⟨y, Finset.mem_sdiff.mpr ⟨hyF, ?_⟩⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨hyx, Finset.disjoint_left.mp hd hyF⟩
    exact h2.ne_empty (hbad h1)
  have hprop := hp F (Finset.mem_erase.mpr ⟨hFA, hF⟩)
  have h1 : (F ∩ insert x B).Nonempty := by
    obtain ⟨b, hb⟩ := hprop.1
    obtain ⟨hbF, hbB⟩ := Finset.mem_inter.mp hb
    exact ⟨b, Finset.mem_inter.mpr ⟨hbF, Finset.mem_insert_of_mem hbB⟩⟩
  have hsub : F ⊆ insert x B := Finset.sdiff_eq_empty_iff_subset.mp (hbad h1)
  refine ⟨F, hF, hFA, Finset.Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨hyF, hyB⟩ := Finset.mem_sdiff.mp hy
    rw [Finset.mem_singleton]
    exact (Finset.mem_insert.mp (hsub hyF)).resolve_right hyB
  · obtain ⟨y, hy⟩ := hprop.2
    obtain ⟨hyF, hyB⟩ := Finset.mem_sdiff.mp hy
    have hyx : y = x := (Finset.mem_insert.mp (hsub hyF)).resolve_right hyB
    subst hyx
    exact Finset.singleton_subset_iff.mpr hy

theorem exists_edge_inter_eq_singleton_of_minimal_properBipartitionSet [DecidableEq V]
    {H : Finset (Finset V)} {A B : Finset V}
    (hB_sub : B ⊆ activeVertices H) (hd : Disjoint A B)
    (hp : IsProperBipartitionSet (H.erase A) B)
    (hmin : ∀ C : Finset V, C ⊆ activeVertices H → Disjoint A C →
      IsProperBipartitionSet (H.erase A) C → B.card ≤ C.card)
    {b : V} (hb : b ∈ B) :
    ∃ E ∈ H, E ≠ A ∧ E ∩ B = {b} := by
  have hnot : ¬ IsProperBipartitionSet (H.erase A) (B.erase b) := by
    intro h
    have hle := hmin (B.erase b) (Finset.Subset.trans (Finset.erase_subset b B) hB_sub)
      (hd.mono_right (Finset.erase_subset b B)) h
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨b, hb⟩
    rw [Finset.card_erase_of_mem hb] at hle
    omega
  unfold IsProperBipartitionSet at hnot
  push Not at hnot
  obtain ⟨E, hE, hbad⟩ := hnot
  have hprop := hp E hE
  have hempty : ¬ (E ∩ B.erase b).Nonempty := by
    intro hne
    have h2 : (E \ B.erase b).Nonempty :=
      hprop.2.mono (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.erase_subset b B))
    exact h2.ne_empty (hbad hne)
  have hsub : E ∩ B ⊆ {b} := by
    intro z hz
    obtain ⟨hzE, hzB⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_singleton]
    by_contra hzb
    exact hempty ⟨z, Finset.mem_inter.mpr ⟨hzE, Finset.mem_erase.mpr ⟨hzb, hzB⟩⟩⟩
  obtain ⟨z, hz⟩ := hprop.1
  have hzb := Finset.mem_singleton.mp (hsub hz)
  subst hzb
  exact ⟨E, (Finset.mem_erase.mp hE).2, (Finset.mem_erase.mp hE).1,
    Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hz)⟩

theorem r_le_two_mul_add_one_of_forall_card_inter_le [DecidableEq V] {r t : ℕ}
    (hr : 2 ≤ r) {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H)
    (hnot2 : ¬ IsTwoColorable H)
    (ht : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ t) :
    r ≤ 2 * t + 1 := by
  classical
  obtain ⟨A, hA⟩ := nonempty_of_not_isTwoColorable hnot2
  obtain ⟨B, hB_sub, hd, hp, hmin⟩ := exists_minimal_properBipartitionSet hunif hinter hA
  have hANE : A.Nonempty := Finset.card_pos.mp (by rw [hunif A hA]; omega)
  let hA_sub : Nonempty A := hANE.to_subtype
  choose F hFG hFA hred using fun x : A =>
    exists_edge_sdiff_eq_singleton_of_mem_anchor hr hunif hnot2 hA hd hp x.property
  have hxF (x : A) : x.val ∈ F x := by
    have h := Finset.mem_sdiff.mp ((hred x).symm ▸ Finset.mem_singleton_self x.val)
    exact h.1
  have hfred (x : A) (z : V) (hz : z ∈ F x) (hzB : z ∉ B) : z = x.val := by
    have : z ∈ F x \ B := Finset.mem_sdiff.mpr ⟨hz, hzB⟩
    rwa [hred x, Finset.mem_singleton] at this
  have hFinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    apply hfred y x.val
    · rw [← hxy]; exact hxF x
    · exact Finset.disjoint_left.mp hd x.property
  have hdegree (b : V) (hb : b ∈ B) :
      r - t ≤ (Finset.univ.filter fun y : A => b ∈ F y).card := by
    obtain ⟨E, hE, hEA, hEB⟩ :=
      exists_edge_inter_eq_singleton_of_minimal_properBipartitionSet hB_sub hd hp hmin hb
    have hother : (Finset.univ.filter fun y : A => b ∉ F y).card ≤ (E ∩ A).card := by
      apply Finset.card_le_card_of_injOn (fun y : A => y.val)
      · intro y hy
        have hyb : b ∉ F y := (Finset.mem_filter.mp hy).2
        obtain ⟨z, hz⟩ := hinter E hE (F y) (hFG y)
        obtain ⟨hzE, hzF⟩ := Finset.mem_inter.mp hz
        have hzB : z ∉ B := by
          intro hzB
          have hzb : z = b := by
            have hz_in : z ∈ E ∩ B := Finset.mem_inter.mpr ⟨hzE, hzB⟩
            rwa [hEB, Finset.mem_singleton] at hz_in
          exact hyb (hzb ▸ hzF)
        have hzy := hfred y z hzF hzB
        exact Finset.mem_inter.mpr ⟨by simpa only [hzy] using hzE, y.property⟩
      · exact fun x _ y _ h => Subtype.ext h
    have hcount :
        (Finset.univ.filter fun y : A => b ∈ F y).card +
          (Finset.univ.filter fun y : A => b ∉ F y).card = r := by
      rw [Finset.card_filter_add_card_filter_not]
      simpa using hunif A hA
    have htE := ht E hE A hA hEA
    omega
  let x : A := Classical.choice hA_sub
  let P : Finset V := F x ∩ B
  have hP : P.card = r - 1 := by
    have h := Finset.card_inter_add_card_sdiff (F x) B
    rw [hred x, Finset.card_singleton, hunif (F x) (hFG x)] at h
    dsimp [P]
    omega
  have hdouble :
      (∑ y : A, (P.filter fun b => b ∈ F y).card) =
        ∑ b ∈ P, (Finset.univ.filter fun y : A => b ∈ F y).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun y : A => fun b : V => b ∈ F y)
  have hlower : P.card * (r - t) ≤ ∑ b ∈ P, (Finset.univ.filter fun y : A => b ∈ F y).card := by
    calc
      P.card * (r - t) = ∑ _b ∈ P, (r - t) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun b hb => hdegree b (Finset.mem_inter.mp hb).2
  have hdiag : (P.filter fun b => b ∈ F x).card = P.card := by
    congr 1
    apply Finset.filter_eq_self.mpr
    intro b hb
    exact (Finset.mem_inter.mp hb).1
  have hupper : (∑ y : A, (P.filter fun b => b ∈ F y).card) ≤ P.card + (r - 1) * t := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), hdiag]
    have hbound : (∑ y ∈ Finset.univ.erase x, (P.filter fun b => b ∈ F y).card) ≤ (r - 1) * t := by
      calc
        _ ≤ ∑ _y ∈ Finset.univ.erase x, t := by
          apply Finset.sum_le_sum
          intro y hy
          have hyx := (Finset.mem_erase.mp hy).1
          calc
            (P.filter fun b => b ∈ F y).card ≤ (F x ∩ F y).card := by
              apply Finset.card_le_card
              intro b hb
              obtain ⟨hbP, hby⟩ := Finset.mem_filter.mp hb
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbP).1, hby⟩
            _ ≤ t := ht (F x) (hFG x) (F y) (hFG y) (fun h => hyx (hFinj h).symm)
        _ = (r - 1) * t := by simp [hunif A hA, mul_comm]
    omega
  rw [← hdouble, hP] at hlower
  rw [hP] at hupper
  have hrt : r - t ≤ t + 1 := by
    by_contra hh
    have hh_lt : t + 1 < r - t := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hh_lt (by omega : 0 < r - 1)
    nlinarith
  omega

end OMA.E836

theorem OMA.solution : type_of% @OMA.S_erdos_836.main := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro r hr E hunif hinter _ hnot2
  by_contra hcon
  push Not at hcon
  have ht : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ (r - 1) / 4 := by
    intro e he f hf hne
    have h := hcon e he f hf hne
    have h' : 4 * (e ∩ f).card < r := by
      have h4 : (4 : ℝ) * ((e ∩ f).card : ℝ) < (r : ℝ) := by linarith
      exact_mod_cast h4
    omega
  have hnot2' : ¬ OMA.E836.IsTwoColorable E := fun ⟨c, hc⟩ => hnot2 ⟨c, hc⟩
  have hfin := OMA.E836.r_le_two_mul_add_one_of_forall_card_inter_le hr hunif hinter hnot2' ht
  omega
