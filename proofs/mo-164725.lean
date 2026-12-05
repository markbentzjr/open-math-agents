import OMAStatements.S_mo_164725
import Mathlib

open Polynomial Finset UniqueFactorizationMonoid

namespace ProductWeights

noncomputable def code {A : Type} (i : A → ℕ) (s : Multiset A) : Polynomial ℕ :=
  ⟨AddMonoidAlgebra.ofCoeff (s.map i).toFinsupp⟩

lemma code_coeff {A : Type} (i : A → ℕ) (s : Multiset A) (n : ℕ) :
    (code i s).coeff n = (s.map i).count n := rfl

lemma code_add {A : Type} (i : A → ℕ) (s t : Multiset A) :
    code i (s + t) = code i s + code i t := by
  ext n
  simp [code_coeff]

lemma code_inj {A : Type} [DecidableEq A] {S : Set A} {i : A → ℕ}
    (hi : Set.InjOn i S) {s t : Multiset A}
    (hs : ∀ a ∈ s, a ∈ S) (ht : ∀ a ∈ t, a ∈ S)
    (h : code i s = code i t) : s = t := by
  have cnt (u : Multiset A) (hu : ∀ a ∈ u, a ∈ S) {a : A} (ha : a ∈ S) :
      (u.map i).count (i a) = u.count a := by
    by_cases hmem : a ∈ u
    · exact Multiset.count_map_eq_count i u (fun _ hx _ hy => hi (hu _ hx) (hu _ hy)) a hmem
    · rw [Multiset.count_eq_zero.mpr fun hm => by
        obtain ⟨b, hb, he⟩ := Multiset.mem_map.mp hm
        exact hmem ((hi (hu b hb) ha he) ▸ hb), Multiset.count_eq_zero.mpr hmem]
  ext a
  by_cases ha : a ∈ S
  · simpa only [code_coeff, cnt s hs ha, cnt t ht ha] using
      congrArg (fun P : Polynomial ℕ => P.coeff (i a)) h
  · rw [Multiset.count_eq_zero.mpr (fun hm => ha (hs _ hm)),
      Multiset.count_eq_zero.mpr (fun hm => ha (ht _ hm))]

lemma separate (P : Finset (Polynomial ℕ)) :
    ∃ n : ℕ, Set.InjOn (fun p : Polynomial ℕ => p.eval n) (P : Set (Polynomial ℕ)) := by
  classical
  let φ : ℕ →+* ℤ := Nat.castRingHom ℤ
  let diff : Polynomial ℕ × Polynomial ℕ → Polynomial ℤ :=
    fun pq => pq.1.map φ - pq.2.map φ
  let bad := (P ×ˢ P).biUnion fun pq => (diff pq).roots.toFinset
  let n := bad.sup Int.natAbs + 1
  have hn : (n : ℤ) ∉ bad := fun hm => by
    have h := Finset.le_sup (f := Int.natAbs) hm
    change n ≤ bad.sup Int.natAbs at h
    dsimp [n] at h
    omega
  refine ⟨n, fun p hp q hq (he : p.eval n = q.eval n) => ?_⟩
  by_contra hne
  have hd : diff (p,q) ≠ 0 :=
    sub_ne_zero.mpr fun hpq => hne (Polynomial.map_injective φ Nat.cast_injective hpq)
  refine hn (Finset.mem_biUnion.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩,
    Multiset.mem_toFinset.mpr ((mem_roots hd).mpr ?_)⟩)
  change (p.map φ - q.map φ).eval (φ n) = 0
  rw [eval_sub, eval_map_apply, eval_map_apply, he, sub_self]

end ProductWeights

theorem OMA.solution : type_of% @OMA.S_mo_164725.main := by
  open ProductWeights in
  classical
  intro K _ F hmonic
  let S := F.biUnion fun p => (normalizedFactors p).toFinset
  let e := Fintype.equivFin ↥S
  let i (p : Polynomial K) : ℕ := if hp : p ∈ S then (e ⟨p, hp⟩).val else 0
  have hi : Set.InjOn i (S : Set (Polynomial K)) := fun a ha b hb hh => by
    simpa [i, show a ∈ S from ha, show b ∈ S from hb, Fin.val_inj] using hh
  have hmem {p} (hp : p ∈ F) : ∀ a ∈ normalizedFactors p, a ∈ (S : Set (Polynomial K)) :=
    fun a ha => Finset.mem_biUnion.mpr ⟨p, hp, Multiset.mem_toFinset.mpr ha⟩
  let cp (p : Polynomial K) := code i (normalizedFactors p)
  have hcp {a b : Polynomial K} (ha : a.Monic) (hb : b.Monic) :
      cp (a*b) = cp a + cp b := by
    simp only [cp, normalizedFactors_mul ha.ne_zero hb.ne_zero, code_add]
  have hz : ∀ x ∈ F, x ≠ 0 := fun x hx => (hmonic x hx).ne_zero
  let P := (F ×ˢ F).image fun ab => cp ab.1 + cp ab.2
  obtain ⟨n, hn⟩ := separate P
  let w (p : Polynomial K) := (cp p).eval n
  have pairing {a b c d} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F) :
      a*b = c*d ↔ w a + w b = w c + w d := by
    have hab := hcp (hmonic a ha) (hmonic b hb)
    have hcd := hcp (hmonic c hc) (hmonic d hd)
    change a*b = c*d ↔ (cp a).eval n + (cp b).eval n = (cp c).eval n + (cp d).eval n
    rw [← eval_add, ← eval_add]
    constructor
    · intro hh
      rw [← hab, ← hcd, hh]
    · intro hh
      have inP {x y} (hx : x ∈ F) (hy : y ∈ F) : cp x + cp y ∈ P :=
        Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩
      have hcode := hn (inP ha hb) (inP hc hd) hh
      rw [← hab, ← hcd] at hcode
      have hm {x y} (hx : x ∈ F) (hy : y ∈ F) :
          ∀ z ∈ normalizedFactors (x*y), z ∈ (S : Set (Polynomial K)) := by
        rw [normalizedFactors_mul (hz x hx) (hz y hy)]
        exact fun z hz => (Multiset.mem_add.mp hz).elim (hmem hx z) (hmem hy z)
      have hfac := code_inj hi (hm ha hb) (hm hc hd) hcode
      exact eq_of_monic_of_associated ((hmonic a ha).mul (hmonic b hb))
        ((hmonic c hc).mul (hmonic d hd))
        ((associated_iff_normalizedFactors_eq_normalizedFactors
          (mul_ne_zero (hz a ha) (hz b hb)) (mul_ne_zero (hz c hc) (hz d hd))).mpr hfac)
  refine ⟨w, ?_, fun a ha b hb c hc d hd => pairing ha hb hc hd⟩
  intro a ha b hb hh
  exact mul_right_cancel₀ (hz a ha)
    ((pairing ha ha hb ha).mpr (congrArg (fun n : ℕ => n + w a) hh))