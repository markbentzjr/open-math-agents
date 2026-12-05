import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1

namespace AstraErdos23

open Finset SimpleGraph
open scoped Classical

def Adj8 (i j : Fin 8) : Prop := j = i + 3 ∨ j = i + 4 ∨ j = i + 5
instance (i j : Fin 8) : Decidable (Adj8 i j) := by unfold Adj8; infer_instance

def rotateCut (s : Fin 4) (i : Fin 8) : Bool := decide ((i.val+8-s.val)%8 < 4)

def foldClass (i j : Fin 8) : Fin 5 := ![0,0,2,2,4,1,1,3] (j-i)

private theorem omit_ok : ∀ i j k : Fin 8, j ≠ i → k ≠ i → Adj8 j k →
    foldClass i j + 1 = foldClass i k ∨ foldClass i k + 1 = foldClass i j := by decide +kernel

theorem weighted_sum {α β : Type*} [Fintype β] [DecidableEq β]
    (W : Finset α) (f : α → β) (g : β → ℕ) :
    (∑ x ∈ W, g (f x)) = ∑ i, (W.filter (fun x => f x = i)).card * g i := by
  rw [← sum_fiberwise' W f g]
  simp

def cutPairs (s : Fin 4) : Finset (Fin 8 × Fin 8) := match s with
  | 0 => {(0,3),(3,0),(4,7),(7,4)}
  | 1 => {(0,5),(5,0),(1,4),(4,1)}
  | 2 => {(1,6),(6,1),(2,5),(5,2)}
  | 3 => {(2,7),(7,2),(3,6),(6,3)}

private theorem membership : ∀ s : Fin 4, ∀ i j : Fin 8,
    (i,j) ∈ cutPairs s ↔ Adj8 i j ∧ rotateCut s i = rotateCut s j := by decide +kernel

def poly (a : Fin 8 → ℕ) (s : Fin 4) := ∑ ij ∈ cutPairs s, a ij.1 * a ij.2

private theorem expand (w : Fin 8 → ℕ) (s : Fin 4) :
    (∑ i, ∑ j, w i * w j * (if Adj8 i j ∧ rotateCut s i = rotateCut s j then 1 else 0)) =
      poly w s := by
  rw [← Fintype.sum_prod_type']
  unfold poly
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  · congr 1
    ext p
    rcases p with ⟨i,j⟩
    simp [membership]

private theorem eight (f : Fin 8 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) = _
  omega

private theorem small_poly (w : Fin 8 → ℕ) (hw : ∑ i, w i = 25) (hmin : ∀ i, 2 ≤ w i) :
    ∃ s, poly w s ≤ 44 := by
  let e (i : Fin 8) := w i - 2
  have hi (i : Fin 8) : w i = 2 + e i := by specialize hmin i; dsimp [e]; omega
  rw [eight] at hw
  simp_rw [hi] at hw
  let a := e 0 + e 2 + e 4 + e 6
  let b := e 1 + e 3 + e 5 + e 7
  have total : a + b = 9 := by dsimp [a,b]; omega
  have product : a*b ≤ 20 := by
    have ar : a ≤ 9 := by omega
    have br : b = 9-a := by omega
    rw [br]; interval_cases a <;> decide
  have extra : e 0*e 3 + e 4*e 7 + e 0*e 5 + e 1*e 4 +
      e 1*e 6 + e 2*e 5 + e 2*e 7 + e 3*e 6 ≤ a*b := by
    dsimp [a,b]; ring_nf; omega
  have allCost : poly w 0 + poly w 1 + poly w 2 + poly w 3 ≤ 176 := by
    simp (disch := decide) only [poly, cutPairs, Finset.sum_insert, Finset.sum_singleton]
    simp_rw [hi]
    nlinarith only [extra,product,hw]
  by_contra! h
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  omega

/-- For a Wagner-graph image, the hard branch of R3 admits a cut with
at most 22 undirected monochromatic edges. -/
theorem wagner_cut (G : SimpleGraph (Fin 25))
    (hard : ∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
        g u+1=g v ∨ g v+1=g u)
    (f : Fin 25 → Fin 8) (hom : ∀ u v, G.Adj u v → Adj8 (f u) (f v)) :
    ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u=c v then 1 else 0) ≤ (44:ℕ) := by
  classical
  let W : Finset (Fin 25) := univ
  let w (i : Fin 8) := (W.filter (fun u => f u = i)).card
  have hw : (∑ i, w i) = 25 := by
    simpa [W,w] using (weighted_sum W f (fun _ => 1)).symm
  have hmin (i : Fin 8) : 2 ≤ w i := by
    by_contra! h
    obtain ⟨x,hx⟩ := Finset.card_le_one_iff_subset_singleton.mp
      (show (W.filter (fun u => f u = i)).card ≤ 1 by change w i ≤ 1; omega)
    have away (u : Fin 25) (hu : u ≠ x) : f u ≠ i := by
      intro he
      exact hu (Finset.mem_singleton.mp (hx (by simp [W,he])))
    exact hard x ⟨fun u => foldClass i (f u), fun u v hu hv h =>
      omit_ok i _ _ (away u hu) (away v hv) (hom u v h)⟩
  obtain ⟨s,hs⟩ := small_poly w hw hmin
  let charge (i j : Fin 8) : ℕ := if Adj8 i j ∧ rotateCut s i = rotateCut s j then 1 else 0
  refine ⟨fun u => rotateCut s (f u), le_trans ?_ ((expand w s).le.trans hs)⟩
  calc
    _ ≤ ∑ u ∈ W, ∑ v ∈ W, charge (f u) (f v) := by
      apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
      by_cases h : G.Adj u v ∧ rotateCut s (f u) = rotateCut s (f v)
      · simp [charge,h,hom u v h.1]
      · simp [h]
    _ = ∑ i, ∑ j, w i * w j * charge i j := by
      rw [weighted_sum W f (fun i => ∑ v ∈ W, charge i (f v))]
      simp_rw [weighted_sum W f (charge _), mul_sum, mul_assoc]; rfl

end AstraErdos23

namespace AstraErdos23
open Finset SimpleGraph
open scoped Classical

def Adj11 (i j : Fin 11) : Prop := j=i+4 ∨ j=i+5 ∨ j=i+6 ∨ j=i+7
instance (i j : Fin 11) : Decidable (Adj11 i j) := by unfold Adj11; infer_instance
def fold11 (i j : Fin 11) : Fin 8 := ![0,0,1,2,2,3,4,5,5,6,7] (j-i)
private theorem fold11_ok : ∀ i j k : Fin 11, j ≠ i → k ≠ i → Adj11 j k →
    Adj8 (fold11 i j) (fold11 i k) := by decide +kernel

private def bit (p i : Fin 11) : ℕ := if p=i then 1 else 0
private def shape (p i : Fin 11) : ℕ := 2 + bit p (i-4) + bit p i + bit p (i+4)
-- Use natural-number subtraction after adding one whole period.
private def paint11 (p i : Fin 11) : Bool := decide ((i.val+22-p.val-3)%11 < 5)

private theorem cut11 : ∀ p : Fin 11, (∑ i,∑ j, shape p i * shape p j *
    (if Adj11 i j ∧ paint11 p i = paint11 p j then 1 else 0)) = 36 := by decide +kernel

private theorem profile (w : Fin 11 → ℕ) (total : (∑ i, w i) = 25)
    (lower : ∀ i : Fin 11, 9 ≤ ∑ j, if Adj11 i j then w j else 0) :
    ∃ p : Fin 11, ∀ i, w i = shape p i := by
  let d (i : Fin 11) := ∑ j, if Adj11 i j then w j else 0
  let e (i : Fin 11) := d i - 9
  have de (i) : d i = 9 + e i := by have hh : 9 ≤ d i := lower i; dsimp [e]; omega
  have regular : ∀ j : Fin 11, (∑ i : Fin 11, if Adj11 i j then 1 else (0:ℕ)) = 4 := by
    decide +kernel
  have sumD : (∑ i, d i) = 100 := calc
    _ = ∑ j, (∑ i : Fin 11, if Adj11 i j then 1 else (0:ℕ)) * w j := by
      dsimp [d]; rw [sum_comm]; simp only [sum_mul,ite_mul,one_mul,zero_mul]
    _ = _ := by simp_rw [regular]; rw [← mul_sum,total]; decide
  have sumE : (∑ i, e i) = 1 := by
    simp only [de,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sumD
    omega
  obtain ⟨p,hp⟩ : ∃ p, e p ≠ 0 := by
    by_contra! h; simp [h] at sumE
  have parts := sum_erase_add _ e (mem_univ p)
  rw [sumE] at parts
  have zero : (∑ i ∈ univ.erase p, e i) = 0 := by omega
  have hb (i) : e i = bit p i := by
    by_cases h : p=i
    · subst i; simp [bit]; omega
    · simpa [bit,h] using (sum_eq_zero_iff.mp zero i (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩))
  have cover : ∀ i j : Fin 11,
      (if Adj11 (i-4) j then 1 else (0:ℕ)) + (if Adj11 i j then 1 else 0) +
      (if Adj11 (i+4) j then 1 else 0) = 1 + (if i=j then 1 else 0) := by decide +kernel
  refine ⟨p,fun i => ?_⟩
  have deg3 : d (i-4) + d i + d (i+4) = 25 + w i := by
    dsimp only [d]
    rw [←sum_add_distrib,←sum_add_distrib]
    have terms (j) := congrArg (fun z : ℕ => z * w j) (cover i j)
    simp only [add_mul,ite_mul,one_mul,zero_mul] at terms
    simp_rw [terms]
    simp [total, sum_add_distrib]
  simp only [de,hb] at deg3
  unfold shape; omega

theorem andrasfai4_cut (G : SimpleGraph (Fin 25))
    (hard : ∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
        g u+1=g v ∨ g v+1=g u)
    (mindeg : ∀ u, 9 ≤ G.degree u) (f : Fin 25 → Fin 11)
    (hom : ∀ u v, G.Adj u v → Adj11 (f u) (f v)) :
    ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u=c v then 1 else 0) ≤ (44:ℕ) := by
  classical
  by_cases hit : Function.Surjective f
  · let W : Finset (Fin 25) := univ
    let w (i : Fin 11) := (W.filter (fun u => f u = i)).card
    have hw : (∑ i, w i) = 25 := by
      simpa [W,w] using (weighted_sum W f (fun _ => 1)).symm
    have degw (i : Fin 11) : 9 ≤ ∑ j, if Adj11 i j then w j else 0 := by
      obtain ⟨u, rfl⟩ := hit i
      calc
        9 ≤ G.degree u := mindeg u
        _ ≤ (W.filter (fun v => Adj11 (f u) (f v))).card := by
          rw [← G.card_neighborFinset_eq_degree]; apply card_le_card
          intro v hv; exact mem_filter.mpr ⟨mem_univ _,hom _ _ ((G.mem_neighborFinset _ _).mp hv)⟩
        _ = ∑ j, if Adj11 (f u) j then w j else 0 := by
          rw [card_filter,weighted_sum W f (fun j => if Adj11 (f u) j then 1 else 0)]
          simp [w,mul_ite]
    obtain ⟨p, hp⟩ := profile w hw degw
    let charge (i j : Fin 11) : ℕ := if Adj11 i j ∧ paint11 p i = paint11 p j then 1 else 0
    refine ⟨fun u => paint11 p (f u),?_⟩
    calc
      _ ≤ ∑ u ∈ W, ∑ v ∈ W, charge (f u) (f v) := by
        apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
        by_cases h : G.Adj u v ∧ paint11 p (f u) = paint11 p (f v)
        · simp [charge,h,hom u v h.1]
        · simp [h]
      _ = ∑ i, ∑ j, w i * w j * charge i j := by
        rw [weighted_sum W f (fun i => ∑ v ∈ W, charge i (f v))]
        simp_rw [weighted_sum W f (charge _), mul_sum, mul_assoc]; rfl
      _ = 36 := by simp_rw [hp]; exact cut11 p
      _ ≤ 44 := by decide
  · obtain ⟨i,hi⟩ : ∃ i, ∀ u, f u ≠ i := by simpa [Function.Surjective] using hit
    exact wagner_cut G hard (fun u => fold11 i (f u))
      (fun u v h => fold11_ok i _ _ (hi _) (hi _) (hom u v h))
end AstraErdos23

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.H3 := AstraErdos23.andrasfai4_cut
