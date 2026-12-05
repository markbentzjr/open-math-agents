import OMAReductions.R_Erdos101_erdos_101_R19_H2_R4
import Mathlib

/-!
# A linear common apex set for a book of four triples

First count oriented triples and find two first vertices with a dense set of common
ordered pairs. Apply the same bipartite Cauchy--Schwarz count to that relation.
Triple membership forces the four poles and every apex to be distinct.
-/

namespace OMA.TriangleBook

open Finset
open scoped Classical

private theorem common_pair {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    {d : ℝ} (hd : 0 < d) (ha : 2 ≤ d ^ 2 * A.card) (hb : 0 < B.card)
    (dense : d * A.card * B.card ≤ (∑ b ∈ B, ((A.filter (fun a => R a b)).card : ℝ))) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧
      d ^ 2 / 2 * B.card ≤ ((B.filter (fun b => R x b ∧ R y b)).card : ℝ) := by
  classical
  let G (b : β) := A.filter fun a => R a b
  let f (b : β) : ℝ := (G b).card
  let C (p : α × α) := B.filter fun b => R p.1 b ∧ R p.2 b
  have hb' : (0 : ℝ) < B.card := by exact_mod_cast hb
  have ha' : (0 : ℝ) < A.card := by
    by_contra! h
    have : (A.card : ℝ) = 0 := le_antisymm h (by positivity)
    norm_num [this] at ha
  have cauchy : (∑ b ∈ B, f b) ^ 2 ≤ B.card * ∑ b ∈ B, (f b) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  change d * A.card * B.card ≤ ∑ b ∈ B, f b at dense
  have hsq : d ^ 2 * A.card ^ 2 * B.card ≤ ∑ b ∈ B, (f b) ^ 2 := by
    apply le_of_mul_le_mul_left (a := (B.card : ℝ)) _ hb'
    have h := pow_le_pow_left₀ (show 0 ≤ d * A.card * B.card by positivity) dense 2
    nlinarith [h.trans cauchy]
  have hdeg : ∑ b ∈ B, f b ≤ A.card * B.card := by
    calc
      _ ≤ ∑ _b ∈ B, (A.card : ℝ) := sum_le_sum fun b _ => by
        dsimp [f, G]
        exact_mod_cast (Finset.card_filter_le A _)
      _ = _ := by simp [mul_comm]
  have exchange : (∑ p ∈ A.offDiag, ((C p).card : ℝ)) =
      ∑ b ∈ B, ((f b)^2 - f b) := by
    let RR (p : α × α) (b : β) := R p.1 b ∧ R p.2 b
    have equal (b : β) : (A.offDiag.filter fun p => RR p b) = (G b).offDiag := by
      ext p
      simp only [mem_filter, mem_offDiag, G, RR]
      tauto
    have decomp (b : β) : (((G b).offDiag.card : ℕ) : ℝ) = (f b)^2 - f b := by
      rw [offDiag_card, Nat.cast_sub (by exact Nat.le_mul_self _ : (G b).card ≤ (G b).card * (G b).card)]
      push_cast
      simp [f, pow_two]
    have natEq : (∑ p ∈ A.offDiag, (C p).card) = ∑ b ∈ B, (G b).offDiag.card := by
      exact (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := A.offDiag) (t := B) RR).trans (Finset.sum_congr rfl fun b _ => congrArg Finset.card (equal b))
    have realEq := congrArg (fun k : ℕ => (k : ℝ)) natEq
    push_cast at realEq
    simpa only [decomp] using realEq
  rw [sum_sub_distrib] at exchange
  have hlow : d ^ 2 / 2 * B.card * A.card ^ 2 ≤ ∑ p ∈ A.offDiag, ((C p).card : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg ha'.le hb'.le)]
  have hA2 : 2 ≤ A.card := by
    by_contra! hh
    have h1 : ∑ b ∈ B, f b ≤ A.card * B.card := hdeg
    have hd1 : d ≤ 1 := by nlinarith [mul_pos ha' hb']
    nlinarith [sq_nonneg (1-d), mul_nonneg (by nlinarith : 0 ≤ 1 - d^2) ha'.le,
      (show (A.card : ℝ) ≤ 1 by exact_mod_cast (by omega : A.card ≤ 1))]
  have nonempty : A.offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hA2
    exact ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩⟩
  by_contra! no
  have small : ∑ p ∈ A.offDiag, ((C p).card : ℝ) <
      ∑ _p ∈ A.offDiag, (d ^ 2 / 2 * B.card) :=
    Finset.sum_lt_sum_of_nonempty nonempty fun p hp =>
      no p.1 (mem_offDiag.mp hp).1 p.2 (mem_offDiag.mp hp).2.1 (mem_offDiag.mp hp).2.2
  have hcard : (A.offDiag.card : ℝ) ≤ A.card ^ 2 := by
    exact_mod_cast (show A.offDiag.card ≤ A.card ^ 2 by rw [offDiag_card, pow_two]; omega)
  simp only [sum_const, nsmul_eq_mul] at small
  nlinarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ d^2/2*B.card by positivity)]

end OMA.TriangleBook

namespace OMA.TriangleBook

open Finset
open scoped Classical

private theorem filter_product_count {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) :
    ((A ×ˢ B).filter (fun p => R p.1 p.2)).card = ∑ b ∈ B, (A.filter fun a => R a b).card := by
  simp only [Finset.card_filter, Finset.sum_product_right]

theorem extract_book {α : Type*} (c : ℝ) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (S : Finset α) (T : Finset (Finset α)), N ≤ S.card →
      T ⊆ S.powersetCard 3 → c * (S.card : ℝ)^3 ≤ T.card →
      ∃ (x0 x1 y0 y1 : α) (W : Finset α),
        x0 ∈ S ∧ x1 ∈ S ∧ y0 ∈ S ∧ y1 ∈ S ∧
        x0 ≠ x1 ∧ x0 ≠ y0 ∧ x0 ≠ y1 ∧ x1 ≠ y0 ∧ x1 ≠ y1 ∧ y0 ≠ y1 ∧
        W ⊆ S ∧ x0 ∉ W ∧ x1 ∉ W ∧ y0 ∉ W ∧ y1 ∉ W ∧ δ * (S.card : ℝ) ≤ W.card ∧
        ∀ z ∈ W, ({x0,y0,z} : Finset α) ∈ T ∧ ({x0,y1,z} : Finset α) ∈ T ∧
          ({x1,y0,z} : Finset α) ∈ T ∧ ({x1,y1,z} : Finset α) ∈ T := by
  let e := c^2/2
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2/c^2) (2/e^2))
  refine ⟨e^2/2, by positivity, N, ?_⟩
  intro S T hsize hT hdense
  have hm : max (2/c^2) (2/e^2) < (S.card : ℝ) := hN.trans_le (by exact_mod_cast hsize)
  have h1 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp ((le_max_left _ _).trans_lt hm)
  have h2 := (div_lt_iff₀ (sq_pos_of_pos he)).mp ((le_max_right _ _).trans_lt hm)
  have hpos : (0 : ℝ) < S.card := lt_trans (by positivity : (0:ℝ) < 2/c^2) ((le_max_left _ _).trans_lt hm)
  let R (x : α) (v : α × α) := ({x, v.1, v.2} : Finset α) ∈ T
  let triples := (S ×ˢ (S ×ˢ S)).filter (fun v => R v.1 v.2)
  have hcover : T ⊆ triples.image (fun v => ({v.1,v.2.1,v.2.2} : Finset α)) := by
    intro F hF
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (hT hF)
    obtain ⟨x,y,z,_,_,_,rfl⟩ := Finset.card_eq_three.mp hcard
    exact Finset.mem_image.mpr ⟨(x,y,z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hsub (by simp), Finset.mem_product.mpr ⟨hsub (by simp), hsub (by simp)⟩⟩, hF⟩, rfl⟩
  have ht : T.card ≤ ∑ v ∈ S ×ˢ S, (S.filter fun x => R x v).card := by
    calc T.card ≤ triples.card := (Finset.card_le_card hcover).trans Finset.card_image_le
         _ = _ := by convert! filter_product_count S (S ×ˢ S) R using 1 <;> congr!
  have hd1 : c * S.card * (S ×ˢ S).card ≤ ∑ v ∈ S ×ˢ S, ((S.filter fun x => R x v).card : ℝ) := by
    have htR : (T.card : ℝ) ≤ ∑ v ∈ S ×ˢ S, ((S.filter fun x => R x v).card : ℝ) := by exact_mod_cast ht
    have hh := hdense.trans htR
    simpa [Finset.card_product, pow_succ, mul_assoc] using hh
  obtain ⟨x0,hx0,x1,hx1,hxx,hpair⟩ := common_pair S (S ×ˢ S) R hc
    (by linarith) (by rw [Finset.card_product]; exact Nat.mul_pos (by exact_mod_cast hpos) (by exact_mod_cast hpos)) (by convert! hd1 using 1; congr!)
  let Q (y z : α) := R x0 (y,z) ∧ R x1 (y,z)
  have hd2 : e * S.card * S.card ≤ ∑ z ∈ S, ((S.filter fun y => Q y z).card : ℝ) := by
    have hh : e * (S ×ˢ S).card ≤ (((S ×ˢ S).filter (fun yz => Q yz.1 yz.2)).card : ℝ) := by
      convert! hpair using 1; congr!
    have ce : ((S ×ˢ S).filter (fun yz => Q yz.1 yz.2)).card = ∑ z ∈ S, (S.filter fun y => Q y z).card := by
      convert! filter_product_count S S Q using 1 <;> congr!
    rw [ce, Finset.card_product] at hh
    push_cast at hh
    simpa [mul_assoc] using hh
  obtain ⟨y0,hy0,y1,hy1,hyy,hW⟩ := common_pair S S Q he (by linarith) (by exact_mod_cast hpos) (by convert! hd2 using 1; congr!)
  let W := S.filter fun z => Q y0 z ∧ Q y1 z
  have hwSize : e^2/2*S.card ≤ (W.card : ℝ) := by
    convert! hW using 1; congr!
  have distinct {x y z : α} (hr : R x (y,z)) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    have sz := (Finset.mem_powersetCard.mp (hT hr)).2
    constructor
    · rintro rfl; simp at sz; have := Finset.card_le_two (a := x) (b := z); omega
    constructor
    · rintro rfl
      have heq : ({x,y,x} : Finset α) = {x,y} := by ext; simp; tauto
      rw [heq] at sz
      have := Finset.card_le_two (a := x) (b := y)
      omega
    · rintro rfl; simp at sz; have := Finset.card_le_two (a := x) (b := y); omega
  have members {z} (hz : z ∈ W) := (Finset.mem_filter.mp hz).2
  have someW : W.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < e^2 / 2 * S.card) hwSize)
  obtain ⟨z,hz⟩ := someW
  have wz := members hz
  exact ⟨x0,x1,y0,y1,W,hx0,hx1,hy0,hy1,hxx,(distinct wz.1.1).1,(distinct wz.2.1).1,
    (distinct wz.1.2).1,(distinct wz.2.2).1,hyy,Finset.filter_subset ..,
    fun h => (distinct (members h).1.1).2.1 rfl, fun h => (distinct (members h).1.2).2.1 rfl,
    fun h => (distinct (members h).1.1).2.2 rfl, fun h => (distinct (members h).2.1).2.2 rfl,
    hwSize, fun z hz => ⟨(members hz).1.1,(members hz).2.1,(members hz).1.2,(members hz).2.2⟩⟩

end OMA.TriangleBook

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R4.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R19_H2_R4.H1
  convert! OMA.TriangleBook.extract_book (α := ℝ²) using 1; congr!
