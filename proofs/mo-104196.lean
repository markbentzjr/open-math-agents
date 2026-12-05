import OMAStatements.S_mo_104196
import Mathlib

/-!
mo-104196: maximal commutative subalgebras of the two-by-two matrices over
ZMod 4 of orders 16 and 32. Both are centralizers: of the swap matrix, and of
the pair 2*E12, 2*E21.

AI-assisted (Claude). Credit @timlantin.
-/
namespace OMA.P104196

open OMA.S_mo_104196

theorem maxc (S : Set Mat) (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    (hc : ∀ a ∈ Subalgebra.centralizer (ZMod 4) S,
      ∀ b ∈ Subalgebra.centralizer (ZMod 4) S, Commute a b) :
    MaxCommutative (Subalgebra.centralizer (ZMod 4) S) :=
  ⟨hc, fun B hAB hB => le_antisymm
    (fun b hb => (Subalgebra.mem_centralizer_iff (ZMod 4)).2 (fun g hg =>
      (hB g (hAB ((Subalgebra.mem_centralizer_iff (ZMod 4)).2
        (fun g' hg' => hS g' hg' g hg))) b hb).eq)) hAB⟩

def xA : Mat := !![0, 1; 1, 0]
def g1 : Mat := !![0, 2; 0, 0]
def g2 : Mat := !![0, 0; 2, 0]

theorem memA (m : Mat) :
    m ∈ Subalgebra.centralizer (ZMod 4) ({xA} : Set Mat) ↔
      m 0 0 = m 1 1 ∧ m 0 1 = m 1 0 := by
  rw [Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [← Matrix.ext_iff]
  simp [xA, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  tauto

theorem memB (m : Mat) :
    m ∈ Subalgebra.centralizer (ZMod 4) ({g1, g2} : Set Mat) ↔
      2 * m 0 1 = 0 ∧ 2 * m 1 0 = 0 ∧ 2 * m 0 0 = 2 * m 1 1 := by
  rw [Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  simp [g1, g2, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨⟨a, _⟩, _⟩, _, e, f⟩
    exact ⟨f, a, by linear_combination e⟩
  · rintro ⟨a, b, c⟩
    exact ⟨⟨⟨b, by linear_combination -c⟩, by linear_combination -b⟩,
      by linear_combination -a, by linear_combination c, a⟩

theorem commA : ∀ a ∈ Subalgebra.centralizer (ZMod 4) ({xA} : Set Mat),
    ∀ b ∈ Subalgebra.centralizer (ZMod 4) ({xA} : Set Mat), Commute a b := by
  intro m hm n hn
  obtain ⟨h1, h2⟩ := (memA m).1 hm
  obtain ⟨h3, h4⟩ := (memA n).1 hn
  rw [Commute, SemiconjBy, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h1, h2, h3, h4]
  exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩

theorem ev : ∀ b : ZMod 4, 2 * b = 0 → ∃ j : Fin 2, b = 2 * ((j : ℕ) : ZMod 4) := by
  decide

theorem ev2 : ∀ a d : ZMod 4, 2 * a = 2 * d →
    ∃ j : Fin 2, d = a + 2 * ((j : ℕ) : ZMod 4) := by
  decide

theorem h4 : (4 : ZMod 4) = 0 := by decide

theorem scal (a b c d a' b' c' d' : ZMod 4) (hb : 2 * b = 0) (hc : 2 * c = 0)
    (hd : 2 * a = 2 * d) (hb' : 2 * b' = 0) (hc' : 2 * c' = 0) (hd' : 2 * a' = 2 * d') :
    (a * a' + b * c' = a' * a + b' * c ∧ a * b' + b * d' = a' * b + b' * d) ∧
    c * a' + d * c' = c' * a + d' * c ∧ c * b' + d * d' = c' * b + d' * d := by
  obtain ⟨β, rfl⟩ := ev b hb
  obtain ⟨γ, rfl⟩ := ev c hc
  obtain ⟨δ, rfl⟩ := ev2 a d hd
  obtain ⟨β', rfl⟩ := ev b' hb'
  obtain ⟨γ', rfl⟩ := ev c' hc'
  obtain ⟨δ', rfl⟩ := ev2 a' d' hd'
  have := h4
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination ((β : ℕ) * (γ' : ℕ) - (β' : ℕ) * (γ : ℕ) : ZMod 4) * h4
  · linear_combination ((β : ℕ) * (δ' : ℕ) - (β' : ℕ) * (δ : ℕ) : ZMod 4) * h4
  · linear_combination ((δ : ℕ) * (γ' : ℕ) - (δ' : ℕ) * (γ : ℕ) : ZMod 4) * h4
  · linear_combination ((γ : ℕ) * (β' : ℕ) - (γ' : ℕ) * (β : ℕ) : ZMod 4) * h4

theorem commB : ∀ a ∈ Subalgebra.centralizer (ZMod 4) ({g1, g2} : Set Mat),
    ∀ b ∈ Subalgebra.centralizer (ZMod 4) ({g1, g2} : Set Mat), Commute a b := by
  intro m hm n hn
  obtain ⟨h1, h2, h3⟩ := (memB m).1 hm
  obtain ⟨h1', h2', h3'⟩ := (memB n).1 hn
  rw [Commute, SemiconjBy, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  exact scal _ _ _ _ _ _ _ _ h1 h2 h3 h1' h2' h3'

def fA (p : ZMod 4 × ZMod 4) : Mat := !![p.1, p.2; p.2, p.1]

def fB (p : ZMod 4 × Fin 2 × Fin 2 × Fin 2) : Mat :=
  !![p.1, 2 * ((p.2.2.1 : ℕ) : ZMod 4); 2 * ((p.2.2.2 : ℕ) : ZMod 4),
    p.1 + 2 * ((p.2.1 : ℕ) : ZMod 4)]

theorem injA : Function.Injective fA := by
  intro p q h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp [fA] at h0 h1
  exact Prod.ext h0 h1

theorem inj2 : ∀ j k : Fin 2, (2 : ZMod 4) * ((j : ℕ) : ZMod 4) = 2 * ((k : ℕ) : ZMod 4) →
    j = k := by
  decide

theorem injB : Function.Injective fB := by
  rintro ⟨a, i, j, k⟩ ⟨a', i', j', k'⟩ h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 0
  have h3 := congrFun (congrFun h 1) 1
  simp only [fB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1 h2 h3
  subst h0
  rw [inj2 _ _ h1, inj2 _ _ h2, inj2 _ _ (add_left_cancel h3)]

theorem rangeA :
    ((Subalgebra.centralizer (ZMod 4) ({xA} : Set Mat) : Subalgebra (ZMod 4) Mat) : Set Mat) =
      Set.range fA := by
  ext m
  rw [SetLike.mem_coe, memA]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(m 0 0, m 0 1), ?_⟩
    rw [← Matrix.ext_iff]
    simp [fA, Fin.forall_fin_two, h1, h2]
  · rintro ⟨p, rfl⟩
    simp [fA]

theorem tw : ∀ k : Fin 2, (2 : ZMod 4) * (2 * ((k : ℕ) : ZMod 4)) = 0 := by decide

theorem tw2 : ∀ (a : ZMod 4) (k : Fin 2),
    (2 : ZMod 4) * a = 2 * (a + 2 * ((k : ℕ) : ZMod 4)) := by decide

theorem rangeB :
    ((Subalgebra.centralizer (ZMod 4) ({g1, g2} : Set Mat) : Subalgebra (ZMod 4) Mat) :
      Set Mat) = Set.range fB := by
  ext m
  rw [SetLike.mem_coe, memB]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨j, hj⟩ := ev _ h1
    obtain ⟨k, hk⟩ := ev _ h2
    obtain ⟨i, hi⟩ := ev2 _ _ h3
    refine ⟨(m 0 0, i, j, k), ?_⟩
    rw [← Matrix.ext_iff]
    simp [fB, Fin.forall_fin_two, hi, hj, hk]
  · rintro ⟨p, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact tw _
    · exact tw _
    · exact tw2 _ _

theorem cardA : Nat.card (Subalgebra.centralizer (ZMod 4) ({xA} : Set Mat)) = 16 := by
  refine (Nat.card_congr (Equiv.setCongr rangeA)).trans ?_
  rw [Nat.card_range_of_injective injA, Nat.card_eq_fintype_card]
  rfl

theorem cardB : Nat.card (Subalgebra.centralizer (ZMod 4) ({g1, g2} : Set Mat)) = 32 := by
  refine (Nat.card_congr (Equiv.setCongr rangeB)).trans ?_
  rw [Nat.card_range_of_injective injB, Nat.card_eq_fintype_card]
  rfl

theorem hSA : ∀ a ∈ ({xA} : Set Mat), ∀ b ∈ ({xA} : Set Mat), a * b = b * a := by
  rintro a rfl b rfl
  rfl

theorem hSB : ∀ a ∈ ({g1, g2} : Set Mat), ∀ b ∈ ({g1, g2} : Set Mat), a * b = b * a := by
  rintro a (rfl | rfl) b (rfl | rfl) <;> first | rfl | decide

end OMA.P104196

theorem OMA.solution : type_of% @OMA.S_mo_104196.main :=
  ⟨_, _, OMA.P104196.maxc _ OMA.P104196.hSA OMA.P104196.commA,
    OMA.P104196.maxc _ OMA.P104196.hSB OMA.P104196.commB,
    OMA.P104196.cardA, OMA.P104196.cardB⟩
