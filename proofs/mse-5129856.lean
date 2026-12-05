import OMAStatements.S_mse_5129856
import Mathlib

open OMA.S_mse_5129856

theorem OMA.col_iff5129856 {h : ℕ} (v : Fin h → Bool) (x y : Bool) :
    collides ((v, x, y) : Config h) ↔ (x = y ∨ v = fun _ => false) := by
  unfold collides
  constructor
  · intro hc
    by_cases hxy : x = y
    · left
      exact hxy
    · right
      funext i
      have h1 : OMA.S_mse_5129856.bit (v i) * OMA.S_mse_5129856.bit x =
          OMA.S_mse_5129856.bit (v i) * OMA.S_mse_5129856.bit y := hc i
      by_contra hv
      have hv2 : v i = true := by simpa using hv
      rw [hv2] at h1
      apply hxy
      revert h1
      cases x <;> cases y <;> simp [OMA.S_mse_5129856.bit]
  · rintro (hxy | hv) i
    · show OMA.S_mse_5129856.bit (v i) * OMA.S_mse_5129856.bit x =
        OMA.S_mse_5129856.bit (v i) * OMA.S_mse_5129856.bit y
      rw [hxy]
    · show OMA.S_mse_5129856.bit (v i) * OMA.S_mse_5129856.bit x =
        OMA.S_mse_5129856.bit (v i) * OMA.S_mse_5129856.bit y
      rw [hv]
      simp [OMA.S_mse_5129856.bit]

theorem OMA.solution : type_of% @OMA.S_mse_5129856.main := by
  intro h
  unfold count
  have hset : (Finset.univ : Finset (Config h)).filter collides =
      ((Finset.univ : Finset (Fin h → Bool)) ×ˢ
        ({(false, false), (true, true)} : Finset (Bool × Bool))) ∪
      (({fun _ => false} : Finset (Fin h → Bool)) ×ˢ
        ({(false, true), (true, false)} : Finset (Bool × Bool))) := by
    ext ⟨v, x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OMA.col_iff5129856, Finset.mem_union,
      Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    cases x <;> cases y <;> simp
  have c1 : ({(false, false), (true, true)} : Finset (Bool × Bool)).card = 2 := by decide
  have c2 : ({(false, true), (true, false)} : Finset (Bool × Bool)).card = 2 := by decide
  rw [hset, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product, c1, c2,
    Finset.card_singleton, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    rintro ⟨v, x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h2
