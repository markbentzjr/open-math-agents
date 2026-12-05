import OMAStatements.S_arxiv_2104_11006
import Mathlib

open OMA.S_arxiv_2104_11006

namespace OddStrength

abbrev W := Word 4 2

private def flip (w : W) (i : Fin 4) : W :=
  fun j => if j=i then w j + 1 else w j

private def cycle : Equiv.Perm W :=
  Equiv.swap ![0,0,0,0] ![1,1,0,0] *
  Equiv.swap ![1,1,0,0] ![1,0,1,0] *
  Equiv.swap ![1,0,1,0] ![1,0,0,1] *
  Equiv.swap ![1,0,0,1] ![0,1,1,0]

private theorem fixFeasible (x : W → ℚ) (hx : feasible 3 1 x) : x ∘ cycle = x := by
  have hp := show ∀ (i : Fin 4) (w : W),
      fiber (Finset.univ.erase i) w = {w,flip w i} by decide +kernel
  have hn := show ∀ (i : Fin 4) (w : W), w ≠ flip w i by decide +kernel
  have edge (w : W) (i : Fin 4) : x w + x (flip w i) = 1 := by
    have h := hx.2 (Finset.univ.erase i) (by simp) w
    simpa [hp,hn] using h
  have path := show ∀ w : W, ∃ a b c d : Fin 4,
      flip (flip (flip (flip w a) b) c) d = cycle w by decide +kernel
  funext w
  obtain ⟨a,b,c,d,hd⟩ := path w
  change x (cycle w) = x w
  rw [← hd]
  linarith [edge w a, edge (flip w a) b, edge (flip (flip w a) b) c,
    edge (flip (flip (flip w a) b) c) d]

private theorem memLP : cycle ∈ lpGroup 4 2 3 1 := by
  intro x
  constructor
  · intro h
    rwa [fixFeasible x h]
  · intro h
    have h' := fixFeasible (x ∘ cycle) h
    have he : x ∘ cycle = x := by
      funext w
      simpa [Function.comp_def] using congrFun h' (cycle.symm w)
    rwa [he] at h

end OddStrength

open OddStrength

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_11006.main) := by
  intro h
  obtain ⟨e⟩ := h.1 4 2 3 1 (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨1,rfl⟩)
  let g : lpGroup 4 2 3 1 := ⟨cycle, memLP⟩
  have hc : Nat.card (Wreath 4 2) = 384 := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
    simp [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm, Nat.factorial]
  have hg : (e g)^384 = 1 := hc ▸ pow_card_eq_one'
  have hg' : g^384 = 1 := e.injective (by simpa using hg)
  have ce : cycle^384 = 1 := by
    have := congrArg Subtype.val hg'
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using this
  have period : cycle^5 = 1 := by
    apply Equiv.ext
    intro w
    exact (show ∀ v : W, (cycle^5) v = v by decide +kernel) w
  have short : cycle^4 = 1 := by
    calc
      cycle^4 = (cycle^5)^76 * cycle^4 := by rw [period, one_pow, one_mul]
      _ = cycle^384 := by rw [← pow_mul, ← pow_add]
      _ = 1 := ce
  have ha := Equiv.congr_fun short (![0,0,0,0] : W)
  exact (show (cycle^4) (![0,0,0,0] : W) ≠ ![0,0,0,0] by decide +kernel) ha
