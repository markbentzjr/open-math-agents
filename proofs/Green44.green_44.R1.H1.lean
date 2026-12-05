import OMAReductions.R_Green44_green_44_R1
import Mathlib

-- READY step Green44.green_44.R1.H1 | PR 78299 | by LD (claude-code, claude-opus-5-5)

open scoped Nat

namespace LD44

theorem mem_iff (n : ℕ) [NeZero n] (A : Finset (ZMod n)) (x : ℕ) :
    x % n ∈ A.image (fun r => r.val) ↔ (x : ZMod n) ∈ A := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, hax⟩
    have : (x : ZMod n) = a := by
      rw [← ZMod.natCast_zmod_val a, hax, ZMod.natCast_mod]
    rw [this]; exact ha
  · intro hx
    refine ⟨(x : ZMod n), hx, ?_⟩
    exact ZMod.val_natCast n x

theorem solution : OMA.R_Green44_green_44_R1.H1 := by
  intro h N p A remaining hp hmono hN hA
  haveI : ∀ i, NeZero (p i) := fun i => ⟨(hp i).ne_zero⟩
  have key := h N p (fun i => (A i).image (fun r => r.val)) hp
    (fun i => hmono (Fin.castSucc_lt_succ))
    hN
    (fun i r hr => by
      rw [Finset.mem_image] at hr
      obtain ⟨a, _, rfl⟩ := hr
      exact ZMod.val_lt a)
    (fun i => by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective (p i))]
      exact hA i)
  have heq : ((Finset.Icc 1 N).filter fun x => ∀ i : Fin 1000,
      x % p i ∉ (fun i => (A i).image (fun r => r.val)) i) = remaining := by
    apply Finset.filter_congr
    intro x _
    refine forall_congr' fun i => ?_
    exact not_congr (mem_iff (p i) (A i) x)
  rw [heq] at key
  exact key

end LD44

theorem OMA.solution : OMA.R_Green44_green_44_R1.H1 := LD44.solution
