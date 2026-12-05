import OMAStatements.S_arxiv_1807_01552
import Mathlib

open OMA.S_arxiv_1807_01552 Matrix
open scoped Matrix.Norms.Operator

namespace SpectralGap

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def roots : List ℂ := [1,-1,2,-2]

lemma mem_zeros (x : M) :
    x ∈ zeros roots M ↔ (x^2-1)*(x^2-4) = 0 := by
  change _ = 0 ↔ _
  simp only [roots, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> convert h using 1 <;> noncomm_ring

noncomputable def a : M := !![0,4; 1/4,0]
def b : M := !![0,4; 1,0]

lemma a_sq : a ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [a, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma b_sq : b ^ 2 = 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [b, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]

def unitSquare : Set (zeros roots M) := {x | x.val ^ 2 = 1}

lemma closedOpen : IsClopen unitSquare := by
  constructor
  · exact isClosed_eq (continuous_subtype_val.pow 2) continuous_const
  · have heq : unitSquare = {x : zeros roots M | IsUnit (x.val ^ 2 - 4)} := by
      ext x
      change x.val ^ 2 = 1 ↔ IsUnit (x.val ^ 2 - 4)
      constructor
      · intro h
        rw [h, Matrix.isUnit_iff_isUnit_det]
        norm_num [Matrix.det_fin_two, Matrix.ofNat_apply, Matrix.one_apply]
      · intro h
        apply sub_eq_zero.mp
        apply h.mul_right_cancel
        simpa using (mem_zeros _).mp x.property
    rw [heq]
    exact Units.isOpen.preimage ((continuous_subtype_val.pow 2).sub continuous_const)

lemma small : ‖a - b‖ < 1 := by
  rw [Matrix.linfty_opNorm_def]
  norm_num [Finset.univ_fin2, Fin.sum_univ_two, a,b, Matrix.sub_apply,
    NNReal.coe_max]

end SpectralGap

open SpectralGap

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1807_01552.main) := by
  intro h
  let x : zeros roots M := ⟨a,(mem_zeros a).mpr (by simp [a_sq])⟩
  let y : zeros roots M := ⟨b,(mem_zeros b).mpr (by simp [b_sq])⟩
  have hdiff : y ∉ connectedComponent x := by
    intro hy
    have hz := closedOpen.connectedComponent_subset (show x ∈ unitSquare from a_sq) hy
    change b ^ 2 = 1 at hz
    rw [b_sq] at hz
    have := congrArg (fun m : M => m 0 0) hz
    norm_num [Matrix.ofNat_apply,Matrix.one_apply] at this
  obtain ⟨u,hu,v,hv,huv,hgap⟩ := (h roots (by norm_num [roots]) (by decide)).1 M x y hdiff
  have hlt : ‖u-v‖ < 1 := hgap.trans_lt small
  simp [roots] at hu hv
  rcases hu with h|h|h|h <;> subst u <;> rcases hv with h|h|h|h <;> subst v <;>
    first | exact huv rfl | norm_num at hlt
