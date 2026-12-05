import OMAStatements.S_oeis_a236401
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Alternating exponential sums in the Kurepa determinant

Put q(r) = ∑_{j=0}^{r+2} (−1)ʲ/j!. These are the coefficients in a column
operation that eliminates every interior entry of the last column.
-/

namespace Conjectures.Kurepa
open Finset Filter
noncomputable section

def summand (j : ℕ) : ℝ := (-1:ℝ)^j / j.factorial
def q (r : ℕ) : ℝ := ∑ j ∈ range (r+3), summand j

theorem q_zero : q 0=1/2 := by norm_num [q,summand,sum_range_succ,Nat.factorial]
theorem q_one : q 1=1/3 := by norm_num [q,summand,sum_range_succ,Nat.factorial]

theorem q_succ (r : ℕ) : q (r+1)=q r+summand (r+3) := by rw [q,q,←sum_range_succ]

private theorem adjacent (r : ℕ) : ((r:ℝ)+4)*summand (r+4) = -summand (r+3) := by
  unfold summand
  rw [show r+4=(r+3)+1 by omega,pow_succ,Nat.factorial_succ]
  push_cast
  have h : (r:ℝ)+3+1≠0 := by positivity
  field_simp;ring

theorem balance (r : ℕ) : ((r:ℝ)+2)*q r=1+∑ j∈range (r-1),q j := by
  induction r using Nat.twoStepInduction with
  | zero => rw [q_zero];norm_num
  | one => rw [q_one];norm_num
  | more r h ih =>
    have a := adjacent r
    have e : ((r:ℝ)+4)*(q (r+2)-q (r+1))=q r-q (r+1) := by
      rw [show r+2=(r+1)+1 by omega,q_succ (r+1),q_succ r]
      ring_nf at a ⊢
      exact a
    rw [show r+2-1=r+1 by omega,sum_range_succ]
    simp only [Nat.add_sub_cancel] at ih
    push_cast at ih ⊢
    linear_combination e+ih

theorem short_sum (k : ℕ) : 7+∑ j∈range k,q j = 6+((k:ℝ)+3)*q (k+1) := by
  have e := balance (k+1)
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at e
  linarith

theorem q_limit : Tendsto q atTop (nhds (Real.exp (-1))) := by
  have h : HasSum summand (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (-1:ℝ)).hasSum
  exact h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)

end
end Conjectures.Kurepa

/-! # Row reduction of Meštrović's Kurepa determinant

Indices start at zero. Subtracting the first row from the interior rows
leaves a lower triangular minor after deletion of the first row and last column.
-/

namespace Conjectures.Kurepa
open Finset Matrix
noncomputable section

export OMA.S_oeis_a236401 (entry original kurepa)

def realMatrix (k : ℕ) : Matrix (Fin (k+2)) (Fin (k+2)) ℝ :=
  (original (k+2)).map (Int.castRingHom ℝ)

def flag {k : ℕ} (i : Fin (k+2)) : ℝ := if 0 < i.val ∧ i.val < k+1 then 1 else 0

def reduced (k : ℕ) : Matrix (Fin (k+2)) (Fin (k+2)) ℝ :=
  fun i j => realMatrix k i j - flag i * realMatrix k 0 j

private def lower (k : ℕ) : Matrix (Fin (k+2)) (Fin (k+2)) ℝ :=
  fun i j => (if j=i then 1 else 0) - (if j=0 then flag i else 0)

private theorem lower_det (k : ℕ) : (lower k).det=1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply prod_eq_one
    intro i _
    by_cases h : i=0
    · subst i;simp [lower,flag]
    · simp [lower,h]
  · intro i j h
    have hij : j≠i := by intro e;subst j;exact lt_irrefl _ h
    have hj : j≠0 := by intro e;subst j;exact (not_lt_of_ge (Fin.zero_le i)) h
    simp [lower,hij,hj]

theorem reduced_det (k : ℕ) : (reduced k).det=(kurepa (k+6):ℝ) := by
  have he : reduced k = lower k * realMatrix k := by
    ext i j
    simp [reduced,Matrix.mul_apply,lower,sub_mul,Finset.sum_sub_distrib,ite_mul]
  rw [he,Matrix.det_mul,lower_det,one_mul]
  unfold realMatrix kurepa
  rw [show k+6-4=k+2 by omega]
  exact ((Int.castRingHom ℝ).map_det _).symm

theorem reduced_top (k : ℕ) (j : Fin (k+2)) :
    reduced k 0 j = if j.val=k+1 then 3 else 1 := by
  simp [reduced,flag,realMatrix,original,entry,show j.val+1=k+2 ↔ j.val=k+1 by omega]

theorem reduced_bottom (k : ℕ) (j : Fin (k+2)) :
    reduced k (Fin.last (k+1)) j = if j.val=k+1 then -4 else if j.val=k then 1 else 0 := by
  simp [reduced,flag,realMatrix,original,entry,show j.val+1=k+2 ↔ j.val=k+1 by omega,
    show j.val+2=k+2 ↔ j.val=k by omega]

theorem reduced_mid {k : ℕ} (i : Fin k) (j : Fin (k+2)) :
    reduced k i.succ.castSucc j = if j.val=k+1 then -1 else if j.val=i.val then
      (i.val:ℝ)+2 else if j.val+1 < i.val then -1 else 0 := by
  have hi := i.isLt
  simp [reduced,flag,realMatrix,original,entry,Fin.val_succ,show i.val+1 < k+1 by omega,
    show i.val+1+1≠k+2 by omega,show j.val+1=k+2 ↔ j.val=k+1 by omega,
    show j.val+2 < i.val+1 ↔ j.val+1 < i.val by omega]
  split_ifs  <;> push_cast  <;> first | omega | ring

end
end Conjectures.Kurepa

/-! # A column operation that isolates the top corner -/
namespace Conjectures.Kurepa
open Finset Matrix
noncomputable section

def weight {k : ℕ} (j : Fin (k+2)) : ℝ :=
  if j.val < k then q j.val else if j.val=k then 4 else 1

def column (k : ℕ) (i : Fin (k+2)) : ℝ := ∑ j, weight j * reduced k i j

def eliminated (k : ℕ) := (reduced k).updateCol (Fin.last (k+1)) (column k)

theorem eliminated_det (k : ℕ) : (eliminated k).det=(kurepa (k+6):ℝ) := by
  unfold eliminated column
  rw [show (fun i => ∑ j, weight j * reduced k i j) =
     (fun i => ∑ j, weight j • reduced k i j) by rfl, Matrix.det_updateCol_sum]
  simpa [weight] using reduced_det k

private theorem split_column (k : ℕ) (i : Fin (k+2)) :
    column k i = (∑ j : Fin k, q j.val * reduced k i j.castSucc.castSucc) +
      4 * reduced k i (Fin.last k).castSucc + reduced k i (Fin.last (k+1)) := by
  unfold column
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp [weight,Fin.is_lt]

theorem column_top (k : ℕ) : column k 0=6+((k:ℝ)+3)*q (k+1) := by
  rw [split_column,←short_sum]
  simp only [reduced_top,Fin.val_castSucc,Fin.val_last]
  simp only [show k≠k+1 by omega,if_false,if_true,mul_one]
  have h : (∑ j : Fin k, q j.val*(if j.val=k+1 then (3:ℝ) else 1)) =
      ∑ j∈range k,q j := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp [show j.val≠k+1 by have := j.isLt;omega]
  rw [h]
  ring

theorem column_bottom (k : ℕ) : column k (Fin.last (k+1))=0 := by
  rw [split_column]
  simp only [reduced_bottom,Fin.val_castSucc,Fin.val_last]
  have h (j : Fin k) : j.val≠k ∧ j.val≠k+1 := by have := j.isLt;omega
  simp [h,show k≠k+1 by omega]

private theorem truncated (k : ℕ) (i : Fin k) :
    (∑ j : Fin k, if j.val+1 < i.val then q j.val else 0) =
      ∑ j∈range (i.val-1),q j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j+1 < i.val then q j else 0)]
  rw [←sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  have := i.isLt
  omega

theorem column_mid {k : ℕ} (i : Fin k) : column k i.succ.castSucc=0 := by
  have hi := i.isLt
  rw [split_column]
  simp only [reduced_mid,Fin.val_castSucc,Fin.val_last]
  have hki : k≠i.val := by omega
  have hk1 : ¬ k+1 < i.val := by omega
  simp only [show k≠k+1 by omega,hki,hk1,if_false,if_true,mul_zero,add_zero]
  have he (j : Fin k) :
      q j.val*(if j.val=k+1 then -1 else if j.val=i.val then (i.val:ℝ)+2 else
          if j.val+1 < i.val then -1 else 0) =
       (if j=i then q i.val*((i.val:ℝ)+2) else 0) -
       (if j.val+1 < i.val then q j.val else 0) := by
    have hj := j.isLt
    by_cases a : j=i
    · subst j;simp [show i.val≠k+1 by omega]
    · have b : j.val≠i.val := fun e => a (Fin.ext e)
      simp [a,b,show j.val≠k+1 by omega]
      split_ifs <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,truncated]
  simp only [sum_ite_eq',mem_univ,if_true]
  linarith [balance i.val]

end
end Conjectures.Kurepa

/-! # Exact evaluation of the Kurepa determinant -/
namespace Conjectures.Kurepa
open Finset Matrix
noncomputable section

private def minorMatrix (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  (eliminated k).submatrix Fin.succ Fin.castSucc

private theorem minor_entry {k : ℕ} (i j : Fin (k+1)) :
    minorMatrix k i j = reduced k i.succ j.castSucc := by
  exact Matrix.updateCol_ne (Fin.castSucc_ne_last j)

private theorem minor_lower (k : ℕ) : (minorMatrix k).IsLowerTriangular := by
  intro i j h
  rw [minor_entry]
  have h' : i.val < j.val := h
  have hj := j.isLt
  refine Fin.lastCases ?_ (fun a => ?_) i h'
  · intro ha
    change k < j.val at ha
    omega
  · intro ha
    change a.val < j.val at ha
    change reduced k a.succ.castSucc j.castSucc=0
    rw [reduced_mid]
    simp [show j.val≠k+1 by omega, show j.val≠a.val by omega,
      show ¬ j.val+1 < a.val by omega]

private theorem prod_shift (k : ℕ) :
    (∏ j : Fin k, ((j.val:ℝ)+2))=((k+1).factorial:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc,Nat.factorial_succ (k+1)]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_mul,Nat.cast_succ]
    ring

private theorem minor_det (k : ℕ) : (minorMatrix k).det=((k+1).factorial:ℝ) := by
  rw [Matrix.det_of_isLowerTriangular _ (minor_lower k),Fin.prod_univ_castSucc]
  have ha (j : Fin k) : minorMatrix k j.castSucc j.castSucc=(j.val:ℝ)+2 := by
    rw [minor_entry]
    change reduced k j.succ.castSucc j.castSucc.castSucc=_
    rw [reduced_mid]
    simp [show j.val≠k+1 by have := j.isLt;omega]
  have hb : minorMatrix k (Fin.last k) (Fin.last k)=1 := by
    rw [minor_entry]
    change reduced k (Fin.last (k+1)) (Fin.last k).castSucc=1
    simp [reduced_bottom]
  simp only [ha,hb,mul_one,prod_shift]

private theorem nonzero_row {k : ℕ} (i : Fin (k+2)) (hi : i≠0) : column k i=0 := by
  refine Fin.cases ?_ (fun j => ?_) i hi
  · simp
  · intro _
    refine Fin.lastCases ?_ (fun a => ?_) j
    · exact column_bottom k
    · exact column_mid a

theorem exact_value (k : ℕ) : (kurepa (k+6):ℝ) =
    (-1:ℝ)^(k+1) * ((k+1).factorial:ℝ) * (6+((k:ℝ)+3)*q (k+1)) := by
  rw [←eliminated_det,Matrix.det_succ_column _ (Fin.last (k+1)),sum_eq_single (0:Fin (k+2))]
  · simp only [Fin.val_zero,Fin.val_last,zero_add,Fin.succAbove_last]
    have e : (eliminated k).submatrix (0:Fin (k+2)).succAbove Fin.castSucc=minorMatrix k := by rfl
    rw [e,minor_det]
    rw [eliminated,Matrix.updateCol_self,column_top]
    ring
  · intro i _ hi
    simp [eliminated,Matrix.updateCol_self,nonzero_row i hi]
  · simp

end
end Conjectures.Kurepa

/-! # Kotěšovec's asymptotic for the Kurepa determinant (OEIS A236401)

Meštrović's integer determinant has size n−4. Its signed asymptotic is
−(−1)ⁿ n! exp(−1)/n⁴, as conjectured by Václav Kotěšovec in 2017.
-/

namespace Conjectures.Kurepa
open Filter
noncomputable section

export OMA.S_oeis_a236401 (equivalent)

private def rat (a b k : ℕ) : ℝ := ((k:ℝ)+a)/((k:ℝ)+b)

private theorem small (a : ℝ) (b : ℕ) :
    Tendsto (fun k : ℕ => a/((k:ℝ)+b)) atTop (nhds 0) := by
  simpa only [Function.comp_def,Nat.cast_add] using
    (tendsto_const_div_atTop_nhds_zero_nat a).comp (tendsto_add_atTop_nat b)

private theorem rat_one (a b : ℕ) (hb : 0 < b) :
    Tendsto (rat a b) atTop (nhds 1) := by
  have h := tendsto_const_nhds (x:= (1:ℝ)) (f:=atTop (α:=ℕ)) |>.add (small ((a:ℝ)-b) b)
  simp only [add_zero] at h
  refine h.congr (fun k => ?_)
  dsimp [rat]
  have hp : (k:ℝ)+b≠0 := by positivity
  field_simp
  ring

private theorem normalize (k : ℕ) : (kurepa (k+6):ℝ)/equivalent (k+6) =
    rat 6 2 k * rat 6 3 k * rat 6 4 k * rat 6 5 k *
      (6/((k:ℝ)+6) + rat 3 6 k*q (k+1)) / Real.exp (-1) := by
  rw [exact_value]
  unfold equivalent rat
  have hf : ((k+6).factorial:ℝ) =
      ((k+1).factorial:ℝ)*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4)*((k:ℝ)+5)*((k:ℝ)+6) := by
    simp only [Nat.factorial_succ (k+5),Nat.factorial_succ (k+4),
      Nat.factorial_succ (k+3),Nat.factorial_succ (k+2),Nat.factorial_succ (k+1),
      Nat.cast_mul,Nat.cast_succ,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [hf,pow_add (-1:ℝ) k 6,pow_succ]
  push_cast
  have hn : (-1:ℝ)^k≠0 := pow_ne_zero _ (by norm_num)
  have hf' : ((k+1).factorial:ℝ)≠0 := by positivity
  have he := Real.exp_ne_zero (-1)
  field_simp
  <;> ring

theorem asymptotic : Tendsto (fun n => (kurepa n:ℝ)/equivalent n) atTop (nhds 1) := by
  apply (tendsto_add_atTop_iff_nat 6).mp
  simp_rw [normalize]
  have hq := q_limit.comp (tendsto_add_atTop_nat 1)
  have a := (rat_one 6 2 (by decide)).mul (rat_one 6 3 (by decide))
  have b := (a.mul (rat_one 6 4 (by decide))).mul (rat_one 6 5 (by decide))
  have c := (small 6 6).add ((rat_one 3 6 (by decide)).mul hq)
  simpa [Function.comp_def,Real.exp_ne_zero] using (b.mul c).div_const (Real.exp (-1))

end
end Conjectures.Kurepa

theorem OMA.solution : type_of% @OMA.S_oeis_a236401.main := Conjectures.Kurepa.asymptotic
