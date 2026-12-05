import OMAStatements.S_oeis_a328002
import Mathlib.Tactic

namespace Z328
open OMA.S_oeis_a328002

def P (k : ℕ) : ℚ := ∏ i ∈ Finset.range k, factor (i+1)
def T (k : ℕ) : ℚ := ∑ i ∈ Finset.range (k+1), P i

lemma PS (k : ℕ) : P (k+1) = P k * factor (k+1) :=
  Finset.prod_range_succ _ _
lemma TS (k : ℕ) : T (k+1) = T k + P (k+1) :=
  Finset.sum_range_succ _ _

lemma PP (k : ℕ) : 0 < P k := by
  apply Finset.prod_pos
  intro i hi
  unfold factor
  split <;> positivity

lemma PO (m : ℕ) : P (2*m+1) = P (2*m) * ((2*(m:ℚ)+1)/2) := by
  rw [PS, factor, if_neg (by omega)]
  push_cast
  ring

lemma PE (m : ℕ) :
    P (2*m+1+1) = P (2*m+1) * (1/((m:ℚ)+1)) := by
  rw [PS, factor, if_pos (by omega)]
  push_cast
  field_simp
  ring

lemma TE (m : ℕ) :
    T (2*m) = (2*(m:ℚ)+1)*(m+3)*P (2*m)/3 := by
  induction m with
  | zero => norm_num [T, P]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, TS, TS, ih,
      PE, PO]
    push_cast
    field_simp
    ring

lemma TO (m : ℕ) :
    T (2*m+1) = (2*(m:ℚ)+1)*(2*m+9)*P (2*m)/6 := by
  rw [TS, TE, PO]
  ring

lemma QE (m : ℕ) : q (2*m) - 2 = 3/((m:ℚ)+3) := by
  change (2:ℚ)^(2*m+1) * T (2*m+1) / (2^(2*m)*T (2*m)) - 2 = _
  rw [pow_succ, TO, TE]
  have hp := PP (2*m)
  field_simp
  ring

lemma QO (m : ℕ) : q (2*m+1) - 2 = 6/(((m:ℚ)+1)*(2*m+9)) := by
  change (2:ℚ)^(2*m+1+1) * T (2*m+1+1) / (2^(2*m+1)*T (2*m+1)) - 2 = _
  rw [pow_succ, show 2*m+1+1 = 2*(m+1) by omega, TE, TO,
    show 2*(m+1) = 2*m+1+1 by omega, PE, PO]
  push_cast
  have hp := PP (2*m)
  field_simp
  ring

lemma EN (r : ℚ) : (r-2).num = r.num-2*(r.den:ℤ) := by
  have hd : (r-2).den = r.den := Rat.sub_intCast_den r (2:ℤ)
  have h := Rat.num_div_den (r-2)
  rw [hd] at h
  have h' := Rat.num_div_den r
  have hpos : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  field_simp at h h'
  exact_mod_cast (show ((r-2).num:ℚ) = (r.num:ℚ)-2*(r.den:ℚ) by linarith)

lemma FN (a b : ℕ) (hb : 0 < b) :
    ((a:ℚ)/b).num = (a:ℤ)/(Nat.gcd b a : ℕ) := by
  have hpos : 0 < (b:ℤ) := by exact_mod_cast hb
  rw [show (a:ℚ)/(b:ℚ) = Rat.divInt (a:ℤ) (b:ℤ) by simp [Rat.divInt_eq_div],
    Rat.num_divInt, Int.sign_eq_one_of_pos hpos, one_mul]
  rfl

end Z328

open OMA.S_oeis_a328002 Z328

theorem OMA.solution : type_of% @OMA.S_oeis_a328002.main := by
  intro n
  obtain ⟨m, hm | hm⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2, by omega⟩
  · subst n
    unfold d
    rw [← EN, QE]
    rw [show (3:ℚ)/((m:ℚ)+3) = ((3:ℕ):ℚ)/((m+3:ℕ):ℚ) by push_cast; rfl,
      FN _ _ (by omega), Nat.gcd_comm, Nat.gcd_rec]
    have h := Nat.mod_lt m (by decide : 0 < 6)
    interval_cases v : m % 6 <;>
      rw [show (2*m)%12 = 2*(m%6) by omega, v,
        show (m+3)%3 = (m%6)%3 by omega, v] <;> decide
  · subst n
    unfold d
    rw [← EN, QO]
    rw [show (6:ℚ)/(((m:ℚ)+1)*(2*m+9)) =
      ((6:ℕ):ℚ)/(((m+1)*(2*m+9):ℕ):ℚ) by push_cast; rfl,
      FN _ _ (by positivity), Nat.gcd_comm, Nat.gcd_rec]
    have h := Nat.mod_lt m (by decide : 0 < 6)
    interval_cases v : m % 6 <;>
      rw [show (2*m+1)%12 = 2*(m%6)+1 by omega, v,
        Nat.mul_mod, show (m+1)%6 = ((m%6)+1)%6 by omega,
        show (2*m+9)%6 = (2*(m%6)+9)%6 by omega, v] <;> decide
