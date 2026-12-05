import OMAStatements.S_mo_346207
import Mathlib

open Finset

private theorem sum_pow_fs {R : Type} [CommSemiring R] (k m : ℕ) (f : ℕ → R) :
    (∑ i ∈ range k, f i) ^ m =
      ∑ l ∈ finsuppAntidiag (range k) m,
        (Nat.multinomial (range k) l : R) * ∏ i ∈ range k, f i ^ l i := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  simp only [Finset.finsuppAntidiag, Finset.sum_map]
  change (∑ l ∈ piAntidiag (range k) m, (Nat.multinomial (range k) l : R) * ∏ i ∈ range k, f i ^ l i) =
    ∑ l ∈ (piAntidiag (range k) m).attach, (Nat.multinomial (range k) l.1 : R) * ∏ i ∈ range k, f i ^ l.1 i
  symm
  exact Finset.sum_attach (piAntidiag (range k) m) (fun l : ℕ → ℕ =>
    (Nat.multinomial (range k) l : R) * ∏ i ∈ range k, f i ^ l i)
private theorem factor {R : Type} [Field R] [CharZero R] (s : Finset ℕ)
    (a b : ℕ → ℕ) (n m : ℕ) (ha : ∑ i ∈ s, a i = n) (hb : ∑ i ∈ s, b i = m)
    (v : ℕ → R) :
    ((Nat.multinomial s a : R) * (Nat.multinomial s b : R) * ∏ i ∈ s, v i) /
      ((n.factorial : R) * m.factorial) =
    (∏ i ∈ s, v i / ((a i).factorial * (b i).factorial : R)) := by
  classical
  have hfa : (∏ i ∈ s, ((a i).factorial : R)) * (Nat.multinomial s a : R) = n.factorial := by
    exact_mod_cast (ha ▸ Nat.multinomial_spec s a)
  have hfb : (∏ i ∈ s, ((b i).factorial : R)) * (Nat.multinomial s b : R) = m.factorial := by
    exact_mod_cast (hb ▸ Nat.multinomial_spec s b)
  have hn : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpa : (∏ i ∈ s, ((a i).factorial : R)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (by intro i hi; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hpb : (∏ i ∈ s, ((b i).factorial : R)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (by intro i hi; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  field_simp
  rw [← hfa, ← hfb]
  ring
theorem OMA.solution : type_of% @OMA.S_mo_346207.main := by
  intro R _ _ k x
  classical
  ext n m
  simp only [OMA.S_mo_346207.doubleEGF, PowerSeries.coeff_mk, PowerSeries.coeff_pow,
    OMA.S_mo_346207.U]
  simp only [map_sum, PowerSeries.coeff_prod, PowerSeries.coeff_mk]
  simp_rw [sum_pow_fs, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b hb
  simpa only [← pow_mul, mul_assoc] using
    (factor (range k) a b n m (Finset.mem_finsuppAntidiag.mp ha).1
      (Finset.mem_finsuppAntidiag.mp hb).1 (fun i => x ^ (a i * b i)))