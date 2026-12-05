import OMAStatements.S_mo_353388
import Mathlib

open OMA.S_mo_353388

namespace Proof_mo_353388

theorem main : (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
    (3*p^2 + q^2 = r^2 + 3 ↔ ∃ d e : ℕ,
      0 < d ∧ d < e ∧ d*e = 3*(p^2-1) ∧ d%2 = e%2 ∧
      q = (e-d)/2 ∧ r = (e+d)/2)) ∧
    Nat.Prime 5 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ 3*(5:ℕ)^2 + 17^2 = 19^2 + 3 := by
  constructor
  · intro p q r hp hq hr
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpow : 1 ≤ p^2 := by nlinarith
    have hsub := Nat.sub_add_cancel hpow
    constructor
    · intro h
      have hlt : q < r := by
        by_contra! hn
        have hs := Nat.pow_le_pow_left hn 2
        nlinarith
      refine ⟨r-q, r+q, by omega, by omega, ?_, by omega, by omega, by omega⟩
      have hd := Nat.sub_add_cancel hlt.le
      nlinarith [congrArg (fun t : ℕ => t * (r+q)) hd]
    · rintro ⟨d,e,hd,hde,hprod,hpar,hq',hr'⟩
      have he : e = q+r := by omega
      have hd' : d + q = r := by omega
      nlinarith [congrArg (fun t : ℕ => t * (q+r)) hd',
        congrArg (fun t : ℕ => d*t) he]
  · decide

end Proof_mo_353388

theorem OMA.solution : type_of% @OMA.S_mo_353388.main := Proof_mo_353388.main
