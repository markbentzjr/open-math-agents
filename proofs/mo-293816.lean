import OMAStatements.S_mo_293816
import Mathlib

namespace OMA.P_mo_293816

open OMA.S_mo_293816 MvPolynomial

private theorem crossedLarge (C : ℕ) [Fact (Nat.Prime 2)] :
    ∃ k : ℕ, 0 < k ∧ C < (solutions 2 k crossed (fun _ => 1)).ncard := by
  classical
  refine ⟨C + 1, by omega, ?_⟩
  let k := C + 1
  let R := ZMod (2 ^ k)
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  let f (a : Rˣ) : Fin 2 → Rˣ := ![a, a⁻¹]
  have hmem (a : Rˣ) : f a ∈ solutions 2 k crossed (fun _ => 1) := by
    intro j
    fin_cases j <;> simp [crossed, f]
  have hinj : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun h 0
  have hle : Nat.card Rˣ ≤ (solutions 2 k crossed (fun _ => 1)).ncard := by
    rw [← Set.ncard_range_of_injective hinj]
    exact Set.ncard_le_ncard (by rintro _ ⟨a, rfl⟩; exact hmem a)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hle
  have htot : (2 ^ k).totient = 2 ^ C := by
    simpa [k] using Nat.totient_prime_pow_succ Nat.prime_two C
  rw [htot] at hle
  exact lt_of_lt_of_le C.lt_two_pow_self hle

theorem main :
    (∀ C : ℕ, letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      ∃ k : ℕ, 0 < k ∧ C < (solutions 2 k crossed (fun _ => 1)).ncard) ∧
    (∀ (n p k : ℕ) [Fact p.Prime] (G : Fin n → MvPolynomial (Fin n) ℤ)
      (u : Fin n → ℤ_[p]),
      (∀ i j, i ∈ (G j).vars → i < j) →
      (∀ (x : Fin n → (ZMod (p ^ k))ˣ) j,
        IsUnit (eval₂ (Int.castRingHom (ZMod (p ^ k))) (fun i => ↑(x i)) (G j))) →
      (solutions p k G u).ncard ≤ 1) := by
  refine ⟨fun C => crossedLarge C, ?_⟩
  intro n p k hp G u hvars hunit
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro x hx y hy
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have heval :
        eval₂ (Int.castRingHom (ZMod (p ^ k))) (fun i => ↑(x i)) (G j) =
        eval₂ (Int.castRingHom (ZMod (p ^ k))) (fun i => ↑(y i)) (G j) :=
      eval₂Hom_congr' rfl (fun i hi _ => congrArg Units.val (ih i (hvars i j hi))) rfl
    have hx' := hx j
    have hy' := hy j
    rw [← heval] at hy'
    exact Units.ext ((hunit x j).mul_left_cancel (hx'.trans hy'.symm))

end OMA.P_mo_293816

theorem OMA.solution : type_of% @OMA.S_mo_293816.main := OMA.P_mo_293816.main
