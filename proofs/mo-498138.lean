import OMAStatements.S_mo_498138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_498138.main := by
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h (x+1)
    refine ⟨x+1+y, by omega, ?_⟩
    by_contra hp
    have h2 : 2 ≤ (x+1+y)*(x+1+y)+1 := by
      have : 0 < (x+1+y)*(x+1+y) := Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨a, ⟨b, hab⟩, ha2, halt⟩ := Nat.exists_dvd_of_not_prime2 h2 hp
    have hb2 : 2 ≤ b := by
      by_contra hb
      interval_cases b <;> omega
    apply hy (a-2) (b-2)
    rw [Nat.sub_add_cancel ha2, Nat.sub_add_cancel hb2]
    exact hab
  · intro h x
    obtain ⟨n, hn, hp⟩ := h x
    refine ⟨n - x, fun u v e => ?_⟩
    rw [Nat.add_sub_of_le hn] at e
    rw [e] at hp
    exact Nat.not_prime_mul (by omega) (by omega) hp
