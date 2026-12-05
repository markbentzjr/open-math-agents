import OMAStatements.S_oeis_a027171

/-! Pascal symmetry gives a(n)=2*centralBinom(n+1)+centralBinom(n)-4.
The claimed recurrence is a linear combination of three consecutive instances
of Mathlib's central-binomial recurrence. -/
namespace A027171Proof
open OMA.S_oeis_a027171
def B (n : ℕ) : ℤ := n.centralBinom

lemma a_eq (n : ℕ) : a n=2*B (n+1)+B n-4 := by
  have hh : ((2*n+2).choose (n+1):ℤ)=2*((2*n+1).choose n:ℤ) := by
    rw [show 2*n+2=(2*n+1)+1 by omega,Nat.choose_succ_succ,Nat.choose_symm_half,Nat.cast_add]
    ring
  unfold a T t B
  rw [Nat.choose_symm_half]
  norm_num [Nat.centralBinom,show 2*(n+1)=2*n+2 by omega]
  linear_combination -hh

lemma B_step (n : ℕ) : ((n:ℤ)+1)*B (n+1)=2*(2*(n:ℤ)+1)*B n := by
  have h := Nat.succ_mul_centralBinom_succ n
  dsimp [B]
  exact_mod_cast h

lemma main_proof : ∀ n : ℕ, 2≤n →
    2*((n:ℤ)+1)*a n+(-7*(n:ℤ)-5)*a (n-1)+2*(-2*(n:ℤ)+3)*a (n-2)+12*(-3*(n:ℤ)+1)=0 := by
  intro n hn
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  have hn' : n=m+2 := by omega
  rw [hn']
  rw [show m+2-1=m+1 by omega,show m+2-2=m by omega]
  rw [a_eq,a_eq,a_eq]
  have h0 := B_step m
  have h1 := B_step (m+1)
  have h2 := B_step (m+2)
  push_cast at h1 h2 ⊢
  linear_combination 4*h2+4*h1+h0
end A027171Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a027171.main := A027171Proof.main_proof
