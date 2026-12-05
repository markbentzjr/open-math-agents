import OMAStatements.S_mo_297578

/-!
In the complete graph on six vertices, the five outward currents at a vertex
all have residue 2 or all have residue 3 modulo 5. An edge reverses this residue
between its endpoints. A triangle rules out such a choice of residues.
-/

namespace OMA.P_mo_297578

open OMA.S_mo_297578

def ends : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5), (4, 5)]

def tail (e : Fin 15) : Fin 6 := (ends e).1

def head (e : Fin 15) : Fin 6 := (ends e).2

def Allowed (z : ℤ) : Prop := z = 2 ∨ z = -2 ∨ z = 3 ∨ z = -3

theorem allowed_neg {z : ℤ} (h : Allowed z) : Allowed (-z) := by
  unfold Allowed at *
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem residue_bounds {z : ℤ} (h : Allowed z) : 2 ≤ z % 5 ∧ z % 5 ≤ 3 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem equal_residues {a b c d e : ℤ}
    (ha : Allowed a) (hb : Allowed b) (hc : Allowed c) (hd : Allowed d) (he : Allowed e)
    (hs : a + b + c + d + e = 0) : a % 5 = b % 5 := by
  obtain ⟨ha₁, ha₂⟩ := residue_bounds ha
  obtain ⟨hb₁, hb₂⟩ := residue_bounds hb
  obtain ⟨hc₁, hc₂⟩ := residue_bounds hc
  obtain ⟨hd₁, hd₂⟩ := residue_bounds hd
  obtain ⟨he₁, he₂⟩ := residue_bounds he
  have hmod : (a % 5 + b % 5 + c % 5 + d % 5 + e % 5) % 5 = 0 := by omega
  omega

theorem connected : FourEdgeConnected tail head := by
  unfold FourEdgeConnected
  decide +kernel

theorem no_flow : ¬ HasFlow tail head := by
  rintro ⟨f, hf, hb⟩
  have total₀ : f 0 + f 1 + f 2 + f 3 + f 4 = 0 := by
    have h := hb 0
    simp [Fin.sum_univ_succ, tail, head, ends] at h
    omega
  have total₁ : -f 0 + f 5 + f 6 + f 7 + f 8 = 0 := by
    have h := hb 1
    simp [Fin.sum_univ_succ, tail, head, ends] at h
    omega
  have total₂ : -f 1 + -f 5 + f 9 + f 10 + f 11 = 0 := by
    have h := hb 2
    simp [Fin.sum_univ_succ, tail, head, ends] at h
    omega
  have h₀ := equal_residues (hf 0) (hf 1) (hf 2) (hf 3) (hf 4) total₀
  have h₁ := equal_residues (allowed_neg (hf 0)) (hf 5) (hf 6) (hf 7) (hf 8) total₁
  have h₂ := equal_residues (allowed_neg (hf 1)) (allowed_neg (hf 5))
    (hf 9) (hf 10) (hf 11) total₂
  have hbounds := residue_bounds (hf 0)
  omega

end OMA.P_mo_297578

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297578.main) := by
  intro h
  open OMA.P_mo_297578 in
    exact no_flow (h (Fin 6) (Fin 15) tail head (by decide) connected)
