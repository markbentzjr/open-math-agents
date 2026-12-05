import OMAStatements.S_arxiv_2006_13480
import Mathlib

/-!
Disproof of Conjecture 5 (class ε013), with a graph of order 9.

`G` is two copies of the complete graph `K5` glued at one vertex: vertices `0, 1, 2, 3, 4` form
one `K5` and `4, 5, 6, 7, 8` the other, sharing the vertex `4`. It is connected (every vertex is
adjacent to `4`), every degree is even (`4`, and `8` at the shared vertex), and it has cycles of
lengths `3`, `4` and `5` (inside one `K5`), i.e. of the types `3`, `0` and `1` (mod 4). A cycle
cannot pass through the cut vertex `4` twice, so every cycle lies inside one `K5` and has length
at most `5`; formally we only need that there is no cycle of length `6` (lengths `7, 8, 9` are
`≡ 3, 0, 1 (mod 4)` and longer cycles do not fit in `9` vertices), which the kernel checks over
all closed walks of length `6`. No vertex has degree `2`.
-/

open OMA.S_arxiv_2006_13480

namespace OMA.Arxiv200613480Disproof

/-- Two copies of `K5` sharing the vertex `4`. -/
def G : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 4 ∧ v.val ≤ 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val))
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecAdj : DecidableRel G.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val ≤ 4 ∧ v.val ≤ 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val))))

theorem adj_hub : ∀ v : Fin 9, v ≠ 4 → G.Adj v 4 := by decide

theorem conn : G.Connected := by
  have hub : ∀ v : Fin 9, G.Reachable v 4 := by
    intro v
    by_cases hv : v = 4
    · subst hv
      exact SimpleGraph.Reachable.refl _
    · exact (adj_hub v hv).reachable
  first
    | exact ⟨fun u v => (hub u).trans (hub v).symm⟩
    | exact SimpleGraph.Connected.mk (fun u v => (hub u).trans (hub v).symm)

theorem deg_even : ∀ v : Fin 9, Even (G.degree v) := by decide

theorem no_deg2 : ∀ v : Fin 9, G.degree v ≠ 2 := by decide

/-- Every closed walk of length 6 repeats a vertex. -/
theorem walk6 : ∀ a b : Fin 9, G.Adj a b → ∀ c : Fin 9, G.Adj b c → ∀ d : Fin 9, G.Adj c d →
    ∀ e : Fin 9, G.Adj d e → ∀ g : Fin 9, G.Adj e g → G.Adj g a →
    (a = c ∨ a = d ∨ a = e ∨ b = d ∨ b = e ∨ b = g ∨ c = e ∨ c = g ∨ d = g) := by
  decide +kernel

theorem no_six : ¬ HasCycle G 6 := by
  rintro ⟨-, f, hf, hadj⟩
  have r0 : finRotate 6 0 = 1 := by decide
  have r1 : finRotate 6 1 = 2 := by decide
  have r2 : finRotate 6 2 = 3 := by decide
  have r3 : finRotate 6 3 = 4 := by decide
  have r4 : finRotate 6 4 = 5 := by decide
  have r5 : finRotate 6 5 = 0 := by decide
  have h0 := hadj 0
  have h1 := hadj 1
  have h2 := hadj 2
  have h3 := hadj 3
  have h4 := hadj 4
  have h5 := hadj 5
  rw [r0] at h0
  rw [r1] at h1
  rw [r2] at h2
  rw [r3] at h3
  rw [r4] at h4
  rw [r5] at h5
  rcases walk6 _ _ h0 _ h1 _ h2 _ h3 _ h4 h5 with h | h | h | h | h | h | h | h | h <;>
    exact absurd (hf h) (by decide)

theorem cyc_mod : ∀ k, HasCycle G k → k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 3 := by
  intro k hk
  have h6 : k ≠ 6 := by
    rintro rfl
    exact no_six hk
  obtain ⟨hk3, f, hf, -⟩ := hk
  have hle : k ≤ 9 := by simpa using Fintype.card_le_of_injective f hf
  omega

theorem cyc3 : HasCycle G 3 := ⟨le_refl _, ![0, 1, 2], by decide, by decide⟩

theorem cyc4 : HasCycle G 4 := ⟨by norm_num, ![0, 1, 2, 3], by decide, by decide⟩

theorem cyc5 : HasCycle G 5 := ⟨by norm_num, ![0, 1, 2, 3, 4], by decide, by decide⟩

theorem inE : InE013 G :=
  ⟨conn, deg_even, cyc_mod, ⟨4, cyc4, rfl⟩, ⟨5, cyc5, rfl⟩, ⟨3, cyc3, rfl⟩⟩

end OMA.Arxiv200613480Disproof

open OMA.Arxiv200613480Disproof in
/-- Two copies of `K5` glued at a vertex: an ε013 graph of order 9 with no vertex of degree 2. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2006_13480.main) := by
  intro h
  obtain ⟨v, hv⟩ := h 9 G (by norm_num) inE
  exact no_deg2 v hv
