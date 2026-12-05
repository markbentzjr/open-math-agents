import FormalConjectures.ErdosProblems.«934»

-- Problem: Erdős Problem 934 — h one
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open SimpleGraph

namespace OMA

theorem upper (d : ℕ) (hd : d ≠ 2) (n : ℕ) (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hE : d + 1 ≤ G.edgeSet.ncard) :
    Erdos934.HasFarEdges G 1 := by
  by_contra hfar
  have H : ∀ u v w x, G.Adj u v → G.Adj w x → (u = w ∨ u = x ∨ v = w ∨ v = x) := by
    intro u v w x huv hwx
    by_contra hne
    push Not at hne
    refine hfar ⟨u, v, w, x, huv, hwx, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl | rfl) b (rfl | rfl) <;> simp [ENat.one_le_iff_ne_zero, *]
  have hs : ∀ u, ∃ a b, G.Adj a b ∧ a ≠ u ∧ b ≠ u := fun u => by
    by_contra hno
    push Not at hno
    have := (Set.ncard_le_ncard (s := G.edgeSet) (t := (fun x => s(u, x)) '' G.neighborSet u) (fun e => Sym2.ind (fun a b (hab : G.Adj a b) => by
        by_cases ha : a = u
        · subst ha; exact ⟨b, hab, rfl⟩
        · have := hno a b hab ha; subst this; exact ⟨a, hab.symm, Sym2.eq_swap⟩) e) (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    have := hdeg u
    omega
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (s := G.edgeSet) (by omega)
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  obtain ⟨w, hvw, hwu⟩ : ∃ w, G.Adj v w ∧ w ≠ u := by
    obtain ⟨a, b, hab, hau, hbu⟩ := hs u
    rcases H u v a b huv hab with h | h | h | h
    · exact absurd h.symm hau
    · exact absurd h.symm hbu
    · exact ⟨b, h ▸ hab, hbu⟩
    · exact ⟨a, h ▸ hab.symm, hau⟩
  obtain ⟨x, hux, hxv⟩ : ∃ x, G.Adj u x ∧ x ≠ v := by
    obtain ⟨a, b, hab, hav, hbv⟩ := hs v
    rcases H u v a b huv hab with h | h | h | h
    · exact ⟨b, h ▸ hab, hbv⟩
    · exact ⟨a, h ▸ hab.symm, hav⟩
    · exact absurd h.symm hav
    · exact absurd h.symm hbv
  obtain rfl : x = w := by
    rcases H u x v w hux hvw with h | h | h | h
    · exact absurd h huv.ne
    · exact absurd h.symm hwu
    · exact absurd h hxv
    · exact h
  have h3 := (Set.ncard_le_ncard (s := G.edgeSet) (t := ↑({s(u, v), s(v, x), s(u, x)} : Finset (Sym2 (Fin n)))) (fun e => Sym2.ind (fun a b (hab : G.Adj a b) => by
    have := G.ne_of_adj hab
    have := huv.ne
    have h1 := H u v a b huv hab
    have h2 := H v x a b hvw hab
    have h3 := H u x a b hux hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    simp only [Fin.ext_iff, ne_eq] at *
    omega) e) (Set.toFinite _)).trans (Set.ncard_coe_finset _ ▸ Finset.card_le_three)
  have := (Set.one_lt_ncard_iff (Set.toFinite (G.neighborSet u))).2 ⟨v, x, huv, hux, hvw.ne⟩
  have := hdeg u
  omega

theorem lower (d m : ℕ)
    (hm : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → Erdos934.HasFarEdges G 1) :
    d + 1 ≤ m := by
  by_contra hlt
  let G : SimpleGraph (Fin (d + 1)) := .fromRel fun a _ => a = 0
  obtain ⟨u, v, w, x, huv, hwx, hfar⟩ := hm _ G (fun v => by
    calc _ ≤ ({v}ᶜ : Set (Fin (d + 1))).ncard := Set.ncard_le_ncard (fun y hy h => hy.1 h.symm) (Set.toFinite _)
      _ = d := by have := Set.ncard_add_ncard_compl ({v} : Set (Fin (d + 1))); simp at this; omega) (by
    calc m ≤ d := by omega
      _ = (Set.range fun i : Fin d => s((0 : Fin (d + 1)), i.succ)).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ fun i j h => by simpa using h]
        simp
      _ ≤ _ := Set.ncard_le_ncard (by
        rintro _ ⟨i, rfl⟩
        exact ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩) (Set.toFinite _))
  have h0 : ∀ a b, G.Adj a b → (0 : Fin (d + 1)) ∈ ({a, b} : Set _) := fun a b h => by
    rcases h.2 with h | h <;> simp [h.symm]
  simpa using hfar 0 (h0 u v huv) 0 (h0 w x hwx)

end OMA

theorem OMA.solution : type_of% @Erdos934.erdos_934.variants.h_one := by
  intro d hd
  unfold Erdos934.h
  refine le_antisymm (Nat.sInf_le (OMA.upper d hd)) (le_csInf ⟨d + 1, OMA.upper d hd⟩ ?_)
  intro m hm
  exact OMA.lower d m hm
