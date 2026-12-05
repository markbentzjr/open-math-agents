import FormalConjectures.Wikipedia.RamseyNumbers

/-! Kalbfleisch's 101-vertex Paley graph. Adjacency is stored as a bit mask
of the nonzero quadratic residues. An exhaustive search only extends a clique
by larger vertices adjacent to all those already chosen. Credit: @Deldor14. -/
open SimpleGraph Finset
namespace OMA.Paley
def l (x y : Fin 101) : Bool := Nat.testBit 1550432784880709368503235994226 ↑(y - x)

def P : SimpleGraph (Fin 101) where
  Adj x y := l x y = true
  symm := ⟨fun x y hx => by
    have h : ∀ x y : Fin 101, l x y = l y x := by decide +kernel
    rwa [← h]⟩
  loopless := ⟨by
    have h : ∀ y : Fin 101, l y y = false := by decide +kernel
    simp [h]⟩

def S {V : Type*} [LinearOrder V] (f : V → V → Bool) : ℕ → List V → Bool
  | 0, _ => true
  | n+1, L => L.any fun u => S f n (L.filter fun v => decide (u < v) && f u v)

lemma c {V : Type*} [LinearOrder V] (G : SimpleGraph V) (f : V → V → Bool)
    (h : ∀ ⦃u v⦄, G.Adj u v → f u v = true) {n : ℕ} {s : Finset V} {L : List V}
    (hs : G.IsNClique n s) (hL : ∀ x ∈ s, x ∈ L) : S f n L = true := by
  induction n generalizing s L with
  | zero => rfl
  | succ n ih =>
    have hne : s.Nonempty := card_pos.mp (hs.card_eq ▸ Nat.succ_pos _)
    have hu := s.min'_mem hne
    refine List.any_eq_true.2 ⟨_, hL _ hu, ih (s := s.erase (s.min' hne))
      (by simpa using hs.erase_of_mem hu) fun x hx => ?_⟩
    obtain ⟨hn, hx⟩ := mem_erase.mp hx
    exact List.mem_filter.2 ⟨hL x hx, by
      simp [lt_of_le_of_ne (s.min'_le x hx) hn.symm, h (hs.isClique hu hx hn.symm)]⟩

lemma N (G : SimpleGraph (Fin 101)) (f : Fin 101 → Fin 101 → Bool)
    (h : ∀ u v, G.Adj u v ↔ f u v = true) (hs : ∀ a u v, f (u - a) (v - a) = f u v)
    (t : S f 5 ((List.finRange 101).filter (f 0)) = false) : G.CliqueFree 6 := by
  intro s hs'
  obtain ⟨v, hv⟩ := card_pos.mp (hs'.card_eq ▸ (by decide : 0 < 6))
  have ht : G.IsNClique 6 (s.map (Equiv.subRight v).toEmbedding) := by
    refine ⟨?_, (card_map _).trans hs'.card_eq⟩
    simp only [coe_map, Set.Pairwise]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    exact (h _ _).2 ((hs v i j).trans ((h i j).1 (hs'.isClique hi hj fun e => hij (by simp [e]))))
  have hz : (0 : Fin 101) ∈ s.map (Equiv.subRight v).toEmbedding := mem_map.2 ⟨v, hv, sub_self v⟩
  have := c G f (fun u v => (h u v).1) (n := 5) (L := (List.finRange 101).filter (f 0))
    (ht.erase_of_mem hz) fun x hx => by
      obtain ⟨h0, hx⟩ := mem_erase.mp hx
      exact List.mem_filter.2 ⟨by simp, (h _ _).1 (ht.isClique hz hx h0.symm)⟩
  simp [t] at this

lemma R : ∀ a u v : Fin 101, l (u - a) (v - a) = l u v := fun a u v => by simp [l]

lemma T : S l 5 ((List.finRange 101).filter (l 0)) = false := by decide +kernel
lemma U : S (fun u v => decide (u ≠ v) && !l u v) 5
    ((List.finRange 101).filter ((fun u v => decide (u ≠ v) && !l u v) 0)) = false := by decide +kernel
end OMA.Paley
open OMA.Paley in
theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_six_six_lower_bound := by
  exact ⟨P, N P l (fun _ _ => Iff.rfl) R T, N Pᶜ _ (fun u v => by simp [P]) (fun a u v => by simp [R]) U⟩
