import OMAStatements.S_mo_264571
import Mathlib

-- Problem mo-264571: yes, bar w(G) is contained in w(H bar w(G)) for every normal subgroup H.
-- Upstream: statements/mo-264571.lean (declaration OMA.S_mo_264571.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- The series is descending (take K = w_a(G)), so for finite G it is constant from some N on,
-- and bar w(G) = w_N(G) = w_(N+1)(G). Since H bar w(G) contains w_N(G), it is one of the K in
-- the intersection defining w_(N+1)(G), whence bar w(G) = w_(N+1)(G) <= w(H bar w(G)).

open OMA.S_mo_264571

private theorem wielandt_le {G : Type*} [Group G] (K : Subgroup G) : wielandt K ≤ K := by
  intro x hx
  simp only [wielandt, Subgroup.mem_iInf] at hx
  exact (Subgroup.mem_inf.mp (hx K (SubnormalIn.refl K))).2

private theorem succ_le {G : Type*} [Group G] (a : ℕ) : lowerWielandt G (a + 1) ≤ lowerWielandt G a := by
  show (⨅ (K : Subgroup G) (_ : lowerWielandt G a ≤ K), wielandt K) ≤ _
  exact (iInf₂_le (lowerWielandt G a) le_rfl).trans (wielandt_le _)

private theorem stab {G : Type*} [Group G] [Finite G] : ∃ N, lowerWielandt G (N + 1) = lowerWielandt G N := by
  by_contra hne
  push_neg at hne
  have hlt : ∀ a, Nat.card (lowerWielandt G (a + 1)) < Nat.card (lowerWielandt G a) := by
    intro a
    by_contra h
    push_neg at h
    exact hne a (Subgroup.eq_of_le_of_card_ge (succ_le a) h)
  have key : ∀ a, Nat.card (lowerWielandt G a) + a ≤ Nat.card (lowerWielandt G 0) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => have := hlt a; omega
  have := key (Nat.card (lowerWielandt G 0) + 1)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_264571.main := by
  intro G _ _ H _
  obtain ⟨N, hN⟩ := stab (G := G)
  have hconst : ∀ k, lowerWielandt G (N + k) = lowerWielandt G N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show (⨅ (K : Subgroup G) (_ : lowerWielandt G (N + k) ≤ K), wielandt K) = _
      rw [ih]
      exact hN
  have hanti : Antitone (lowerWielandt G) := antitone_nat_of_succ_le succ_le
  have hlast : lastWielandt G = lowerWielandt G N := by
    apply le_antisymm (iInf_le _ N)
    apply le_iInf
    intro a
    rcases le_or_gt a N with h | h
    · exact hanti h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
      rw [hconst k]
  calc lastWielandt G ≤ lowerWielandt G (N + 1) := iInf_le _ _
    _ = ⨅ (K : Subgroup G) (_ : lowerWielandt G N ≤ K), wielandt K := rfl
    _ ≤ wielandt (H ⊔ lastWielandt G) := iInf₂_le _ (by rw [← hlast]; exact le_sup_right)

