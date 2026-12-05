import FormalConjectures.ErdosProblems.«739»

-- Problem: Erdős Problem 739 — induced
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/739.lean:85 (declaration Erdos739.erdos_739.variants.induced)
-- Credit: @senamakel (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace OMA.GalvinShift

open Cardinal

universe u

def P (S : Type u) [LinearOrder S] : Type u := {p : S × S // p.1 < p.2}

def sg (S : Type u) [LinearOrder S] : SimpleGraph (P S) where
  Adj p q := p.1.2 = q.1.1 ∨ q.1.2 = p.1.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun p h => h.elim p.2.ne' p.2.ne'⟩

variable {S : Type u} [LinearOrder S] {C : Type u}

theorem mk_le (h : (sg S).Coloring C) : #S ≤ 2 ^ #C := by
  rw [← mk_set]
  let g : S → Set C := fun x => {c | ∃ q : P S, q.1.1 = x ∧ h q = c}
  have key : ∀ q : P S, h q ∈ g q.1.1 ∧ h q ∉ g q.1.2 := fun q =>
    ⟨⟨q, rfl, rfl⟩, fun ⟨q', hq', hc⟩ => h.valid (Or.inl hq'.symm) hc.symm⟩
  refine mk_le_of_injective (f := g) fun x y hxy => ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with l | l
  · obtain ⟨a, b⟩ := key ⟨(x, y), l⟩
    exact b (hxy ▸ a)
  · obtain ⟨a, b⟩ := key ⟨(y, x), l⟩
    exact b (hxy ▸ a)

def phi {K : Type u} (A : Set K) : Set (K × Bool) := {p | p.1 ∈ A ↔ p.2}

theorem phi_sub {K : Type u} {A B : Set K} (h : phi A ⊆ phi B) : A = B := by
  ext k
  have h1 := @h (k, true)
  have h2 := @h (k, false)
  simp [phi] at h1 h2
  tauto

theorem col_ind {s : Set (P S)} {K : Type u} (h : ((sg S).induce s).Coloring C) (e : Set C ≃ Set K) :
    Nonempty (((sg S).induce s).Coloring (K × Bool)) := by
  let g : S → Set C := fun x => {c | ∃ q : s, q.1.1.1 = x ∧ h q = c}
  have key : ∀ q : s, h q ∈ g q.1.1.1 ∧ h q ∉ g q.1.1.2 := fun q =>
    ⟨⟨q, rfl, rfl⟩, fun ⟨q', hq', hc⟩ => h.valid (Or.inl hq'.symm : (sg S).Adj q q') hc.symm⟩
  have hex : ∀ q : s, ∃ c, c ∈ phi (e (g q.1.1.1)) ∧ c ∉ phi (e (g q.1.1.2)) := fun q =>
    Set.not_subset.1 fun hs => (key q).2 (e.injective (phi_sub hs) ▸ (key q).1)
  choose col hcol using hex
  exact ⟨.mk col fun {q q'} hadj hc => by
    rcases hadj with h' | h'
    · exact (hcol q).2 (h' ▸ hc ▸ (hcol q').1)
    · exact (hcol q').2 (h' ▸ hc ▸ (hcol q).1)⟩

theorem ex_chrom {V : Type u} (G : SimpleGraph V) :
    ∃ C : Type u, #C = G.chromaticCardinal ∧ Nonempty (G.Coloring C) := by
  obtain ⟨C, hC, hc⟩ := csInf_mem (s := {κ : Cardinal.{u} | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)})
    ⟨#V, V, rfl, ⟨.mk id fun h => G.ne_of_adj h⟩⟩
  exact ⟨C, hC, hc⟩

theorem main_inf (H : ∀ (V : Type u) (G : SimpleGraph V) (n : Cardinal.{u}),
      ℵ₀ ≤ n → n < G.chromaticCardinal →
        ∃ s : Set V, (G.induce s).chromaticCardinal = n)
    (κ μ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ) (heq : (2 : Cardinal.{u}) ^ μ = 2 ^ κ) :
    False := by
  have hμ : ℵ₀ ≤ μ := hκ.trans hκμ.le
  let T : Type u := Set (Quotient.out (2 ^ μ : Cardinal.{u}))
  let _ : LinearOrder T := IsWellOrder.linearOrder WellOrderingRel
  have hT : 2 ^ μ < #T := by
    simp only [T, mk_set, mk_out]
    exact cantor _
  have hlt : μ < (sg T).chromaticCardinal := by
    by_contra hle
    obtain ⟨C, hC, ⟨h⟩⟩ := ex_chrom (sg T)
    exact absurd ((mk_le h).trans (power_le_power_left two_ne_zero (hC ▸ not_lt.1 hle))) (not_le.2 hT)
  obtain ⟨s, hs⟩ := H _ (sg T) μ hμ hlt
  obtain ⟨C, hC, ⟨h⟩⟩ := ex_chrom ((sg T).induce s)
  rw [hs] at hC
  obtain ⟨e⟩ := Cardinal.eq.1 (show #(Set C) = #(Set (Quotient.out κ)) by
    rw [mk_set, mk_set, mk_out, hC, heq])
  obtain ⟨h'⟩ := col_ind h e
  have hle : ((sg T).induce s).chromaticCardinal ≤ #(Quotient.out κ × Bool) := csInf_le' ⟨_, rfl, ⟨h'⟩⟩
  rw [hs] at hle
  have : #(Quotient.out κ × Bool) = κ * 2 := by simp [mk_prod]
  exact absurd (hle.trans_lt (this ▸ mul_lt_of_lt hμ hκμ ((natCast_lt_aleph0 (n := 2)).trans_le hμ))) (lt_irrefl _)

end OMA.GalvinShift

theorem OMA.solution : type_of% @Erdos739.erdos_739.variants.induced := by
  intro H κ μ hκμ
  by_contra hlt
  have hle : (2 : Cardinal) ^ μ ≤ 2 ^ κ := not_lt.1 hlt
  rcases lt_or_ge μ Cardinal.aleph0 with hμ | hμ
  · obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 hμ
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 (hκμ.trans hμ)
    have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (show n < m by exact_mod_cast hκμ)
    have h2 : 2 ^ m ≤ 2 ^ n := by exact_mod_cast hle
    omega
  rcases lt_or_ge κ Cardinal.aleph0 with hκ | hκ
  · exact absurd (hle.trans_lt ((Cardinal.power_lt_aleph0 (Cardinal.natCast_lt_aleph0 (n := 2)) hκ).trans (hμ.trans_lt (Cardinal.cantor μ)))) (lt_irrefl _)
  · exact OMA.GalvinShift.main_inf H κ μ hκ hκμ
      (le_antisymm hle (Cardinal.power_le_power_left two_ne_zero hκμ.le))
