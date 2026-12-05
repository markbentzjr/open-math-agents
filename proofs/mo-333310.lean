import OMAStatements.S_mo_333310
import Mathlib

-- Problem mo-333310: the largest rank equals min(matching number, independence number).
-- Upstream: statements/mo-333310.lean (declaration OMA.S_mo_333310.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- A valid map of rank m yields m disjoint edges (its kernel classes) and m independent
-- vertices (its range). Conversely, given a matching a_i b_i and an independent set c_i
-- of the same size m, send a_i and b_i to c_i: this map is valid and has rank m.

open OMA.S_mo_333310

theorem OMA.solution : type_of% @OMA.S_mo_333310.main := by
  intro n G m
  constructor
  · rintro ⟨D, f, ⟨h1, h2, h3⟩, hcard⟩
    set S := D.image f with hS
    let c := S.orderEmbOfFin hcard
    have hcS : ∀ i, c i ∈ S := fun i => S.orderEmbOfFin_mem hcard i
    have hpre : ∀ i, ∃ x ∈ D, f x = c i := fun i => by
      have := hcS i
      rw [hS, Finset.mem_image] at this
      exact this
    choose a ha hfa using hpre
    have hpart : ∀ i, ∃ y ∈ D, y ≠ a i ∧ f y = f (a i) ∧ G.Adj (a i) y :=
      fun i => h2 (a i) (ha i)
    choose b hb hba hfb hadj using hpart
    have hcinj : Function.Injective c := c.injective
    refine ⟨⟨a, b, hadj, ?_⟩, ⟨c, hcinj, ?_⟩⟩
    · intro s t hst
      rcases s with i | i <;> rcases t with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at hst
      · have : c i = c j := by rw [← hfa i, ← hfa j, hst]
        rw [hcinj this]
      · exfalso
        have : c i = c j := by rw [← hfa i, ← hfa j, hst, hfb j]
        have hij := hcinj this
        subst hij
        exact hba i hst.symm
      · exfalso
        have : c i = c j := by rw [← hfa i, ← hfa j, ← hfb i, hst]
        have hij := hcinj this
        subst hij
        exact hba i hst
      · have : c i = c j := by rw [← hfa i, ← hfa j, ← hfb i, ← hfb j, hst]
        rw [hcinj this]
    · intro i j
      rw [← hfa i, ← hfa j]
      exact h1 _ (ha i) _ (ha j)
  · rintro ⟨⟨a, b, hadj, hinj⟩, ⟨c, hcinj, hind⟩⟩
    classical
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0
      refine ⟨∅, id, ⟨by simp, by simp, by simp⟩, by simp⟩
    haveI : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, hm⟩⟩
    let g : Fin m ⊕ Fin m → Fin n := Sum.elim a b
    let p : Fin m ⊕ Fin m → Fin m := Sum.elim id id
    let f : Fin n → Fin n := fun v => c (p (Function.invFun g v))
    have hfg : ∀ s, f (g s) = c (p s) := fun s => by
      show c (p (Function.invFun g (g s))) = c (p s)
      rw [Function.leftInverse_invFun (f := g) hinj s]
    let D : Finset (Fin n) := Finset.univ.image g
    have hmemD : ∀ x ∈ D, ∃ s, g s = x := fun x hx => by
      simpa [D] using hx
    refine ⟨D, f, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx y hy
      obtain ⟨s, rfl⟩ := hmemD x hx
      obtain ⟨t, rfl⟩ := hmemD y hy
      simp only [hfg]
      exact hind _ _
    · intro x hx
      obtain ⟨s, rfl⟩ := hmemD x hx
      rcases s with i | i
      · refine ⟨g (Sum.inr i), by simp [D], ?_, ?_, ?_⟩
        · intro h
          exact Sum.inr_ne_inl (hinj h)
        · simp only [hfg]; rfl
        · exact hadj i
      · refine ⟨g (Sum.inl i), by simp [D], ?_, ?_, ?_⟩
        · intro h
          exact Sum.inl_ne_inr (hinj h)
        · simp only [hfg]; rfl
        · exact (hadj i).symm
    · intro x hx y hy z hz hxy hyz
      obtain ⟨s, rfl⟩ := hmemD x hx
      obtain ⟨t, rfl⟩ := hmemD y hy
      obtain ⟨u, rfl⟩ := hmemD z hz
      simp only [hfg] at hxy hyz
      have e1 := hcinj hxy
      have e2 := hcinj hyz
      rcases s with i | i <;> rcases t with j | j <;> rcases u with k | k <;>
        simp_all [p, g]
    · have : D.image f = Finset.univ.image c := by
        ext v
        simp only [D, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, ⟨s, rfl⟩, rfl⟩
          exact ⟨p s, (hfg s).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨g (Sum.inl i), ⟨Sum.inl i, rfl⟩, hfg _⟩
      rw [this, Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin]

