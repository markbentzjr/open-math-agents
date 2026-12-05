import OMAStatements.S_arxiv_2107_14284
import Mathlib

open OMA.S_arxiv_2107_14284

/-- The index map to `Nat.Primes`. -/
noncomputable def x1_idx (i : ℕ+) : Nat.Primes :=
  ⟨Nat.nth Nat.Prime ((i : ℕ) - 1), Nat.prime_nth_prime _⟩

lemma x1_idx_bij : Function.Bijective x1_idx := by
  constructor
  · intro a b h
    have h1 : Nat.nth Nat.Prime ((a : ℕ) - 1) = Nat.nth Nat.Prime ((b : ℕ) - 1) := by
      have := congrArg Subtype.val h
      simpa [x1_idx] using this
    have h2 := Nat.nth_injective Nat.infinite_setOfPred_prime h1
    have ha := a.pos
    have hb := b.pos
    exact PNat.eq (by omega)
  · intro p
    refine ⟨⟨Nat.count Nat.Prime (p : ℕ) + 1, by omega⟩, ?_⟩
    apply Subtype.ext
    simp only [x1_idx, PNat.mk_coe, Nat.add_sub_cancel]
    exact Nat.nth_count p.2

lemma x1_eq (l : Multiset ℕ+) : supernorm l = PrimeMultiset.prod (l.map x1_idx) := by
  unfold supernorm PrimeMultiset.prod
  show (l.map ithPrime).prod = (PrimeMultiset.toPNatMultiset (l.map x1_idx)).prod
  unfold PrimeMultiset.toPNatMultiset
  rw [Multiset.map_map]
  rfl

lemma x1_prod_bij : Function.Bijective PrimeMultiset.prod := by
  constructor
  · intro u v h
    rw [← PrimeMultiset.factorMultiset_prod u, ← PrimeMultiset.factorMultiset_prod v, h]
  · intro n
    exact ⟨n.factorMultiset, PNat.prod_factorMultiset n⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_14284.main := by
  have hfun : supernorm = PrimeMultiset.prod ∘ Multiset.map x1_idx := by
    funext l
    exact x1_eq l
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact x1_prod_bij.comp ⟨Multiset.map_injective x1_idx_bij.1,
      Multiset.map_surjective_of_surjective x1_idx_bij.2⟩
  · simp [supernorm]
  · intro a b
    simp [supernorm, Multiset.map_add, Multiset.prod_add]
