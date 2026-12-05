import OMAStatements.S_mo_441966
import Mathlib

namespace OMA.P441966

open scoped Pointwise
open Subgroup MonoidHom

theorem key (G : Type) [Group G] [Finite G] (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (P : Sylow p G) (Q : Sylow q G) (R : Sylow 2 G)
    (hR : Nat.card R = 2) (hPQR : (P : Set G) * (Q : Set G) * (R : Set G) = Set.univ)
    (hCP : (P : Subgroup G) ⊓ Subgroup.centralizer (R : Set G) = P) :
    (Subgroup.normalClosure (R : Set G) : Set G) ⊆ (Q : Set G) * (R : Set G) := by
  classical
  -- the generator t of R
  obtain ⟨t, ht, ht1⟩ : ∃ t ∈ (R : Subgroup G), t ≠ 1 := by
    obtain ⟨y, hy, -⟩ := (Nat.card_eq_two_iff' (1 : R)).mp hR
    exact ⟨y, y.2, fun h => hy (Subtype.ext h)⟩
  have hRt : ∀ s ∈ (R : Subgroup G), s = 1 ∨ s = t := by
    intro s hs
    by_cases h1 : s = 1
    · exact Or.inl h1
    right
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : R)).mp hR
    have e1 := hy ⟨s, hs⟩ (fun h => h1 (congrArg Subtype.val h))
    have e2 := hy ⟨t, ht⟩ (fun h => ht1 (congrArg Subtype.val h))
    exact congrArg Subtype.val (e1.trans e2.symm)
  have ht2 : t * t = 1 := by
    have h := pow_card_eq_one' (G := R) (x := ⟨t, ht⟩)
    rw [hR, pow_two] at h
    exact congrArg Subtype.val h
  have hPc : ∀ x ∈ (P : Subgroup G), t * x = x * t := by
    intro x hx
    have hx' : x ∈ (P : Subgroup G) ⊓ Subgroup.centralizer (R : Set G) := by rw [hCP]; exact hx
    exact (Subgroup.mem_centralizer_iff.mp hx'.2) t ht
  -- Burnside transfer
  have hN : normalizer (R : Subgroup G) ≤ centralizer ((R : Subgroup G) : Set G) := by
    intro g hg
    rw [Subgroup.mem_centralizer_iff]
    intro s hs
    have hgt : g * t * g⁻¹ = t := by
      rcases hRt _ ((mem_normalizer_iff.mp hg t).mp ht) with h | h
      · exact absurd (by simpa using h) ht1
      · exact h
    rcases hRt s hs with rfl | rfl
    · simp
    · calc s * g = g * s * g⁻¹ * g := by rw [hgt]
        _ = g * s := by group
  set φ := transferSylow R hN with hφ
  set K := φ.ker with hK
  have htK : t ∉ K := by
    intro h
    have hd := ker_transferSylow_disjoint R hN (R : Subgroup G) R.isPGroup'
    exact ht1 ((Subgroup.disjoint_def.mp hd) h ht)
  have hodd : ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → ∀ H : Sylow r G, (H : Subgroup G) ≤ K := by
    intro r _ hr H h hh
    rw [hK, MonoidHom.mem_ker]
    obtain ⟨n, hn⟩ := H.isPGroup'.exists_card_eq
    have hc : Nat.Coprime (Nat.card H) 2 := by
      rw [hn]
      exact Nat.Coprime.pow_left n ((Nat.coprime_primes (Fact.out) Nat.prime_two).mpr hr)
    have h1 : φ h ^ Nat.card H = 1 := by
      rw [← map_pow]
      have : h ^ Nat.card H = 1 := by
        have := pow_card_eq_one' (G := H) (x := ⟨h, hh⟩)
        exact congrArg Subtype.val this
      rw [this, map_one]
    have h2 : φ h ^ 2 = 1 := by
      have := pow_card_eq_one' (G := R) (x := φ h)
      rwa [hR] at this
    have := pow_gcd_eq_one.mpr ⟨h1, h2⟩
    rwa [hc, pow_one] at this
  have hPK := hodd p hp P
  have hQK := hodd q hq Q
  -- K is contained in PQ
  have hKPQ : ∀ k ∈ K, ∃ x ∈ (P : Subgroup G), ∃ y ∈ (Q : Subgroup G), k = x * y := by
    intro k hk
    have : k ∈ (P : Set G) * (Q : Set G) * (R : Set G) := by rw [hPQR]; trivial
    obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, s, hs, rfl⟩ := this
    refine ⟨x, hx, y, hy, ?_⟩
    rcases hRt s hs with h | h
    · simp [h]
    · exfalso
      apply htK
      have : (x * y)⁻¹ * (x * y * s) ∈ K :=
        K.mul_mem (K.inv_mem (K.mul_mem (hPK hx) (hQK hy))) hk
      have e : (x * y)⁻¹ * (x * y * s) = t := by rw [h]; group
      rwa [e] at this
  -- Frattini argument
  have hFr := Sylow.normalizer_sup_eq_top' (N := K) Q hQK
  have htmem : t ∈ ((K ⊔ normalizer (Q : Subgroup G) : Subgroup G) : Set G) := by
    rw [sup_comm, show normalizer ((Q : Subgroup G) : Set G) ⊔ K = ⊤ from hFr]; trivial
  rw [normal_mul K (normalizer (Q : Subgroup G))] at htmem
  obtain ⟨k, hk, g, hg, hkg⟩ := htmem
  obtain ⟨x, hx, y, hy, rfl⟩ := hKPQ k hk
  have ha : x⁻¹ * t ∈ normalizer (Q : Subgroup G) := by
    have : y * g ∈ normalizer (Q : Subgroup G) :=
      mul_mem (le_normalizer hy) hg
    have e : y * g = x⁻¹ * t := by rw [← hkg]; group
    rwa [e] at this
  have htQ : t ∈ normalizer (Q : Subgroup G) := by
    obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
    have hcomm : Commute x⁻¹ t := by
      have := hPc x⁻¹ (P.inv_mem hx)
      exact this.symm
    have hpow := pow_mem ha (Nat.card P)
    rw [hcomm.mul_pow] at hpow
    have hx1 : x⁻¹ ^ Nat.card P = 1 := by
      have := pow_card_eq_one' (G := P) (x := ⟨x⁻¹, P.inv_mem hx⟩)
      exact congrArg Subtype.val this
    have hodd' : Odd (Nat.card P) := by
      rw [hn]; exact ((Fact.out : p.Prime).odd_of_ne_two hp).pow
    obtain ⟨m, hm⟩ := hodd'
    have htpow : t ^ Nat.card P = t := by
      rw [hm, pow_succ, pow_mul, pow_two, ht2, one_pow, one_mul]
    rwa [hx1, one_mul, htpow] at hpow
  have hRN : (R : Subgroup G) ≤ normalizer (Q : Subgroup G) := by
    intro s hs
    rcases hRt s hs with rfl | rfl
    · exact one_mem _
    · exact htQ
  have hH : (((Q : Subgroup G) ⊔ (R : Subgroup G) : Subgroup G) : Set G) =
      (Q : Set G) * (R : Set G) :=
    coe_mul_of_right_le_normalizer_left (Q : Subgroup G) (R : Subgroup G) hRN
  rw [← hH]
  intro z hz
  have hle : normalClosure ((R : Subgroup G) : Set G) ≤ (Q : Subgroup G) ⊔ (R : Subgroup G) := by
    rw [normalClosure, closure_le]
    intro w hw
    obtain ⟨a, ha', hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hw
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
    rcases hRt a ha' with rfl | rfl
    · simp
    · have : c⁻¹ ∈ (P : Set G) * (Q : Set G) * (R : Set G) := by rw [hPQR]; trivial
      obtain ⟨_, ⟨x', hx', y', hy', rfl⟩, s', hs', hc⟩ := this
      have hc' : c = s'⁻¹ * y'⁻¹ * x'⁻¹ := by
        rw [← inv_inv c, ← hc]; group
      have hxt : x'⁻¹ * a * x' = a := by
        have := hPc x' hx'
        calc x'⁻¹ * a * x' = x'⁻¹ * (a * x') := by group
          _ = x'⁻¹ * (x' * a) := by rw [this]
          _ = a := by group
      have e : c * a * c⁻¹ = s'⁻¹ * y'⁻¹ * a * y' * s' := by
        rw [hc']
        calc s'⁻¹ * y'⁻¹ * x'⁻¹ * a * (s'⁻¹ * y'⁻¹ * x'⁻¹)⁻¹
            = s'⁻¹ * y'⁻¹ * (x'⁻¹ * a * x') * y' * s' := by group
          _ = s'⁻¹ * y'⁻¹ * a * y' * s' := by rw [hxt]
      rw [SetLike.mem_coe, e]
      have hs1 : s' ∈ (Q : Subgroup G) ⊔ (R : Subgroup G) := mem_sup_right hs'
      have hy1 : y' ∈ (Q : Subgroup G) ⊔ (R : Subgroup G) := mem_sup_left hy'
      have ha1 : a ∈ (Q : Subgroup G) ⊔ (R : Subgroup G) := mem_sup_right ha'
      exact mul_mem (mul_mem (mul_mem (mul_mem (inv_mem hs1) (inv_mem hy1)) ha1) hy1) hs1
  exact hle hz

end OMA.P441966

theorem OMA.solution : type_of% @OMA.S_mo_441966.main := by
  intro G _ _ _ p q _ _ hp hq P Q R hR hPQR hCP _
  exact OMA.P441966.key G p q hp hq P Q R hR hPQR hCP
