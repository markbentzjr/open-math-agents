import OMAStatements.S_mo_373001

-- Credit: @witeg4

open Equiv Equiv.Perm

private def pa : Perm (Fin 7) := swap 0 3 * swap 4 6
private def pb : Perm (Fin 7) := swap 0 4 * swap 4 2 * swap 2 3 * swap 3 1 * swap 1 6 * swap 6 5
private abbrev G := alternatingGroup (Fin 7)
private def a : G := ⟨pa, mem_alternatingGroup.mpr (by decide +kernel)⟩
private def b : G := ⟨pb, mem_alternatingGroup.mpr (by decide +kernel)⟩

private lemma ord_dvd {H : Subgroup G} {x : G} (hx : x ∈ H) (p k : ℕ) [Fact p.Prime]
    (h1 : (x : Perm (Fin 7)) ^ p ^ k ≠ 1) (h2 : (x : Perm (Fin 7)) ^ p ^ (k + 1) = 1) :
    p ^ (k + 1) ∣ Nat.card H := by
  have ho : orderOf (x : Perm (Fin 7)) = p ^ (k + 1) := orderOf_eq_prime_pow h1 h2
  rw [← ho, Subgroup.orderOf_coe, ← Subgroup.orderOf_mk x hx]
  exact orderOf_dvd_natCard _

theorem OMA.solution : type_of% @OMA.S_mo_373001.main := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : IsSimpleGroup G := alternatingGroup.isSimpleGroup (by simp)
  refine ⟨G, inferInstance, inferInstance, inferInstance, a, b, 3, ?_, ?_, ?_⟩
  · rw [show orderOf a = 2 from orderOf_eq_prime (Subtype.ext (by decide +kernel))
      (fun h => (by decide +kernel : pa ≠ 1) (congrArg Subtype.val h))]
    norm_num
  · set H : Subgroup G := Subgroup.closure {a, b}
    have ha : a ∈ H := Subgroup.subset_closure (by simp)
    have hb : b ∈ H := Subgroup.subset_closure (by simp)
    have h7 : 7 ∣ Nat.card H := ord_dvd hb 7 0 (by decide +kernel) (by decide +kernel)
    have h5 : 5 ∣ Nat.card H := ord_dvd (H.mul_mem ha (H.pow_mem hb 3)) 5 0 (by decide +kernel) (by decide +kernel)
    have h3 : 3 ∣ Nat.card H := ord_dvd (H.mul_mem (H.mul_mem (H.mul_mem ha hb) ha) (H.pow_mem hb 3))
      3 0 (by decide +kernel) (by decide +kernel)
    have h4 : 4 ∣ Nat.card H := ord_dvd
      (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ha hb) ha) (H.pow_mem hb 2)) ha) (H.pow_mem hb 4))
      2 1 (by decide +kernel) (by decide +kernel)
    have h420 : 420 ∣ Nat.card H :=
      (by decide : ((Nat.lcm 7 5).lcm 4).lcm 3 = 420) ▸ Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd h7 h5) h4) h3
    have hG : Nat.card G = 2520 := by rw [nat_card_alternatingGroup]; simp [Nat.factorial]
    have hle : H.index ≤ 6 := by
      have hi := Subgroup.index_mul_card H
      rw [hG] at hi
      obtain ⟨k, hk⟩ := h420
      rw [hk] at hi
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => by simp [h] at hi
      by_contra! hc; nlinarith
    rcases (inferInstance : H.normalCore.Normal).eq_bot_or_eq_top with hbot | htop
    · have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
        rwa [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker]
      have hcard := Nat.card_le_card_of_injective _ hinj
      rw [hG, Nat.card_perm] at hcard
      have := hcard.trans (Nat.factorial_le hle)
      have : (6 : ℕ).factorial = 720 := by decide
      omega
    · exact top_le_iff.mp (htop ▸ H.normalCore_le)
  · dsimp only
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact ⟨Subtype.ext (by decide +kernel), Subtype.ext (by decide +kernel)⟩
