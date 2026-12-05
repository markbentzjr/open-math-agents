import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3

/-!
A prime `t ≥ 3` is odd, so `t + 1` is even and greater than 2. Every prime
divisor of `t + 1` that lies in `S` is therefore at most `(t + 1) / 2`, hence
at most `t`. Walking along unique child-edges cannot increase the prime, so
every descendant stays between 3 and the seed, and the seed divides `2 ^ a + 1`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3.H2 := by
  intro c hc hcore a S b u ha hcard hsubset hprimeAll edge sole t ht htdvd q hq hpath
  have hge3 : ∀ x : ℕ, x ∈ S → 3 ≤ x := fun x hx => (mem_Icc.mp (hsubset hx)).1
  have hprime : ∀ x : ℕ, x ∈ S → x.Prime := fun x hx => (hprimeAll x hx).1
  have hodd : ∀ x : ℕ, x ∈ S → Odd x := fun x hx =>
    (hprime x hx).odd_of_ne_two (by
      intro hx2
      have := hge3 x hx
      omega)
  have hchild : ∀ x y : ℕ, x ∈ S → y ∈ S → y ∣ 1 + x → y ≤ x := by
    intro x y hx hy hdy
    have hy_lt : y < 1 + x := by
      by_contra hge
      have heq : y = 1 + x := le_antisymm (Nat.le_of_dvd (by omega) hdy) (not_lt.mp hge)
      have heven : Even (1 + x) := by
        rw [Nat.add_comm]
        exact (hodd x hx).add_one
      exact (Nat.not_even_iff_odd.mpr (hodd y hy)) (heq ▸ heven)
    obtain ⟨k, hk⟩ := hdy
    have hk2 : 2 ≤ k := by
      have hk0 : k ≠ 0 := by
        intro hk0
        simp [hk0] at hk
      have hk1 : k ≠ 1 := by
        intro hk1
        rw [hk1, mul_one] at hk
        exact hy_lt.ne hk.symm
      omega
    have htwo : 2 * y ≤ 1 + x := by
      have := Nat.mul_le_mul_left y hk2
      simpa [mul_comm, hk, Nat.add_comm] using this
    omega
  have ht_le : t ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) htdvd
  have key : ∀ {r : ℕ}, Relation.ReflTransGen sole t r → r ∈ S ∧ 3 ≤ r ∧ r ≤ t := by
    intro r hpath
    induction hpath with
    | refl => exact ⟨ht, hge3 _ ht, le_rfl⟩
    | @tail mid _ _ hstep ih =>
      have bmem := ih.left
      have ble := ih.right.right
      have hy := hstep.left.left
      have hdy := hstep.left.right
      exact ⟨hy, hge3 _ hy, (hchild _ _ bmem hy hdy).trans ble⟩
  obtain ⟨_, hq3, hqle⟩ := key hpath
  exact ⟨hq3, hqle, ht_le⟩
