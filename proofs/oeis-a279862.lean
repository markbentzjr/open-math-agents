import OMAStatements.S_oeis_a279862

namespace OMA.S_oeis_a279862

private theorem primorial : R = ∏ p ∈ (Finset.range 50).filter Nat.Prime, p := by
  decide

private theorem noSmallDivisor (k : ℤ) (i : ℕ) (hi : i ∈ offsets)
    (p : ℕ) (hp : p.Prime) (hlt : p < 50) : ¬ (p : ℤ) ∣ (base k + i) := by
  have checked : ∀ j : Fin offsets.length, ∀ q : Fin 50,
      q.val.Prime → ¬ q.val ∣ Q + offsets.get j := by decide
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
  have hpR : p ∣ R := by
    rw [primorial]
    apply Finset.dvd_prod_of_mem id
    simp [hp, hlt]
  have hpR' : (p : ℤ) ∣ (R : ℤ) := by exact_mod_cast hpR
  have hpi : ¬ (p : ℤ) ∣ ((Q : ℤ) + (offsets.get j : ℤ)) := by
    exact_mod_cast checked j ⟨p, hlt⟩ hp
  rw [base, add_right_comm, dvd_add_left (hpR'.mul_left k)]
  exact hpi

private def sampleProduct (k : ℕ) : ℕ :=
  ∏ i ∈ offsets.toFinset, (R * k + (Q + i))

/-- The two coprime sample products give an input avoiding each possible prime. -/
private theorem admissible (p : ℕ) (hp : p.Prime) :
    ∃ t : ℤ, ∀ j : Fin offsets.length,
      ¬ (p : ℤ) ∣ ((R : ℤ) * t + ((Q : ℤ) + (offsets.get j : ℤ))) := by
  have checked : Nat.gcd (sampleProduct 0) (sampleProduct 2) = 1 := by decide
  have avoids (k : ℕ) (hk : ¬ p ∣ sampleProduct k) :
      ∀ j : Fin offsets.length,
        ¬ (p : ℤ) ∣ ((R : ℤ) * (k : ℤ) + ((Q : ℤ) + (offsets.get j : ℤ))) := by
    intro j hj
    have hj' : p ∣ R * k + (Q + offsets.get j) := by exact_mod_cast hj
    apply hk
    have hm : offsets.get j ∈ offsets.toFinset :=
      List.mem_toFinset.mpr (List.get_mem offsets j)
    exact hj'.trans (Finset.dvd_prod_of_mem (fun i : ℕ => R * k + (Q + i)) hm)
  by_cases h0 : p ∣ sampleProduct 0
  · have h2 : ¬ p ∣ sampleProduct 2 := by
      intro h
      have hd := Nat.dvd_gcd h0 h
      rw [checked] at hd
      exact hp.ne_one (Nat.dvd_one.mp hd)
    exact ⟨(2 : ℕ), avoids 2 h2⟩
  · exact ⟨(0 : ℕ), avoids 0 h0⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem omittedComposite (k i : ℕ) (hi : i < 100) (ho : i ∉ offsets) :
    ¬ Nat.Prime (Q + k * R + i) := by
  have checked : ∀ j : Fin 100, j.val ∉ offsets → ∃ p : Fin 50,
      p.val.Prime ∧ p.val ∣ (Q + j.val) ∧ p.val ∣ R := by decide
  obtain ⟨p, hp, hd, hR⟩ := checked ⟨i, hi⟩ ho
  have hdiv : p.val ∣ Q + k * R + i := by
    rw [add_right_comm]
    exact Nat.dvd_add hd (hR.mul_left k)
  intro hprime
  rcases (Nat.dvd_prime hprime).mp hdiv with h | h
  · exact hp.ne_one h
  · have hp50 := p.isLt
    have hQ : 50 ≤ Q := by decide
    omega

private theorem exactWindow (k : ℕ)
    (hk : ∀ i ∈ offsets, Nat.Prime (base (k : ℤ) + i).toNat) :
    primeCount (base (k : ℤ)) = 23 := by
  have inside : ∀ j : Fin offsets.length,
      offsets.get j ∈ Finset.Ioo (0 : ℕ) 100 := by decide
  have membership :
      (Finset.Ioo (0 : ℕ) 100).filter (fun i : ℕ => Nat.Prime (base (k : ℤ) + i).toNat) =
        offsets.toFinset := by
    ext i
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hr, hp⟩
      by_contra ho
      apply omittedComposite k i (Finset.mem_Ioo.mp hr).2 ho
      have hcast : base (k : ℤ) + i = (↑(Q + k * R + i) : ℤ) := by simp [base]
      rwa [hcast, Int.toNat_natCast] at hp
    · intro hi
      refine ⟨?_, hk i hi⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
      exact inside j
  unfold primeCount
  rw [membership]
  decide

private theorem aligned (k : ℕ) : ∃ j : ℕ, base (k : ℤ) = 10 * (j : ℤ) := by
  have hQ : Q = 10 * (Q / 10) := by decide
  have hR : R = 10 * (R / 10) := by decide
  refine ⟨Q / 10 + k * (R / 10), ?_⟩
  have h : Q + k * R = 10 * (Q / 10 + k * (R / 10)) := by
    rw [Nat.mul_add, ← hQ, mul_left_comm, ← hR]
  unfold base
  exact_mod_cast h

private theorem dicksonConclusion (hD : Dickson) :
    (∃ j, a 23 = some j) ∧
      {k : ℕ | (∀ i ∈ offsets, Nat.Prime (base (k : ℤ) + i).toNat) ∧
        primeCount (base (k : ℤ)) = 23}.Infinite := by
  have hInf := hD offsets.length (fun _ => (R : ℤ))
    (fun j => (Q : ℤ) + (offsets.get j : ℤ)) (by decide) (fun _ => by decide) admissible
  have hGood :
      {k : ℕ | (∀ i ∈ offsets, Nat.Prime (base (k : ℤ) + i).toNat) ∧
        primeCount (base (k : ℤ)) = 23}.Infinite := by
    refine hInf.mono ?_
    intro k hk
    have hall : ∀ i ∈ offsets, Nat.Prime (base (k : ℤ) + i).toNat := by
      intro i hi
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
      have hj := hk j
      simpa only [base, mul_comm, add_assoc, add_left_comm, add_comm] using hj
    exact ⟨hall, exactWindow k hall⟩
  obtain ⟨k, _, hcount⟩ := hGood.nonempty
  obtain ⟨j, hj⟩ := aligned k
  have hex : ∃ j : ℕ, primeCount (10 * (j : ℤ)) = 23 := ⟨j, hj ▸ hcount⟩
  exact ⟨⟨Nat.find hex, dif_pos hex⟩, hGood⟩

end OMA.S_oeis_a279862

theorem OMA.solution : type_of% @OMA.S_oeis_a279862.main := by
  exact ⟨OMA.S_oeis_a279862.primorial, by decide, OMA.S_oeis_a279862.noSmallDivisor,
    OMA.S_oeis_a279862.dicksonConclusion⟩
