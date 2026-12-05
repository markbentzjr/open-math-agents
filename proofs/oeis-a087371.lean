import OMAStatements.S_oeis_a087371

-- OEIS A087371, Amarnath Murthy; statement by @PieLord757.
-- Credit: @my-other-github-account

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087371.main) := by
  classical
  rintro ⟨M, hM⟩
  let t := 10 ^ (M + 1)
  let F := (t + 2).factorial
  have hF : 0 < F := Nat.factorial_pos _
  let ex := Nat.exists_infinite_primes (F + 2)
  let p := Nat.find ex
  obtain ⟨hp0, hp⟩ : F + 2 ≤ p ∧ p.Prime := Nat.find_spec ex
  have gap : F + (t + 2) < p := by
    by_contra! small
    let i := p - F
    have hi : 2 ≤ i := by dsimp [i]; omega
    have hil : i ≤ t + 2 := by dsimp [i]; omega
    have hf : i ∣ F := Nat.dvd_factorial (by omega) hil
    have he : F + i = p := by dsimp [i]; omega
    have hd : i ∣ p := he ▸ dvd_add hf (dvd_refl i)
    rcases hp.eq_one_or_self_of_dvd i hd with h | h <;> omega
  have ht : t = 10 ^ M * 10 := pow_succ _ _
  have hpos : 0 < 10 ^ M := by positivity
  have hodd := hp.eq_two_or_odd
  let n := (p - t + 1) / 2
  have hn : 1 ≤ n := by dsimp [n]; omega
  have heq : 2 * n - 1 = p - t := by dsimp [n]; omega
  let S : Set ℕ := {k | 10 < 10 ^ k + (2*n-1) ∧ (10 ^ k + (2*n-1)).Prime}
  have hsum : 10 ^ (M+1) + (2*n-1) = p := by change t + _ = p; omega
  have hmem : M+1 ∈ S := by change 10 < _ ∧ _; rw [hsum]; exact ⟨by omega,hp⟩
  have hs := Nat.sInf_mem (Set.nonempty_of_mem hmem)
  have hl : sInf S < M := hM n hn
  have hpow : 10 ^ sInf S < t := Nat.pow_lt_pow_right (by decide) (by omega : sInf S < M+1)
  have hbase : F + 2 ≤ 2*n-1 := by omega
  have hmin := Nat.find_min' ex (show F+2 ≤ 10 ^ sInf S + (2*n-1) ∧ (10 ^ sInf S + (2*n-1)).Prime from ⟨hbase.trans (Nat.le_add_left _ _), hs.2⟩)
  change p ≤ _ at hmin
  omega
