import FormalConjectures.ErdosProblems.«1055»

open Erdos1055

private lemma strong_ind_step {P : ℕ+ → Sort*} (n : ℕ+)
    (f : ∀ k, (∀ m, m < k → P m) → P k) :
    PNat.strongInductionOn n f = f n (fun a _ => PNat.strongInductionOn a f) := by
  rw [PNat.strongInductionOn]

theorem OMA.solution : type_of% @Erdos1055.exists_p := by
  classical
  have c1 (p : ℕ) : IsOfClass 1 p ↔ (p + 1).primeFactors ⊆ {2, 3} := by
    unfold IsOfClass PNat.caseStrongInductionOn; rw [PNat.strongInductionOn]; rfl
  have csucc (n : ℕ+) (p : ℕ) : IsOfClass (n + 1) p ↔
      (∀ m ≤ n, ¬ IsOfClass m p) ∧
      (∀ q ∈ (p + 1).primeFactors, ∃ m, ∃ _ : m ≤ n, IsOfClass m q) ∧
      (∃ q ∈ (p + 1).primeFactors, ∀ m ≤ n, IsOfClass m q → m = n) := by
    obtain ⟨_ | k, hk⟩ := n; · omega
    show IsOfClass ⟨k + 2, by omega⟩ p ↔ _
    unfold IsOfClass PNat.caseStrongInductionOn
    refine (iff_of_eq (congrFun (strong_ind_step (P := fun _ : ℕ+ => ℕ → Prop) ⟨k + 2, by omega⟩ _) p)).trans ?_
    rfl
  have nolow {r s : ℕ+} {p : ℕ} (h : r < s) (hs : IsOfClass s p) : ¬ IsOfClass r p := by
    have hs1 : s ≠ 1 := fun e => not_lt_of_ge one_le (e ▸ h)
    obtain ⟨s, rfl⟩ := PNat.exists_eq_succ_of_ne_one hs1
    exact ((csucc s p).mp hs).1 r (PNat.lt_add_one_iff.mp h)
  have uniq {r s : ℕ+} {p : ℕ} (hr : IsOfClass r p) (hs : IsOfClass s p) : r = s := by
    rcases lt_trichotomy r s with h | h | h
    · exact (nolow h hs hr).elim
    · exact h
    · exact (nolow h hr hs).elim
  have small {p : ℕ} (hp : p.Prime) (h : p ≤ 3) : IsOfClass 1 p := by
    have := hp.two_le; rw [c1]; interval_cases p <;> norm_num [Nat.primeFactors, Nat.primeFactorsList]
  have flt {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hq : q ∈ (p + 1).primeFactors) : q < p := by
    by_cases h2 : q = 2; · omega
    have := Nat.le_of_dvd (by omega : 0 < p + 1)
      (((Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors hq)).mpr (Ne.symm h2)).mul_dvd_of_dvd_of_dvd
        (even_iff_two_dvd.mp ((hp.odd_of_ne_two (by omega)).add_odd (by decide))) (Nat.dvd_of_mem_primeFactors hq))
    omega
  have hasC (p : ℕ) (hp : p.Prime) : ∃ r, IsOfClass r p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_contra! hno
      have hp3 : 3 < p := by by_contra! h; exact hno 1 (small hp h)
      let F := (p + 1).primeFactors
      have hn : F.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      choose! c hc using fun q (hq : q ∈ F) => ih q (flt hp hp3 hq) (Nat.prime_of_mem_primeFactors hq)
      obtain ⟨q, hq, hqM⟩ := Finset.exists_mem_eq_sup' hn c
      exact hno (F.sup' hn c + 1) ((csucc _ p).mpr ⟨fun m _ => hno m,
        fun q hq => ⟨c q, Finset.le_sup' c hq, hc q hq⟩,
        q, hq, fun m _ hm => (uniq hm (hc q hq)).trans hqM.symm⟩)
  have main_gt (r : ℕ+) : ∃ p, 3 < p ∧ p.Prime ∧ IsOfClass r p := by
    induction r using PNat.recOn with
    | one => exact ⟨5, by decide, by decide, (c1 5).mpr (by norm_num [Nat.primeFactors, Nat.primeFactorsList])⟩
    | succ r ih =>
      obtain ⟨q, hq3, hq, hr⟩ := ih
      have hex : ∃ p, p.Prime ∧ ∃ s, r < s ∧ IsOfClass s p := by
        let : NeZero q := ⟨hq.ne_zero⟩
        obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := q) (a := -1) isUnit_one.neg 0
        have hd : q ∣ p + 1 := by rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hmod, neg_add_cancel]
        have hqf : q ∈ (p + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩
        obtain ⟨s, hs⟩ := hasC p hp
        have hs1 : s ≠ 1 := fun e => by have := (c1 p).mp (e ▸ hs) hqf; simp at this; omega
        obtain ⟨s', rfl⟩ := PNat.exists_eq_succ_of_ne_one hs1
        obtain ⟨t, ht, hqt⟩ := ((csucc s' p).mp hs).2.1 q hqf
        exact ⟨p, hp, s' + 1, PNat.lt_add_one_iff.mpr (uniq hr hqt ▸ ht), hs⟩
      let p := Nat.find hex
      obtain ⟨hp, s, hrs, hs⟩ := Nat.find_spec hex
      have hr1 : ¬ r < 1 := not_lt_of_ge one_le
      have hp3 : 3 < p := by by_contra! h; exact hr1 (uniq hs (small hp h) ▸ hrs)
      obtain ⟨s, rfl⟩ := PNat.exists_eq_succ_of_ne_one fun e => hr1 (e ▸ hrs)
      by_cases h : r = s
      · exact ⟨p, hp3, hp, h.symm ▸ hs⟩
      obtain ⟨_, hall, t, ht, htop⟩ := (csucc s p).mp hs
      obtain ⟨u, hu, hc⟩ := hall t ht
      exact (Nat.find_min hex (flt hp hp3 ht)
        ⟨Nat.prime_of_mem_primeFactors ht, s, lt_of_le_of_ne (PNat.lt_add_one_iff.mp hrs) h, htop u hu hc ▸ hc⟩).elim
  intro r; obtain ⟨p, _, hp, hr⟩ := main_gt r; exact ⟨p, hp, hr⟩
