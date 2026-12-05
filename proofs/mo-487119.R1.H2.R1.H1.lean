import OMAReductions.R_mo_487119_R1_H2_R1
import Mathlib

-- Step H1 of mo-487119.R1.H2.R1: an odd prime fixed by finalB is a prime triple.
-- The fold starts at second coordinate 1 and takes k - 1 steps, each adding a positive gcd.
-- Ending at k forces every second-coordinate gcd to be 1. While the first coordinate follows
-- the prime trajectory, those gcds are gcd(2k - 1, odd) and then gcd(3k - 2, odd), so a
-- composite 2k - 1 or 3k - 2 would contribute its least prime factor at a step in range.

namespace OMA.P487119b

def f (n : ℕ) (s : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
   s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1))

def fold (n j : ℕ) : ℕ × ℕ := (List.range j).foldl (f n) (n, 1)

theorem finalB_eq (n : ℕ) :
    OMA.S_mo_487119.finalB n = (fold n (n - 1)).2 := rfl

theorem fold_succ (n j : ℕ) : fold n (j + 1) = f n (fold n j) j := by
  simp [fold, List.range_succ, List.foldl_append]

theorem gA (p A B : ℕ) (hp : p.Prime) (hA : Nat.gcd A B ∣ p) (hB0 : 0 < B) (hBlt : B < p) :
    Nat.gcd A B = 1 := by
  rcases (Nat.dvd_prime hp).mp hA with h | h
  · exact h
  · exfalso
    have h2 : Nat.gcd A B ∣ B := Nat.gcd_dvd_right A B
    rw [h] at h2
    have h3 := Nat.le_of_dvd hB0 h2
    omega

theorem g1b (n j : ℕ) (hp : n.Prime) (hn3 : 3 ≤ n) (hj0 : 0 < j) (hjn : j < n) :
    Nat.gcd (2 * n + 2 * j) (n + 2 * j) = 1 := by
  have hd : Nat.gcd (2 * n + 2 * j) (n + 2 * j) ∣ n := by
    have h1 : Nat.gcd (2 * n + 2 * j) (n + 2 * j) ∣ n + (n + 2 * j) := by
      have e : n + (n + 2 * j) = 2 * n + 2 * j := by omega
      rw [e]
      exact Nat.gcd_dvd_left _ _
    exact (Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp h1
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact h
  · exfalso
    have h2 : Nat.gcd (2 * n + 2 * j) (n + 2 * j) ∣ n + 2 * j := Nat.gcd_dvd_right _ _
    rw [h] at h2
    have h4 : n ∣ 2 * j := (Nat.dvd_add_right (dvd_refl n)).mp h2
    rcases (Nat.Prime.dvd_mul hp).mp h4 with h5 | h5
    · have h6 := Nat.le_of_dvd (by norm_num) h5
      omega
    · have h6 := Nat.le_of_dvd hj0 h5
      omega

theorem snd_ge (n : ℕ) (hn : 1 ≤ n) : ∀ j ≤ n - 1, j + 1 ≤ (fold n j).2 := by
  intro j hj
  induction j with
  | zero =>
    simp [fold]
  | succ j ih =>
    rw [fold_succ]
    have ihv := ih (by omega)
    have hpos : 0 < Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) :=
      Nat.gcd_pos_of_pos_right _ (by
        have : 1 ≤ (fold n j).2 := by omega
        omega)
    have he : (f n (fold n j) j).2 =
        (fold n j).2 + Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) := rfl
    omega

theorem snd_eq (n : ℕ) (hn : 1 ≤ n) (hend : (fold n (n - 1)).2 = n) :
    ∀ j ≤ n - 1, (fold n j).2 = j + 1 := by
  have hge := snd_ge n hn
  have key : ∀ t ≤ n - 1, (fold n ((n - 1) - t)).2 = (n - 1) - t + 1 := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.sub_zero]
      omega
    | succ t ih =>
      set m := (n - 1) - (t + 1)
      have hm : m + 1 = (n - 1) - t := by omega
      have ihv := ih (by omega)
      rw [← hm] at ihv
      rw [fold_succ] at ihv
      have hpos : 0 < Nat.gcd ((fold n m).1 + n - (m + 1)) ((fold n m).2 + (m + 1) - 1) :=
        Nat.gcd_pos_of_pos_right _ (by
          have : 1 ≤ (fold n m).2 := by
            have := hge m (by omega)
            omega
          omega)
      have he : (f n (fold n m) m).2 =
          (fold n m).2 +
            Nat.gcd ((fold n m).1 + n - (m + 1)) ((fold n m).2 + (m + 1) - 1) := rfl
      have hgm := hge m (by omega)
      have hgoal : (fold n m).2 = m + 1 := by omega
      exact hgoal
  intro j hj
  have ht : (n - 1) - ((n - 1) - j) = j := by omega
  have hv := key ((n - 1) - j) (by omega)
  rw [ht] at hv
  exact hv

theorem inc_one (n : ℕ) (hn : 1 ≤ n) (hend : (fold n (n - 1)).2 = n) :
    ∀ j < n - 1,
      Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) = 1 := by
  intro j hj
  have h0 := snd_eq n hn hend j (by omega)
  have h1 := snd_eq n hn hend (j + 1) (by omega)
  rw [fold_succ] at h1
  have he : (f n (fold n j) j).2 =
      (fold n j).2 + Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) := rfl
  omega

theorem phase1 (n : ℕ) (hp : n.Prime) (hodd : n % 2 = 1)
    (hinc : ∀ j < n - 1,
      Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) = 1) :
    ∀ j ≤ (n - 1) / 2, fold n j = (n + j, j + 1) := by
  intro j hj
  induction j with
  | zero =>
    unfold fold
    rfl
  | succ j ih =>
    rw [fold_succ, ih (by omega)]
    have e1 : (f n (n + j, j + 1) j).1 =
        n + j + Nat.gcd (n + j + (j + 1)) (n + j - n + (j + 1)) := rfl
    have e2 : (f n (n + j, j + 1) j).2 =
        j + 1 + Nat.gcd (n + j + n - (j + 1)) (j + 1 + (j + 1) - 1) := rfl
    have hB : n + j - n + (j + 1) = 2 * j + 1 := by omega
    have hd : Nat.gcd (n + j + (j + 1)) (2 * j + 1) ∣ n := by
      have h1 : Nat.gcd (n + j + (j + 1)) (2 * j + 1) ∣ n + (2 * j + 1) := by
        have e : n + (2 * j + 1) = n + j + (j + 1) := by omega
        rw [e]
        exact Nat.gcd_dvd_left _ _
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp h1
    have hlt : 2 * j + 1 < n := by omega
    have hg1 : Nat.gcd (n + j + (j + 1)) (2 * j + 1) = 1 := gA n _ _ hp hd (by omega) hlt
    have hg2 : Nat.gcd (n + j + n - (j + 1)) (j + 1 + (j + 1) - 1) = 1 := by
      have h := hinc j (by omega)
      rw [ih (by omega)] at h
      exact h
    rw [hB, hg1] at e1
    rw [hg2] at e2
    exact Prod.ext (e1.trans (by omega)) (e2.trans (by omega))

theorem phase_mid (n : ℕ) (hp : n.Prime) (hodd : n % 2 = 1)
    (hinc : ∀ j < n - 1,
      Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) = 1) :
    fold n ((n - 1) / 2 + 1) = (2 * n + (n - 1) / 2, (n - 1) / 2 + 2) := by
  set h := (n - 1) / 2
  rw [fold_succ, phase1 n hp hodd hinc h (le_refl h)]
  have e1 : (f n (n + h, h + 1) h).1 =
      n + h + Nat.gcd (n + h + (h + 1)) (n + h - n + (h + 1)) := rfl
  have e2 : (f n (n + h, h + 1) h).2 =
      h + 1 + Nat.gcd (n + h + n - (h + 1)) (h + 1 + (h + 1) - 1) := rfl
  have hA : n + h + (h + 1) = 2 * n := by omega
  have hB : n + h - n + (h + 1) = n := by omega
  have hg1 : Nat.gcd (2 * n) n = n := Nat.gcd_eq_right (Nat.dvd_mul_left n 2)
  have hstep : h < n - 1 := by
    have := hp.two_le
    omega
  have hg2 : Nat.gcd (n + h + n - (h + 1)) (h + 1 + (h + 1) - 1) = 1 := by
    have hg := hinc h hstep
    rw [phase1 n hp hodd hinc h (le_refl h)] at hg
    exact hg
  rw [hA, hB, hg1] at e1
  rw [hg2] at e2
  exact Prod.ext (e1.trans (show n + h + n = 2 * n + h by omega))
    (e2.trans (show h + 1 + 1 = h + 2 by omega))

theorem phase2 (n : ℕ) (hp : n.Prime) (hodd : n % 2 = 1)
    (hinc : ∀ j < n - 1,
      Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) = 1) :
    ∀ j, (n - 1) / 2 + 1 ≤ j → j ≤ n - 1 → fold n j = (2 * n + j - 1, j + 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    simpa using phase_mid n hp hodd hinc
  | succ j hj ih =>
    intro hjn
    rw [fold_succ, ih (by omega)]
    have e1 : (f n (2 * n + j - 1, j + 1) j).1 =
        2 * n + j - 1 + Nat.gcd (2 * n + j - 1 + (j + 1)) (2 * n + j - 1 - n + (j + 1)) := rfl
    have e2 : (f n (2 * n + j - 1, j + 1) j).2 =
        j + 1 + Nat.gcd (2 * n + j - 1 + n - (j + 1)) (j + 1 + (j + 1) - 1) := rfl
    have hA : 2 * n + j - 1 + (j + 1) = 2 * n + 2 * j := by omega
    have hB : 2 * n + j - 1 - n + (j + 1) = n + 2 * j := by omega
    have hn3 : 3 ≤ n := by
      have := hp.two_le
      omega
    have hg1 : Nat.gcd (2 * n + 2 * j) (n + 2 * j) = 1 :=
      g1b n j hp hn3 (by omega) (by omega)
    have hg2 : Nat.gcd (2 * n + j - 1 + n - (j + 1)) (j + 1 + (j + 1) - 1) = 1 := by
      have h := hinc j (by omega)
      rw [ih (by omega)] at h
      exact h
    rw [hA, hB, hg1] at e1
    rw [hg2] at e2
    exact Prod.ext (e1.trans (by omega)) (e2.trans (by omega))

theorem odd_below_five (n : ℕ) (hn : n < 5) (hp : n.Prime) (ho : n % 2 = 1) :
    (2 * n - 1).Prime := by
  have table : ∀ i : Fin 5, i.val.Prime → i.val % 2 = 1 → (2 * i.val - 1).Prime := by decide
  exact table ⟨n, hn⟩ hp ho

theorem odd_below_seventeen (n : ℕ) (hn : n < 17) (hp : n.Prime) (ho : n % 2 = 1) :
    (3 * n - 2).Prime := by
  have table : ∀ i : Fin 17, i.val.Prime → i.val % 2 = 1 → (3 * i.val - 2).Prime := by decide
  exact table ⟨n, hn⟩ hp ho

theorem two_prime (n : ℕ) (hp : n.Prime) (hodd : n % 2 = 1)
    (hinc : ∀ j < n - 1,
      Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) = 1) :
    (2 * n - 1).Prime := by
  by_contra hnot
  have hn5 : 5 ≤ n := by
    by_contra hlt
    exact hnot (odd_below_five n (by omega) hp hodd)
  let r := (2 * n - 1).minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrdvd : r ∣ 2 * n - 1 := Nat.minFac_dvd (2 * n - 1)
  have hr_ne2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hrdvd
    have : (2 * n - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hrdvd
    omega
  have hr_odd : r % 2 = 1 := by
    rcases hrp.eq_two_or_odd with h | h
    · exact absurd h hr_ne2
    · exact h
  have hsq : r ^ 2 ≤ 2 * n - 1 := Nat.minFac_sq_le_self (by omega) hnot
  have hpoly : 2 * n - 1 ≤ (n - 2) ^ 2 := by
    have e : n - 2 = (n - 5) + 3 := by omega
    have e2 : 2 * n - 1 = 2 * (n - 5) + 9 := by omega
    rw [e, e2]
    have hexp : (n - 5 + 3) ^ 2 = (n - 5) ^ 2 + 6 * (n - 5) + 9 := by ring
    rw [hexp]
    have hsplit : (n - 5) ^ 2 + 6 * (n - 5) + 9 =
        2 * (n - 5) + 9 + ((n - 5) ^ 2 + 4 * (n - 5)) := by ring
    rw [hsplit]
    exact Nat.le_add_right _ _
  have hrle : r ≤ n - 2 :=
    (sq_le_sq₀ (Nat.zero_le r) (by omega)).mp (le_trans hsq hpoly)
  set j := (r - 1) / 2
  have hrj : 2 * j + 1 = r := by omega
  have hj : j ≤ (n - 1) / 2 := by omega
  have hltj : j < n - 1 := by omega
  have hstate := phase1 n hp hodd hinc j hj
  have hgcd := hinc j hltj
  rw [hstate] at hgcd
  have hA : n + j + n - (j + 1) = 2 * n - 1 := by omega
  have hB : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
  rw [hA, hB, hrj] at hgcd
  have hdiv : r ∣ Nat.gcd (2 * n - 1) r := Nat.dvd_gcd hrdvd (dvd_refl r)
  rw [hgcd] at hdiv
  exact hrp.ne_one (Nat.dvd_one.mp hdiv)

theorem three_prime (n : ℕ) (hp : n.Prime) (hodd : n % 2 = 1)
    (hinc : ∀ j < n - 1,
      Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) = 1) :
    (3 * n - 2).Prime := by
  by_contra hnot
  have hn17 : 17 ≤ n := by
    by_contra hlt
    exact hnot (odd_below_seventeen n (by omega) hp hodd)
  let r := (3 * n - 2).minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrdvd : r ∣ 3 * n - 2 := Nat.minFac_dvd (3 * n - 2)
  have hr_ne2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hrdvd
    have : (3 * n - 2) % 2 = 0 := Nat.mod_eq_zero_of_dvd hrdvd
    omega
  have hsq : r ^ 2 ≤ 3 * n - 2 := Nat.minFac_sq_le_self (by omega) hnot
  have hpoly : 4 * (3 * n - 2) ≤ (n - 3) ^ 2 := by
    have e : n - 3 = (n - 17) + 14 := by omega
    have e2 : 4 * (3 * n - 2) = 12 * (n - 17) + 196 := by omega
    rw [e, e2]
    have hexp : (n - 17 + 14) ^ 2 = (n - 17) ^ 2 + 28 * (n - 17) + 196 := by ring
    rw [hexp]
    have hsplit : (n - 17) ^ 2 + 28 * (n - 17) + 196 =
        12 * (n - 17) + 196 + ((n - 17) ^ 2 + 16 * (n - 17)) := by ring
    rw [hsplit]
    exact Nat.le_add_right _ _
  have h4 : (2 * r) ^ 2 ≤ (n - 3) ^ 2 := by
    calc
      (2 * r) ^ 2 = 4 * r ^ 2 := by ring
      _ ≤ 4 * (3 * n - 2) := Nat.mul_le_mul_left 4 hsq
      _ ≤ (n - 3) ^ 2 := hpoly
  have h2r : 2 * r ≤ n - 3 := (sq_le_sq₀ (Nat.zero_le _) (by omega)).mp h4
  have hcount : r ≤ (n - 3) / 2 := by omega
  set lo : ℕ := (n - 1) / 2 + 1
  set hi : ℕ := n - 2
  have hspan : lo + (r - 1) ≤ hi := by omega
  haveI : NeZero r := ⟨hrp.ne_zero⟩
  haveI : Fact r.Prime := ⟨hrp⟩
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).1 h
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hr2 : r = 2 := by
      have := hrp.two_le
      omega
    exact hr_ne2 hr2
  let jmod : ZMod r := - (2 : ZMod r)⁻¹
  let d := (jmod - (lo : ZMod r)).val
  have hdlt : d < r := ZMod.val_lt _
  have hjlo : lo ≤ lo + d := by omega
  have hjhi : lo + d ≤ hi := by omega
  have hdivN : r ∣ 2 * (lo + d) + 1 := by
    have hcast : ((2 * (lo + d) + 1 : ℕ) : ZMod r) = 0 := by
      have hdcast : ((d : ℕ) : ZMod r) = jmod - (lo : ZMod r) := ZMod.natCast_zmod_val _
      calc
        ((2 * (lo + d) + 1 : ℕ) : ZMod r)
            = (2 : ZMod r) * ((lo : ZMod r) + (d : ZMod r)) + 1 := by push_cast; ring
        _ = (2 : ZMod r) * ((lo : ZMod r) + (jmod - (lo : ZMod r))) + 1 := by rw [hdcast]
        _ = (2 : ZMod r) * jmod + 1 := by ring
        _ = (2 : ZMod r) * (-(2 : ZMod r)⁻¹) + 1 := rfl
        _ = 0 := by
          rw [mul_neg, mul_inv_cancel₀ htwo]
          ring
    exact (ZMod.natCast_eq_zero_iff _ _).1 hcast
  set j := lo + d
  have hj1 : (n - 1) / 2 + 1 ≤ j := hjlo
  have hj2 : j ≤ n - 2 := hjhi
  have hstate := phase2 n hp hodd hinc j hj1 (by omega)
  have hgcd := hinc j (by omega)
  rw [hstate] at hgcd
  have hA : 2 * n + j - 1 + n - (j + 1) = 3 * n - 2 := by omega
  have hB : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
  rw [hA, hB] at hgcd
  have hrj : r ∣ 2 * j + 1 := by simpa [j] using hdivN
  have hboth : r ∣ Nat.gcd (3 * n - 2) (2 * j + 1) := Nat.dvd_gcd hrdvd hrj
  rw [hgcd] at hboth
  exact hrp.ne_one (Nat.dvd_one.mp hboth)

end OMA.P487119b

theorem OMA.solution : OMA.R_mo_487119_R1_H2_R1.H1 := by
  intro k hk hp hfin
  have hn : 1 ≤ k := le_of_lt hp.one_lt
  have hend : (OMA.P487119b.fold k (k - 1)).2 = k := by
    rw [← OMA.P487119b.finalB_eq]
    exact hfin
  have hinc := OMA.P487119b.inc_one k hn hend
  exact ⟨OMA.P487119b.two_prime k hp hk hinc, OMA.P487119b.three_prime k hp hk hinc⟩
