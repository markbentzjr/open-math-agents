import FormalConjectures.ErdosProblems.«454»
import Mathlib.NumberTheory.Chebyshev

open Filter

theorem OMA.solution : type_of% @Erdos454.erdos_454.variants.two_le_limsup := by
  classical
  have hpred : (Prime : ℕ → Prop) = Nat.Prime := funext fun _ => propext Nat.prime_iff.symm
  simp only [hpred]
  refine le_limsup_of_frequently_le' (frequently_atTop.mpr fun N => ?_)
  let M := max N 1; let k := M + 1; let c := k.nth Nat.Prime + 1
  let g (n : ℕ) : ℤ := (n.nth Nat.Prime : ℤ) - (c : ℤ) * n
  have hbd : ∀ᶠ x : ℝ in atTop, (c : ℝ) * (⌊x⌋₊.primeCounting : ℝ) ≤ x := by
    filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) one_pos,
      (tendsto_atTop.mp Real.tendsto_log_atTop) (max 1 ((c : ℝ) * (Real.log 4 + 1))),
      eventually_ge_atTop (0 : ℝ)] with x hπ hl hx
    have hp : 0 < Real.log x := zero_lt_one.trans_le ((le_max_left _ _).trans hl)
    calc _ ≤ (c : ℝ) * ((Real.log 4 + 1) * x / Real.log x) := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg _)
      _ = ((c : ℝ) * (Real.log 4 + 1)) * x / Real.log x := by ring
      _ ≤ x := (div_le_iff₀ hp).2 <| by
        rw [mul_comm x]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hl) hx
  obtain ⟨b, hb⟩ := eventually_atTop.mp hbd.natCast_atTop
  have hK (j : ℕ) : -(c * b.primeCounting' : ℤ) ≤ g j := by
    have h1 : c * j ≤ j.nth Nat.Prime + c * b.primeCounting' := by
      let p := j.nth Nat.Prime
      have hp : p.primeCounting' = j := Nat.primeCounting'_nth_eq j
      by_cases hbp : b ≤ p
      · have hcp : c * p.primeCounting ≤ p := by have := hb p hbp; rw [Nat.floor_natCast] at this; exact_mod_cast this
        exact (Nat.mul_le_mul_left c (hp ▸ Nat.monotone_primeCounting' (Nat.le_succ p))).trans (hcp.trans (Nat.le_add_right _ _))
      · exact (Nat.mul_le_mul_left c (hp ▸ Nat.monotone_primeCounting' (le_of_not_ge hbp))).trans (Nat.le_add_left _ _)
    have : (c : ℤ) * j ≤ j.nth Nat.Prime + c * b.primeCounting' := by exact_mod_cast h1
    dsimp [g]; linarith only [this]
  obtain ⟨z, hz, hzmin⟩ := Int.exists_least_of_bdd (P := fun z => ∃ n, g n = z)
    ⟨-(c * b.primeCounting' : ℤ), by rintro _ ⟨n, rfl⟩; exact hK n⟩ ⟨g 0, 0, rfl⟩
  let n := Nat.find hz
  have hmin (m : ℕ) : g n ≤ g m := (Nat.find_spec hz).symm ▸ hzmin _ ⟨m, rfl⟩
  have hfirst {m : ℕ} (hm : m < n) : g n < g m :=
    (Nat.find_spec hz).symm ▸ lt_of_le_of_ne (hzmin _ ⟨m, rfl⟩) (Ne.symm (Nat.find_min hz hm))
  have hnM : M < n := by
    by_contra h
    have h1 : (c : ℤ) * ((n : ℤ) + 1) ≤ (c : ℤ) * k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (show n + 1 ≤ k by omega)) (Int.natCast_nonneg c)
    have hpk : (k.nth Nat.Prime : ℤ) + 1 = c := by simp [c]
    have h2 := hmin k; dsimp [g] at h2
    linarith only [h1, hpk, h2, Int.natCast_nonneg (n.nth Nat.Prime)]
  have hn1 : 1 < n := (le_max_right _ _).trans_lt hnM
  refine ⟨n, (le_max_left _ _).trans hnM.le, ENat.le_sub_of_add_le_left (by exact_mod_cast ENat.natCast_ne_top (2 * n.nth Nat.Prime)) ?_⟩
  have hFn : 2 * n.nth Nat.Prime + 2 ≤ Erdos454.f n := by
    unfold Erdos454.f; simp only [hpred, if_neg (not_le_of_gt hn1)]
    have : Nonempty {i : Fin n // 0 < (i : ℕ)} := ⟨⟨⟨1, hn1⟩, Nat.zero_lt_succ _⟩⟩
    refine le_ciInf fun i => ?_
    let j : ℕ := i.1; have hj0 := i.2; have hjlt := i.1.isLt
    change 2 * n.nth Nat.Prime + 2 ≤ (n + j).nth Nat.Prime + (n - j).nth Nat.Prime
    have hm := hfirst (show n - j < n by omega); have hp := hmin (n + j)
    dsimp [g] at hm hp; rw [Int.natCast_sub (by omega : j ≤ n)] at hm; push_cast at hp
    have hsI : (2 : ℤ) * (n.nth Nat.Prime : ℤ) < ((n + j).nth Nat.Prime : ℤ) + ((n - j).nth Nat.Prime : ℤ) := by
      linarith only [hm, hp]
    have hs : 2 * n.nth Nat.Prime < (n + j).nth Nat.Prime + (n - j).nth Nat.Prime := by exact_mod_cast hsI
    have odd_p : ∀ {m : ℕ}, 0 < m → Odd (m.nth Nat.Prime) := fun {m} hm =>
      (Nat.prime_nth_prime m).odd_of_ne_two (by have := Nat.add_two_le_nth_prime m; omega)
    obtain ⟨q, hq⟩ := (odd_p (show 0 < n + j by omega)).add_odd (odd_p (show 0 < n - j by omega))
    omega
  exact_mod_cast hFn
